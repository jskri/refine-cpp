// Standalone driver for fuzz targets, for compilers without libFuzzer (GCC).
// With Clang, link the target with -fsanitize=fuzzer instead.
//
// Usage:
//   sllist_fuzz [--seed S] [--runs N] [--max-len L]   random inputs
//   sllist_fuzz FILE...                                replay inputs
//   sllist_fuzz --minimize FILE                        shrink a failing input to FILE.min
// Set SLLIST_FUZZ_TRACE=1 to print the decoded steps when replaying.
//
// In random mode, the failing input is written to crash-<seed>-<run>.bin.

#include <csignal>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <random>
#include <string>
#include <vector>
#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>
#if __has_include(<sanitizer/common_interface_defs.h>)
#include <sanitizer/common_interface_defs.h>
#define HAVE_SANITIZER_DEATH_CALLBACK 1
#endif

extern "C" int LLVMFuzzerTestOneInput(std::uint8_t const* data, std::size_t size);

namespace {

using Bytes = std::vector<std::uint8_t>;

// Input being run, dumped on a crash (async-signal-safe: no allocation).
Bytes g_current;
char g_crash_file[64] = "";

void dump_current() {
  if (g_crash_file[0] == '\0') return;
  int const fd = ::open(g_crash_file, O_WRONLY | O_CREAT | O_TRUNC, 0644); // NOLINT(cppcoreguidelines-pro-type-vararg)
  if (fd < 0) return;
  [[maybe_unused]] auto n = ::write(fd, g_current.data(), g_current.size());
  ::close(fd);
  char const msg[] = "sllist_fuzz: failing input written to ";
  [[maybe_unused]] auto m1 = ::write(STDERR_FILENO, msg, sizeof msg - 1);
  [[maybe_unused]] auto m2 = ::write(STDERR_FILENO, g_crash_file, std::strlen(g_crash_file));
  [[maybe_unused]] auto m3 = ::write(STDERR_FILENO, "\n", 1);
}

void on_abort(int sig) {
  dump_current();
  std::signal(sig, SIG_DFL);
  std::raise(sig);
}

Bytes read_file(char const* path) {
  std::ifstream in(path, std::ios::binary);
  if (!in) {
    std::fprintf(stderr, "cannot read %s\n", path); // NOLINT(cppcoreguidelines-pro-type-vararg)
    std::exit(2); // NOLINT(concurrency-mt-unsafe)
  }
  return {std::istreambuf_iterator<char>(in), {}};
}

void write_file(std::string const& path, Bytes const& b) {
  std::ofstream(path, std::ios::binary).write(reinterpret_cast<char const*>(b.data()), // NOLINT(cppcoreguidelines-pro-type-reinterpret-cast)
                                              static_cast<std::streamsize>(b.size()));
}

// Runs `input` in a child process; true if it fails (signal or non-zero exit).
bool fails(Bytes const& input) {
  pid_t const pid = ::fork();
  if (pid == 0) {
    int const devnull = ::open("/dev/null", O_WRONLY); // NOLINT(cppcoreguidelines-pro-type-vararg)
    ::dup2(devnull, STDERR_FILENO);
    LLVMFuzzerTestOneInput(input.data(), input.size());
    std::_Exit(0);
  }
  int status = 0;
  ::waitpid(pid, &status, 0);
  return !WIFEXITED(status) || WEXITSTATUS(status) != 0;
}

// Greedy chunk removal (ddmin-like), then byte simplification.
Bytes minimize(Bytes input) {
  for (std::size_t chunk = input.size() / 2; chunk > 0; chunk /= 2) {
    for (std::size_t off = 0; off + chunk <= input.size();) {
      Bytes candidate = input;
      candidate.erase(candidate.begin() + static_cast<std::ptrdiff_t>(off),
                      candidate.begin() + static_cast<std::ptrdiff_t>(off + chunk));
      if (fails(candidate)) {
        input = std::move(candidate);
      } else {
        off += chunk;
      }
    }
  }
  for (auto& b : input) {
    for (std::uint8_t smaller = 0; smaller < b; ++smaller) {
      Bytes candidate = input;
      candidate[&b - input.data()] = smaller;
      if (fails(candidate)) {
        b = smaller;
        break;
      }
    }
  }
  return input;
}

} // namespace

int main(int argc, char** argv) {
  unsigned long seed = 1;
  unsigned long runs = 100000;
  std::size_t max_len = 512;
  char const* to_minimize = nullptr;
  std::vector<char const*> files;
  for (int i = 1; i < argc; ++i) {
    std::string const a = argv[i]; // NOLINT(cppcoreguidelines-pro-bounds-pointer-arithmetic)
    auto next = [&] {return i + 1 < argc ? argv[++i] : (std::exit(2), nullptr);}; // NOLINT
    if (a == "--seed") seed = std::stoul(next());
    else if (a == "--runs") runs = std::stoul(next());
    else if (a == "--max-len") max_len = std::stoul(next());
    else if (a == "--minimize") to_minimize = next();
    else if (a == "-h" || a == "--help") {
      std::puts("usage: sllist_fuzz [--seed S] [--runs N] [--max-len L] | FILE... | --minimize FILE");
      return 0;
    } else files.push_back(argv[i]); // NOLINT(cppcoreguidelines-pro-bounds-pointer-arithmetic)
  }

  if (to_minimize != nullptr) {
    Bytes const input = read_file(to_minimize);
    if (!fails(input)) {
      std::fprintf(stderr, "%s does not fail\n", to_minimize); // NOLINT(cppcoreguidelines-pro-type-vararg)
      return 1;
    }
    Bytes const m = minimize(input);
    std::string const out = std::string(to_minimize) + ".min";
    write_file(out, m);
    std::printf("minimized %zu -> %zu bytes: %s\n", input.size(), m.size(), out.c_str()); // NOLINT(cppcoreguidelines-pro-type-vararg)
    return 0;
  }

  if (!files.empty()) {
    for (char const* f : files) {
      Bytes const input = read_file(f);
      std::printf("running %s (%zu bytes)\n", f, input.size()); // NOLINT(cppcoreguidelines-pro-type-vararg)
      std::fflush(stdout);
      LLVMFuzzerTestOneInput(input.data(), input.size());
    }
    std::puts("ok");
    return 0;
  }

  std::signal(SIGABRT, on_abort);
#ifdef HAVE_SANITIZER_DEATH_CALLBACK
  __sanitizer_set_death_callback(dump_current);
#endif
  std::mt19937_64 gen(seed);
  g_current.reserve(max_len);
  for (unsigned long run = 0; run < runs; ++run) {
    std::size_t const len = 1 + gen() % max_len;
    g_current.resize(len);
    for (auto& b : g_current) b = static_cast<std::uint8_t>(gen());
    std::snprintf(g_crash_file, sizeof g_crash_file, "crash-%lu-%lu.bin", seed, run); // NOLINT(cppcoreguidelines-pro-type-vararg)
    LLVMFuzzerTestOneInput(g_current.data(), g_current.size());
  }
  std::printf("%lu runs, no failure\n", runs); // NOLINT(cppcoreguidelines-pro-type-vararg)
  return 0;
}
