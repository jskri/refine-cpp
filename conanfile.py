from conan import ConanFile
from conan.tools.cmake import CMake, CMakeDeps, CMakeToolchain, cmake_layout

class Refine(ConanFile):
    name, version = "refine", "0.1.0"
    # Header-only core (refine::refine) + an optional compiled library linking
    # OpenCL (refine::gpu), so the package has binaries.
    package_type = "library"
    settings = "os", "arch", "compiler", "build_type"
    options = {"shared": [True, False], "fPIC": [True, False], "with_opencl": [True, False]}
    default_options = {"shared": False, "fPIC": True, "with_opencl": True}
    exports_sources = "CMakeLists.txt", "include/*", "src/*", "cmake/*"

    def config_options(self):
        if self.settings.os == "Windows":
            del self.options.fPIC

    def configure(self):
        if self.options.shared:
            self.options.rm_safe("fPIC")

    def layout(self):
        cmake_layout(self)

    def requirements(self):
        if self.options.with_opencl:
            self.requires("opencl-icd-loader/2025.07.22")

    def build_requirements(self):
        # Only for tests and benchmarks: not propagated to consumers.
        self.test_requires("benchmark/1.10.0")
        self.test_requires("catch2/3.7.1")
        self.test_requires("rapidcheck/cci.20231215")

    def generate(self):
        CMakeDeps(self).generate()
        tc = CMakeToolchain(self)
        # ON rather than AUTO: with_opencl=True must fail if OpenCL isn't found.
        tc.cache_variables["REFINE_WITH_OPENCL"] = "ON" if self.options.with_opencl else "OFF"
        tc.generate()

    def build(self):
        c = CMake(self)
        # Only the library: tests/ and tools/ are not in exports_sources (and they are
        # on by default when refine is the top-level project).
        c.configure(variables={"BUILD_TESTING": "OFF", "REFINE_BUILD_BENCHMARKS": "OFF",
                               "REFINE_BUILD_TOOLS": "OFF"})
        c.build()

    def package(self):
        CMake(self).install()

    def package_info(self):
        # CMakeDeps generates refine-config.cmake from this (the installed
        # refineConfig.cmake is ignored), so the targets are declared here too.
        self.cpp_info.set_property("cmake_file_name", "refine")

        core = self.cpp_info.components["refine"]
        core.set_property("cmake_target_name", "refine::refine")
        core.bindirs = []
        core.libdirs = []

        if self.options.with_opencl:
            gpu = self.cpp_info.components["gpu"]
            gpu.set_property("cmake_target_name", "refine::gpu")
            gpu.libs = ["refine_gpu"]
            gpu.requires = ["refine", "opencl-icd-loader::opencl-icd-loader"]
