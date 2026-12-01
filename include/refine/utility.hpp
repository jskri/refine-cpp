#pragma once
#include <concepts>
#include <utility>
#include <variant>

namespace rf {

/// Overload set made of function objects, e.g. lambdas.
template<typename... Ts>
struct overloads : Ts... {
  using Ts::operator()...;
};

/// Pattern matching on a variant: calls the function that handles the active
/// alternative. Functions are given in the order of the alternatives.
template<typename... Ts, std::invocable<Ts&>... Fs>
decltype(auto) match(std::variant<Ts...>& v, Fs&&... fs) {
  return std::visit(rf::overloads{std::forward<Fs>(fs)...}, v);
}

template<typename... Ts, std::invocable<Ts const&>... Fs>
decltype(auto) match(std::variant<Ts...> const& v, Fs&&... fs) {
  return std::visit(rf::overloads{std::forward<Fs>(fs)...}, v);
}

template<typename... Ts, std::invocable<Ts&&>... Fs>
decltype(auto) match(std::variant<Ts...>&& v, Fs&&... fs) {
  return std::visit(rf::overloads{std::forward<Fs>(fs)...}, std::move(v));
}

} // namespace rf
