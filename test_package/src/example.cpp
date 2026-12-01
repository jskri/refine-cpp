#include "refine/sllist.hpp"
#include <iostream>

int main() {
    rf::sl::list<int> l;
    l.push_front(2);
    l.push_front(1);
    for (int x : l) {
        std::cout << "refine/0.1.0 " << x << '\n';
    }
}
