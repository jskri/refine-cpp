#!/bin/env python3

def insertion_sort(a):
  if len(a) > 0:
    i = 1
    while i < len(a):
      j = i
      while j > 0 and a[j-1] > a[j]:
        a[j-1], a[j] = a[j], a[j-1]
        j -= 1
      i += 1

if __name__ == "__main__":
  import sys
  a = list(int(s) for s in sys.stdin.read().split())
  insertion_sort(a)
  print(a)

