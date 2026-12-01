#!/bin/env python3

def selection_sort(a):
  if len(a) == 0: return
  i = 0
  while i < len(a)-1:
    min = i
    j = i+1
    while j < len(a):
      if a[j] < a[min]: min = j
      j += 1
    a[i], a[min] = a[min], a[i]
    i += 1

if __name__ == "__main__":
  import sys
  a = list(int(s) for s in sys.stdin.read().split())
  selection_sort(a)
  print(a)

