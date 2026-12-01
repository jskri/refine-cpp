#!/bin/env python3

def shell_sort(a):
  h = 1
  while h < len(a)//3: # compute h
    h = 3*h + 1
  while h >= 1:
    for i in range(h, len(a)): # h-sort a
      j = i
      while j >= h and a[j-h] > a[j]: # insert a[i] before, with stride h
        a[j-h], a[j] = a[j], a[j-h]
        j = j-h
    h //= 3

if __name__ == "__main__":
  import sys
  a = list(int(s) for s in sys.stdin.read().split())
  shell_sort(a)
  print(a)

