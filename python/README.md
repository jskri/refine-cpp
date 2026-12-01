You can use data files in ../data/ by remove the initial number count:

```
sed '1d' ../data/<data_file> | ./<python_script>
```

For instance:

```
sed '1d' ../data/numbers_10.txt | ./insertion_sort.py
```
