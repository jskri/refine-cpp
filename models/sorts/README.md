Sorting algorithms (selection, insertion, shell and merge sort) specified and proved correct in Rocq.

- SortCorrect.v: definition of a correct sort, on functions (`sort_correct`) and on `seq` (`sort_correct_seq`).

- Seq.v: `seq` record, a sequence given by a function `v : ℕ → A` and a length `len`.

- TotalPreorder.v: TotalPreorder typeclass.

- TotalPreorderNat.v: TotalPreorder instance for nat.

- Notations.v: Common notations.

- Proofs.v: lemmas shared by the *Proofs.v files (preorder facts, swaps, permutations).

- Selection.v: implementation of a selection sort.

- SelectionExamples.v: examples of selection sort.

- SelectionProofs.v: proof that the selection sort implementation is correct.

- Insertion.v: implementation of an insertion sort.

- InsertionExamples.v: examples of insertion sort.

- InsertionProofs.v: proof that the insertion sort implementation is correct.

- Shell.v: implementation of a Shell sort (Knuth gaps 1, 4, 13, 40, ...).

- ShellExamples.v: examples of Shell sort.

- ShellProofs.v: proof that the Shell sort implementation is correct.

- Merge.v: implementation of a top-down merge sort on `seq` (Seq.v).

- MergeExamples.v: examples of merge sort.

- MergeProofs.v: proof that the merge sort implementation is correct (`sort_correct_seq`).
