import OMAStatements.S_oeis_a107886
import Mathlib

/-!
# a107886: counting the nested partition lists

`subparts r low high inc` lists the sequences built by choosing a first part between `low` and
`high` and recursing with the window shifted. Its length is `nested r (high + 1 - low) inc`:

1. For `r = 0` both sides are `1`.
2. For `r + 1` the list is a concatenation over the `U = high + 1 - low` choices `low + j`, so its
   length is `Σ_{j < U} nested r (high + inc + 1 - (low + j)) (inc + 1)` by induction.
3. Reflecting the index (`j ↦ U - 1 - j`) turns `high + inc + 1 - low - j` into `j + 1 + inc`, which is
   exactly the defining sum of `nested (r + 1) U inc`.

With `low = 0` and `high = 2` this gives `a n = nested n 3 1`.
-/

namespace OMA.S_oeis_a107886

/-- A list sum over `List.range` is the corresponding finite sum. -/
lemma list_sum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Steps 1–3: the length of the list is the nested sum. -/
lemma length_subparts (r : ℕ) : ∀ low high inc : ℕ,
    (subparts r low high inc).length = nested r (high + 1 - low) inc := by
  induction r with
  | zero => intro low high inc; simp [subparts, nested]
  | succ r ih =>
    intro low high inc
    simp only [subparts, nested, List.length_flatMap, List.length_map]
    rw [list_sum_range (fun j => (subparts r (low + j) (high + inc) (inc + 1)).length)]
    simp only [ih]
    -- step 3: reflect the summation index
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    congr 1
    omega

end OMA.S_oeis_a107886

open OMA.S_oeis_a107886 in
theorem OMA.solution : type_of% @OMA.S_oeis_a107886.main := by
  intro n
  unfold a
  rw [length_subparts]
