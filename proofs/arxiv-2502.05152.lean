import OMAStatements.S_arxiv_2502_05152
import Mathlib

/-!
One term of a sum of natural numbers is at most the whole sum, and the whole sum is `1` by the
assignment constraint.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_05152.main := by
  intro I J K _ stations chargers x _ assignment i j hj
  calc ∑ k ∈ chargers, x i j k
      ≤ ∑ j' ∈ stations i, ∑ k ∈ chargers, x i j' k :=
        Finset.single_le_sum (f := fun j' => ∑ k ∈ chargers, x i j' k)
          (fun _ _ => Nat.zero_le _) hj
    _ = 1 := assignment i
