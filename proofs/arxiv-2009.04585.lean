import OMAStatements.S_arxiv_2009_04585
import Mathlib

/-!
Apply `q` to `∑ a i • v i = w`: `q w = ∑ a i * q (v i)`, a sum of nonnegative integers in which
the term of index `i` is at least `a i`, because `q (v i) ≥ 1`. So every coordinate of a solution
is at most `q w`, and the solutions lie in a finite box.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  refine Set.Finite.subset
    (Set.Finite.pi (t := fun _ : ι => Set.Iic (q w).toNat) fun _ => Set.finite_Iic _) ?_
  intro a ha i _
  have h1 : q w = ∑ j, (a j : ℤ) * q (v j) := by
    rw [← (ha : ∑ j, a j • v j = w), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, nsmul_eq_mul]
  have h2 : (a i : ℤ) * q (v i) ≤ ∑ j, (a j : ℤ) * q (v j) :=
    Finset.single_le_sum (f := fun j => (a j : ℤ) * q (v j))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hq j).le) (Finset.mem_univ i)
  have h3 : (a i : ℤ) ≤ (a i : ℤ) * q (v i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by have := hq i; omega)
  have h4 : (a i : ℤ) ≤ q w := by
    rw [h1]
    exact h3.trans h2
  show a i ≤ (q w).toNat
  omega
