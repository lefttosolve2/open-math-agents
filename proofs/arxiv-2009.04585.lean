import OMAStatements.S_arxiv_2009_04585
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  let B : ι → ℕ := fun _ => Int.toNat (q w)
  have hpi : {a : ι → ℕ | ∀ i, a i ∈ Set.Iic (B i)} =
      Set.univ.pi (fun i => Set.Iic (B i)) := by
    ext a
    simp
    constructor
    · intro h i
      exact h i
    · intro h i
      exact h i
  have hbox : Set.Finite {a : ι → ℕ | ∀ i, a i ∈ Set.Iic (B i)} := by
    rw [hpi]
    exact Set.Finite.pi (fun i => Set.finite_Iic (B i))
  apply hbox.subset
  intro a ha
  have heq : ∑ i, (a i : ℤ) * q (v i) = q w := by
    rw [← ha]
    simp only [map_sum, map_nsmul, nsmul_eq_mul]
  have hnonneg : 0 ≤ q w := by
    rw [← heq]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hq i))
  intro i
  have hterm : (a i : ℤ) * q (v i) ≤ q w := by
    calc
      (a i : ℤ) * q (v i) ≤ ∑ j, (a j : ℤ) * q (v j) := by
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun j => (a j : ℤ) * q (v j))
          (fun j hj => mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hq j)))
          (Finset.mem_univ i)
      _ = q w := heq
  have hant : (a i : ℤ) ≤ q w := by
    have hp : 0 < q (v i) := hq i
    nlinarith
  exact (Int.le_toNat hnonneg).2 hant
