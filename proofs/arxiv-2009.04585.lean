import OMAStatements.S_arxiv_2009_04585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  classical
  intro ι N _ _ v q hq w
  apply Set.Finite.subset (Set.finite_Iic (fun _ : ι => (q w).toNat))
  intro a ha
  simp only [Set.mem_setOf_eq] at ha
  rw [Set.mem_Iic]
  intro i
  have h1 : ∑ j, (a j : ℤ) * q (v j) = q w := by
    rw [← ha, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul, nsmul_eq_mul]
  have h2 : (a i : ℤ) * q (v i) ≤ ∑ j, (a j : ℤ) * q (v j) := by
    apply Finset.single_le_sum (f := fun j => (a j : ℤ) * q (v j))
    · intro j _
      exact mul_nonneg (Int.natCast_nonneg _) (hq j).le
    · exact Finset.mem_univ i
  have h3 : (a i : ℤ) ≤ (a i : ℤ) * q (v i) := by
    have := hq i
    nlinarith [Int.natCast_nonneg (a i)]
  show a i ≤ (q w).toNat
  omega
