import OMAStatements.S_arxiv_2009_04585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  apply (Set.Finite.pi (t := fun _ : ι => Set.Iic (q w).toNat) (fun _ => Set.finite_Iic _)).subset
  intro a ha
  simp only [Set.mem_setOf_eq] at ha
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  intro i
  have hqw : q w = ∑ j, (a j : ℤ) * q (v j) := by
    rw [← ha, map_sum]
    simp [map_nsmul]
  have : (a i : ℤ) ≤ q w := by
    rw [hqw]
    calc (a i : ℤ) ≤ (a i : ℤ) * q (v i) :=
          le_mul_of_one_le_right (by positivity) (by have := hq i; omega)
      _ ≤ ∑ j, (a j : ℤ) * q (v j) :=
          Finset.single_le_sum (f := fun j => (a j : ℤ) * q (v j))
            (fun j _ => mul_nonneg (by positivity) (hq j).le) (Finset.mem_univ i)
  omega
