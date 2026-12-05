import OMAStatements.S_mo_477949
import Mathlib

open OMA.S_mo_477949

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p hB x w e
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold cost
  have h1 : ∀ s : Fin g, (∑ _i : Fin B, ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / B))
      = ∑ k : Fin B, ∑ j : Fin p, w j * x (e (s, k)) j := by
    intro s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    field_simp
  simp only [h1]
  rw [← Fintype.sum_prod_type' (fun s k => ∑ j : Fin p, w j * x (e (s, k)) j)]
  exact Equiv.sum_comp e (fun i => ∑ j : Fin p, w j * x i j)
