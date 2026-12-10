import OMAStatements.S_mo_396048
import Mathlib

open Polynomial

namespace MO396048Aux

theorem not_irr_of_mul (p a b : ℚ[X]) (h : p = a * b) (ha : a.natDegree ≠ 0)
    (hb : b.natDegree ≠ 0) : ¬ Irreducible p := by
  intro hp
  rw [h] at hp
  rcases hp.isUnit_or_isUnit rfl with hu | hu
  · exact ha (natDegree_eq_zero_of_isUnit hu)
  · exact hb (natDegree_eq_zero_of_isUnit hu)

theorem quartic : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
    (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2)) := by
  have h2 : (C 2 : ℚ[X]) = 2 := map_ofNat C 2
  have h4 : (C 4 : ℚ[X]) = 4 := map_ofNat C 4
  simp only [add_comp, pow_comp, X_comp, C_comp]
  rw [h2, h4]
  ring

end MO396048Aux

open MO396048Aux in
theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  refine ⟨⟨irreducible_X_sub_C 1, ?_⟩, ?_, ?_, quartic⟩
  · apply not_irr_of_mul _ (X - C 1) (X + C 1)
    · simp only [sub_comp, X_comp, C_comp]
      have h1 : (C 1 : ℚ[X]) = 1 := C_1
      rw [h1]; ring
    · rw [natDegree_X_sub_C]; norm_num
    · rw [natDegree_X_add_C]; norm_num
  · have hm : (X ^ 2 + C 4 : ℚ[X]).Monic := by monicity!
    have hd : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
    nlinarith [sq_nonneg x]
  · rw [quartic]
    apply not_irr_of_mul _ _ _ rfl
    · have : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
    · have : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
