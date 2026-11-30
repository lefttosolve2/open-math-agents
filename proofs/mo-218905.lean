import OMAStatements.S_mo_218905
import Mathlib

-- Problem: MathOverflow 218905 (Ramification of the map from M_{1,1} to the j-line)
-- Credit: @scott-cmd11

namespace OMA.P_mo_218905

open OMA.S_mo_218905

private lemma dual_sq_eq_zero_of_fst_eq_zero {k : Type*} [CommRing k]
    {x : DualNumber k} (hx : x.fst = 0) : x ^ 2 = 0 := by
  rw [sq]
  ext
  · simp [hx]
  · simp [hx]

private lemma c4_cube_sub_c6_sq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end OMA.P_mo_218905

theorem OMA.solution : type_of% @OMA.S_mo_218905.main := by
  open OMA.S_mo_218905 OMA.P_mo_218905 in
  intro k _ _ E hE hj hsurj
  obtain ⟨D, hD, hmap, hsnd⟩ := hsurj 1
  have h10 : (1 : k) ≠ 0 := one_ne_zero
  apply h10
  rw [← hsnd]
  let f : DualNumber k →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  have hc4_fst : D.c₄.fst = E.c₄ := by
    have h := congrArg WeierstrassCurve.c₄ hmap
    simpa [WeierstrassCurve.map_c₄, f] using h
  have hc6_fst : D.c₆.fst = E.c₆ := by
    have h := congrArg WeierstrassCurve.c₆ hmap
    simpa [WeierstrassCurve.map_c₆, f] using h
  have hEΔ : E.Δ ≠ 0 := by
    rw [← WeierstrassCurve.coe_Δ']
    exact E.Δ'.ne_zero
  rcases hj with hj0 | hj1728
  · -- Case `E.j = 0`
    have hEc4 : E.c₄ = 0 := by
      have hmul : E.Δ * E.j = E.c₄ ^ 3 := by
        simp [WeierstrassCurve.j, ← mul_assoc, mul_inv_cancel₀ hEΔ]
      rw [hj0, mul_zero] at hmul
      exact eq_zero_of_pow_eq_zero hmul.symm
    have hDc4_sq : D.c₄ ^ 2 = 0 := dual_sq_eq_zero_of_fst_eq_zero (hc4_fst.trans hEc4)
    have hDc4_cube : D.c₄ ^ 3 = 0 := by
      rw [pow_succ, hDc4_sq, zero_mul]
    have hDj : (@WeierstrassCurve.j _ _ D hD) = 0 := by
      simp [WeierstrassCurve.j, hDc4_cube]
    rw [hDj]
    rfl
  · -- Case `E.j = 1728`
    have hEc6 : E.c₆ = 0 := by
      have hrel := c4_cube_sub_c6_sq E
      have hmul : E.Δ * E.j = E.c₄ ^ 3 := by
        simp [WeierstrassCurve.j, ← mul_assoc, mul_inv_cancel₀ hEΔ]
      rw [hj1728] at hmul
      have hsq : E.c₆ ^ 2 = 0 := by linear_combination -hrel - hmul
      exact sq_eq_zero_iff.mp hsq
    have hDc6_sq : D.c₆ ^ 2 = 0 := dual_sq_eq_zero_of_fst_eq_zero (hc6_fst.trans hEc6)
    have hDc4_cube : D.c₄ ^ 3 = 1728 * D.Δ := by
      have hrel := c4_cube_sub_c6_sq D
      rw [hDc6_sq, sub_zero] at hrel
      exact hrel
    have : D.IsElliptic := hD
    have hDj : (@WeierstrassCurve.j _ _ D hD) = 1728 := by
      simp only [WeierstrassCurve.j, hDc4_cube]
      have hinv : (↑D.Δ'⁻¹ : DualNumber k) * D.Δ = 1 := by
        simp [WeierstrassCurve.coe_Δ']
      calc (↑D.Δ'⁻¹ : DualNumber k) * (1728 * D.Δ)
          = 1728 * ((↑D.Δ'⁻¹ : DualNumber k) * D.Δ) := by ring
        _ = 1728 * 1 := by rw [hinv]
        _ = 1728 := mul_one _
    rw [hDj]
    have h1728 : (1728 : DualNumber k) = TrivSqZeroExt.inl (1728 : k) := by
      change ((1728 : ℕ) : DualNumber k) = TrivSqZeroExt.inl ((1728 : ℕ) : k)
      exact (map_natCast (TrivSqZeroExt.inlHom k k) 1728).symm
    rw [h1728]
    rfl
