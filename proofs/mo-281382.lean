import OMAStatements.S_mo_281382
import Mathlib.Tactic

-- Problem: Schinzel circles with minimum radius (MathOverflow 281382)
-- Credit: @yhay81
-- Clear denominators to (D x - a)^2 + (D y - b)^2 = R, bound x and y, and count in a box.

namespace OMA.P281382

theorem key (D a b R : ℤ) (hD : (D : ℚ) ≠ 0) (cx cy r : ℚ) (hx : cx = a / D) (hy : cy = b / D)
    (hr : r = R / D ^ 2) (x y : ℤ) :
    ((x : ℚ) - cx) ^ 2 + ((y : ℚ) - cy) ^ 2 = r ↔ (D * x - a) ^ 2 + (D * y - b) ^ 2 = R := by
  subst hx hy hr
  have e : ((x : ℚ) - a / D) ^ 2 + ((y : ℚ) - b / D) ^ 2
      = (((D * x - a) ^ 2 + (D * y - b) ^ 2 : ℤ) : ℚ) / D ^ 2 := by
    push_cast; field_simp
  rw [e, div_left_inj' (pow_ne_zero 2 hD)]
  exact_mod_cast Iff.rfl

theorem cnt (f : ℤ × ℤ → Prop) [DecidablePred f] (s : Finset (ℤ × ℤ)) (h : ∀ p, f p → p ∈ s) :
    {p | f p}.ncard = (s.filter f).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun hp => ⟨h p hp, hp⟩, fun hp => hp.2⟩

end OMA.P281382

open OMA.S_mo_281382 OMA.P281382

theorem OMA.solution : type_of% @OMA.S_mo_281382.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : pts (1/2, 1/2) (1/2) = {p | (2 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 = 2} := by
      ext p; exact key 2 1 1 2 (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    rw [e, cnt _ (Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2)]
    · decide +kernel
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 1)]
  · have e : pts (1/6, 1/6) (625/18) = {p | (6 * p.1 - 1) ^ 2 + (6 * p.2 - 1) ^ 2 = 1250} := by
      ext p; exact key 6 1 1 1250 (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    rw [e, cnt _ (Finset.Icc (-7) 7 ×ˢ Finset.Icc (-7) 7)]
    · decide +kernel
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (6 * x - 1), sq_nonneg (6 * y - 1)]
  · have e : pts (1/2, 0) (25/4) = {p | (2 * p.1 - 1) ^ 2 + (2 * p.2 - 0) ^ 2 = 25} := by
      ext p; exact key 2 1 0 25 (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    rw [e, cnt _ (Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3)]
    · decide +kernel
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 0)]
  · have e : pts (9/22, 5/22) (138125/242) = {p | (22 * p.1 - 9) ^ 2 + (22 * p.2 - 5) ^ 2 = 276250} := by
      ext p; exact key 22 9 5 276250 (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    rw [e, cnt _ (Finset.Icc (-24) 24 ×ˢ Finset.Icc (-24) 24)]
    · decide +kernel
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (22 * x - 9), sq_nonneg (22 * y - 5)]
  · have e : pts (1/2, 1/2) (5/2) = {p | (2 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 = 10} := by
      ext p; exact key 2 1 1 10 (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    rw [e, cnt _ (Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3)]
    · decide +kernel
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 1)]
  · have e : pts (1/6, 1/6) (4225/18) = {p | (6 * p.1 - 1) ^ 2 + (6 * p.2 - 1) ^ 2 = 8450} := by
      ext p; exact key 6 1 1 8450 (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    rw [e, cnt _ (Finset.Icc (-16) 16 ×ˢ Finset.Icc (-16) 16)]
    · decide +kernel
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (6 * x - 1), sq_nonneg (6 * y - 1)]
  · have e : pts (1/2, 0) (625/4) = {p | (2 * p.1 - 1) ^ 2 + (2 * p.2 - 0) ^ 2 = 625} := by
      ext p; exact key 2 1 0 625 (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    rw [e, cnt _ (Finset.Icc (-13) 13 ×ˢ Finset.Icc (-13) 13)]
    · decide +kernel
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 0)]
