import OMAStatements.S_mo_179991
import Mathlib

open OMA.S_mo_179991

theorem OMA.mo179991_key (q x y : ℝ) (hx1 : x < 1) (hy0 : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 - x) ^ q * ((y / (1 - x)) ^ q + (1 - y / (1 - x)) ^ q) = y ^ q + (1 - x - y) ^ q := by
  have h1 : 0 < 1 - x := by linarith
  have h1' : 1 - x ≠ 0 := h1.ne'
  have hp : 0 < (1 - x) ^ q := Real.rpow_pos_of_pos h1 q
  have hp' : (1 - x) ^ q ≠ 0 := hp.ne'
  have h2 : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp
  have h3 : 0 ≤ 1 - x - y := by linarith
  rw [h2, Real.div_rpow hy0 h1.le, Real.div_rpow h3 h1.le]
  field_simp

theorem OMA.mo179991_pos (q u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 < u ^ q + (1 - u) ^ q := by
  rcases h1.lt_or_eq with h | h
  · have h2 : 0 < (1 - u) ^ q := Real.rpow_pos_of_pos (by linarith) q
    have h3 : 0 ≤ u ^ q := Real.rpow_nonneg h0 q
    linarith
  · subst h
    have h2 : (0 : ℝ) ≤ (1 - 1 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) q
    rw [Real.one_rpow]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hq' : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold OMA.S_mo_179991.qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp
    ring
  · intro x hx0 hx1
    have h1 : 0 < 1 - x := by linarith
    have hx0' : x ≠ 0 := hx0.ne'
    have h1' : 1 - x ≠ 0 := h1.ne'
    unfold OMA.S_mo_179991.tsallis OMA.S_mo_179991.powerSum OMA.S_mo_179991.qInformation
    rw [Real.rpow_sub_one hx0', Real.rpow_sub_one h1']
    field_simp
    ring
  · intro x y hx0 hx1 hy0 hy1 hxy _
    have hx1' : 0 < 1 - x := by linarith
    have hy1' : 0 < 1 - y := by linarith
    have hA := OMA.mo179991_key q x y hx1 hy0 hxy
    have hB := OMA.mo179991_key q y x hy1 hx0 (by linarith)
    rw [show 1 - y - x = 1 - x - y by ring] at hB
    have hux : 0 ≤ y / (1 - x) := div_nonneg hy0 hx1'.le
    have hux1 : y / (1 - x) ≤ 1 := (div_le_one hx1').mpr (by linarith)
    have huy : 0 ≤ x / (1 - y) := div_nonneg hx0 hy1'.le
    have huy1 : x / (1 - y) ≤ 1 := (div_le_one hy1').mpr (by linarith)
    have e : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        Real.exp ((1 - q) * renyi q u) = u ^ q + (1 - u) ^ q := by
      intro u h0 h1
      unfold OMA.S_mo_179991.renyi OMA.S_mo_179991.powerSum
      rw [mul_div_cancel₀ _ hq', Real.exp_log (OMA.mo179991_pos q u h0 h1)]
    constructor
    · unfold OMA.S_mo_179991.tsallis OMA.S_mo_179991.powerSum
      have t : ∀ a b P : ℝ, (a + b - 1) / (1 - q) + b * ((P - 1) / (1 - q)) =
          (a - 1 + b * P) / (1 - q) := by
        intro a b P
        field_simp
        ring
      rw [t, t, hA, hB]
      congr 1
      ring
    · rw [e x hx0 hx1.le, e y hy0 hy1.le, e _ hux hux1, e _ huy huy1]
      rw [mul_sub, mul_sub, hA, hB]
      ring
