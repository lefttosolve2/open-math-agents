import OMAStatements.S_mo_179991
import Mathlib

/-!
Pure algebra with real powers. Part 1 uses `(p r) ^ (q - 1) = p ^ (q - 1) r ^ (q - 1)`. Part 2 uses
`x x ^ (q - 1) = x ^ q`. Part 3: with `u = 1 - x`, `u ^ q * powerSum q (y / u) = y ^ q + (1 - x - y) ^ q`,
so both sides reduce to the symmetric expression in `x ^ q, y ^ q, (1 - x - y) ^ q`; for the Renyi part
`exp ((1 - q) renyi q t) = powerSum q t` since the power sum is positive on `[0, 1]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have h : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  have key : ∀ a b : ℝ, 0 ≤ a → a < 1 → 0 ≤ b → a + b ≤ 1 →
      (1 - a) ^ q * OMA.S_mo_179991.powerSum q (b / (1 - a)) = b ^ q + (1 - a - b) ^ q := by
    intro a b _ ha1 hb hab
    have hu : 0 < 1 - a := by linarith
    have h1 : 1 - b / (1 - a) = (1 - a - b) / (1 - a) := by
      rw [eq_div_iff hu.ne', sub_mul, div_mul_cancel₀ _ hu.ne']
      ring
    have hq' : 0 < (1 - a) ^ q := Real.rpow_pos_of_pos hu q
    unfold OMA.S_mo_179991.powerSum
    rw [h1, Real.div_rpow hb hu.le, Real.div_rpow (by linarith) hu.le]
    linear_combination (b ^ q + (1 - a - b) ^ q) * mul_inv_cancel₀ hq'.ne'
  have hr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Real.exp ((1 - q) * OMA.S_mo_179991.renyi q t) = OMA.S_mo_179991.powerSum q t := by
    intro t h0 h1
    have ha := Real.rpow_nonneg h0 q
    have hb := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) q
    have hpos : 0 < OMA.S_mo_179991.powerSum q t := by
      unfold OMA.S_mo_179991.powerSum
      rcases h0.lt_or_eq with h2 | h2
      · have := Real.rpow_pos_of_pos h2 q
        linarith
      · have := Real.rpow_pos_of_pos (by rw [← h2]; norm_num : (0 : ℝ) < 1 - t) q
        linarith
    unfold OMA.S_mo_179991.renyi
    rw [mul_div_cancel₀ _ h, Real.exp_log hpos]
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold OMA.S_mo_179991.qInformation
    rw [Real.mul_rpow hp.le hr.le]
    linear_combination (-(p ^ (q - 1) - 1) * (r ^ (q - 1) - 1) * (1 - q)⁻¹) * mul_inv_cancel₀ h
  · intro x hx0 hx1
    have e1 : x * x ^ (q - 1) = x ^ q := by
      rw [Real.rpow_sub_one hx0.ne', mul_div_cancel₀ _ hx0.ne']
    have e2 : (1 - x) * (1 - x) ^ (q - 1) = (1 - x) ^ q := by
      rw [Real.rpow_sub_one (by linarith : (1 : ℝ) - x ≠ 0), mul_div_cancel₀ _ (by linarith)]
    unfold OMA.S_mo_179991.tsallis OMA.S_mo_179991.qInformation OMA.S_mo_179991.powerSum
    linear_combination (-(1 - q)⁻¹) * e1 + (-(1 - q)⁻¹) * e2
  · intro x y hx0 hx1 hy0 hy1 hxy _
    have k1 := key x y hx0 hx1 hy0 hxy
    have k2 := key y x hy0 hy1 hx0 (by linarith)
    rw [show 1 - y - x = 1 - x - y by ring] at k2
    have px : OMA.S_mo_179991.powerSum q x = x ^ q + (1 - x) ^ q := rfl
    have py : OMA.S_mo_179991.powerSum q y = y ^ q + (1 - y) ^ q := rfl
    have hux : 0 < 1 - x := by linarith
    have huy : 0 < 1 - y := by linarith
    refine ⟨?_, ?_⟩
    · unfold OMA.S_mo_179991.tsallis
      linear_combination (1 - q)⁻¹ * px + (1 - q)⁻¹ * k1 - (1 - q)⁻¹ * py - (1 - q)⁻¹ * k2
    · rw [hr x hx0 hx1.le, hr y hy0 hy1.le,
        hr (y / (1 - x)) (div_nonneg hy0 hux.le) ((div_le_one hux).2 (by linarith)),
        hr (x / (1 - y)) (div_nonneg hx0 huy.le) ((div_le_one huy).2 (by linarith))]
      linear_combination px + k1 - py - k2
