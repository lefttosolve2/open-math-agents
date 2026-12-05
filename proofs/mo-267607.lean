import OMAStatements.S_mo_267607
import Mathlib

/-!
# Proof for `mo-267607`

Proves `OMA.S_mo_267607.main`:
* `V lam x y = (x^2 - y^2)^2 + (2 - lam) * x^2 * y^2`, so `lam ≤ 2` gives nonnegativity, while
  `V lam 1 1 = 2 - lam` gives the converse.
* When `2 < lam`, taking `y = x` gives `V lam x x = -(lam - 2) * x^4`, which drops below any `M`
  for `x = max 1 (1 + (-M) / (lam - 2))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun hlam M => ?_⟩
  · have h11 := h 1 1
    simp only [OMA.S_mo_267607.V] at h11
    linarith
  · simp only [OMA.S_mo_267607.V]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y)]
  · let c : ℝ := lam - 2
    have hc : 0 < c := by dsimp [c]; linarith
    let x : ℝ := max 1 (1 + (-M) / c)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hxm : 1 + (-M) / c ≤ x := le_max_right _ _
    have hxpow : x ≤ x ^ 4 := by
      have : x ^ 1 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by decide)
      simpa using this
    refine ⟨x, x, ?_⟩
    simp only [OMA.S_mo_267607.V]
    have hmul : c * (1 + (-M) / c) ≤ c * x ^ 4 :=
      mul_le_mul_of_nonneg_left (hxm.trans hxpow) hc.le
    have hid : c * (1 + (-M) / c) = c - M := by
      field_simp [hc.ne']
      ring
    have hV : x ^ 4 + x ^ 4 - lam * x ^ 2 * x ^ 2 = -(c * x ^ 4) := by
      dsimp [c]; ring
    linarith
