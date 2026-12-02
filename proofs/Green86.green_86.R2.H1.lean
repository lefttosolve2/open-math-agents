import OMAReductions.R_Green86_green_86_R2
import Mathlib

/-!
# Bridge for Green's problem 86: real exponents from integer exponents

Suppose that for every integer `j ≥ 1` there is `n₀` such that every finite set `A ⊆ ℤ` with
`#A ≥ n₀` admits a dilation `θ` with `num(θ,t)^j ≤ #A` for all real `t`.  We derive the
corresponding statement for an arbitrary real exponent `c > 0`.

Take `j = ⌈c⁻¹⌉`, so that `j ≥ 1` and `j⁻¹ ≤ c`; feed it to the hypothesis to obtain `n₀`, and
use `max n₀ 1` as the new threshold, so that every admissible `A` satisfies `#A ≥ 1`.  For such an
`A` and the dilation `θ` supplied by the hypothesis we have `num^j ≤ #A` in `ℕ`, hence in `ℝ`

  `num^j ≤ #A`,  so  `num ≤ (#A)^(1/j)`,

because `num ≥ 0` and raising to the `j`-th power is strictly increasing on `[0,∞)` (this inverts
the exponent `1/j`).  Since `#A ≥ 1`, the map `t ↦ (#A)^t` is monotone, so `j⁻¹ ≤ c` gives

  `(#A)^(1/j) ≤ (#A)^c`.

Chaining the two inequalities yields `num ≤ (#A)^c` for every real `t`, as required.
-/

open OMA.R_Green86_green_86_R2

theorem OMA.solution : OMA.R_Green86_green_86_R2.H1 := by
  intro h c hc
  obtain ⟨n₀, hn₀⟩ := h ⌈c⁻¹⌉₊ (Nat.ceil_pos.2 (inv_pos.2 hc))
  refine ⟨max n₀ 1, ?_⟩
  intro A hA
  obtain ⟨θ, hθ⟩ := hn₀ A (le_trans (le_max_left _ _) hA)
  refine ⟨θ, fun t => ?_⟩
  have hcard : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast le_trans (le_max_right n₀ 1) hA
  have hnum : (0 : ℝ) ≤ (Green86.numInInterval A θ t : ℝ) := Nat.cast_nonneg _
  have hjpos : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 hc)
  have hcast : (Green86.numInInterval A θ t : ℝ) ^ (⌈c⁻¹⌉₊ : ℝ) ≤ (A.card : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hθ t
  have hkey : ((A.card : ℝ) ^ ((⌈c⁻¹⌉₊ : ℝ)⁻¹)) ^ (⌈c⁻¹⌉₊ : ℝ) = (A.card : ℝ) := by
    rw [← Real.rpow_mul (le_trans zero_le_one hcard)]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hjpos.ne'), Real.rpow_one]
  have hstep : (Green86.numInInterval A θ t : ℝ) ≤ (A.card : ℝ) ^ ((⌈c⁻¹⌉₊ : ℝ)⁻¹) :=
    (Real.rpow_le_rpow_iff hnum (Real.rpow_nonneg (le_trans zero_le_one hcard) _)
      (Nat.cast_pos.2 hjpos)).mp (by rw [hkey]; exact hcast)
  have hexp : ((⌈c⁻¹⌉₊ : ℝ)⁻¹) ≤ c := by
    have := inv_anti₀ (inv_pos.2 hc) (Nat.le_ceil c⁻¹)
    simpa [inv_inv] using this
  exact hstep.trans (Real.rpow_le_rpow_of_exponent_le hcard hexp)
