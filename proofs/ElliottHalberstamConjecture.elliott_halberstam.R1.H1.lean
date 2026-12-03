import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1
import Mathlib

/-! Given `θ < 1` and `A > 0`, pick `k` with `θ ≤ 1 - 1/(k+2)` and a natural `m ≥ A`. Since `E ≥ 0`
and `x^θ ≤ x^(1 - 1/(k+2))` for `x ≥ 1`, the sum at level `θ` is at most the sum at the larger level,
which the hypothesis bounds by `x / log^m x ≤ x / log^A x` once `x ≥ X₀` (as `log x ≥ 1` for `x ≥ 3`).
The finitely many `2 < x < X₀` are absorbed into the constant. -/

namespace EHR1H1

open ElliottHalberstamConjecture

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q := Real.iSup_nonneg (fun _ => abs_nonneg _)

theorem sum_mono (x : ℕ) {θ θ' : ℝ} (hx : 1 ≤ (x : ℝ)) (h : θ ≤ θ') :
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ'⌋₊, E x q := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx h))
  · intro q _ _
    exact E_nonneg x q

end EHR1H1

open EHR1H1 ElliottHalberstamConjecture in
theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1.H1 := by
  intro h θ hθ A hA
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - θ))
  have hθk : θ ≤ 1 - 1 / ((k : ℝ) + 2) := by
    have h1 : 0 < 1 - θ := by linarith
    have h2 : 1 / ((k : ℝ) + 2) ≤ 1 - θ := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ h1).mp hk
      nlinarith
    linarith
  obtain ⟨m, hm⟩ := exists_nat_ge A
  obtain ⟨X₀, hX⟩ := h k m
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℝ, g = fun x : ℕ =>
      (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q) * Real.log (x : ℝ) ^ A / (x : ℝ) := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ y ∈ Finset.range X₀, |g y| := Finset.sum_nonneg (fun y _ => abs_nonneg _)
  refine ⟨1 + ∑ y ∈ Finset.range X₀, |g y|, by positivity, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlogA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
  by_cases hxX : X₀ ≤ x
  · have h1 := sum_mono x (by linarith) hθk
    have h2 := hX x hxX
    have h3 : Real.log x ^ A ≤ Real.log x ^ (m : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 hm
    have h4 : (x : ℝ) / Real.log x ^ m ≤ x / Real.log x ^ A :=
      div_le_div_of_nonneg_left hxpos.le hlogA h3
    have h5 : (x : ℝ) / Real.log x ^ A ≤
        (1 + ∑ y ∈ Finset.range X₀, |g y|) * x / Real.log x ^ A := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (div_pos hxpos hlogA).le (by linarith)
    linarith
  · push_neg at hxX
    have hg : |g x| ≤ ∑ y ∈ Finset.range X₀, |g y| :=
      Finset.single_le_sum (f := fun y => |g y|) (fun y _ => abs_nonneg _)
        (Finset.mem_range.mpr hxX)
    have e : (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q) = g x * x / Real.log x ^ A := by
      rw [hgdef]
      field_simp
    rw [e]
    have hgx : g x ≤ 1 + ∑ y ∈ Finset.range X₀, |g y| := by
      have := le_abs_self (g x)
      linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgx hxpos.le) hlogA.le
