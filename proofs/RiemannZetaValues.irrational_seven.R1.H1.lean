import OMAReductions.R_RiemannZetaValues_irrational_seven_R1
import Mathlib

/-! Arbitrarily good nonzero approximations `q S - p` make `S = ∑ 1/(2n+1)^7` irrational
(a rational `a/b` has `|q S - p| ≥ 1/b` when nonzero), and `ζ(7) = (128/127) S`. -/

namespace IrrSevenBridge

lemma irr_of_approx (S : ℝ) (h : ∀ ε : ℝ, 0 < ε → ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * S - (p : ℝ)| ∧ |(q : ℝ) * S - (p : ℝ)| < ε) : Irrational S := by
  rintro ⟨r, hr⟩
  have hb : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨p, q, h0, h1⟩ := h (1 / r.den) (by positivity)
  have hS : S = (r.num : ℝ) / r.den := by rw [← hr, Rat.cast_def]
  have hm : (q : ℝ) * S - p = (((q : ℤ) * r.num - p * r.den : ℤ) : ℝ) / r.den := by
    rw [hS]; push_cast; field_simp
  rw [hm, abs_div, abs_of_pos hb] at h0 h1
  have hne : ((q : ℤ) * r.num - p * r.den : ℤ) ≠ 0 := by
    intro e; rw [e] at h0; simp at h0
  have h2 : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * r.den : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have h3 : (1 : ℝ) / r.den ≤ |(((q : ℤ) * r.num - p * r.den : ℤ) : ℝ)| / r.den :=
    div_le_div_of_nonneg_right h2 hb.le
  linarith

lemma zeta_seven : riemannZeta 7 =
    (((∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) * ((128 / 127 : ℚ) : ℝ) : ℝ) : ℂ) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (k := 7) (by norm_num)
  push_cast at hz
  rw [hz]
  set f : ℕ → ℝ := fun k => 1 / (k : ℝ) ^ 7 with hf
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have he : Summable fun k => f (2 * k) :=
    hs.comp_injective (fun a b h => by omega)
  have ho : Summable fun k => f (2 * k + 1) :=
    hs.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd he ho
  have hev : (∑' k, f (2 * k)) = (1 / 128) * ∑' k, f k := by
    rw [← tsum_mul_left]
    congr 1; ext k; simp only [hf]; push_cast; ring
  have hodd : (∑' k, f (2 * k + 1)) = ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7 := rfl
  have hZ : (∑' k, f k) = (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) * (128 / 127) := by
    rw [← hodd]; linarith
  have hc : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 7) = ((∑' k, f k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; congr 1; ext k; simp only [hf]; push_cast; rfl
  rw [hc, hZ]
  push_cast
  rfl

end IrrSevenBridge

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_seven_R1.H1 := by
  intro h
  refine ⟨_, ?_, IrrSevenBridge.zeta_seven⟩
  exact (IrrSevenBridge.irr_of_approx _ h).mul_ratCast (by norm_num)
