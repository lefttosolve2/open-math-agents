import OMAStatements.S_mo_504020
import Mathlib.Tactic

-- Problem: order isomorphic, non-isometric operator systems (MathOverflow 504020)
-- Credit: @yhay81
-- Test z = 1, -1, i and z = -b̄/|b| on the circle, and x = (b, -|b|) for the matrix;
-- conversely |Re(b z)| ≤ |b| and |Re(x̄₀ b x₁)| ≤ |b| |x₀| |x₁|.

namespace OMA.P504020

open ComplexOrder

theorem circle (a b c : ℂ) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + b * z + c * star z) ↔
      c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a := by
  constructor
  · intro h
    have h1 := Complex.nonneg_iff.1 (h 1 (by simp))
    have h2 := Complex.nonneg_iff.1 (h (-1) (by simp))
    have h3 := Complex.nonneg_iff.1 (h Complex.I (by simp))
    simp at h1 h2 h3
    have hc : c = star b := by
      apply Complex.ext <;> simp <;> linarith
    refine ⟨hc, ?_⟩
    rw [Complex.le_def]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, by linarith⟩
    by_cases hb : b = 0
    · subst hb; simp at hc; subst hc; simp; linarith
    · have hn : (‖b‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hb
      have hz : ‖-(star b) / (‖b‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_neg, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, div_self hn]
      have h4 := Complex.nonneg_iff.1 (h _ hz)
      have e : a + b * (-(star b) / (‖b‖ : ℂ)) + c * star (-(star b) / (‖b‖ : ℂ))
          = a - ((2 * ‖b‖ : ℝ) : ℂ) := by
        rw [hc]
        have hbb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
        have hnc : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
        simp only [star_div₀, star_neg, star_star, Complex.star_def, Complex.conj_ofReal] at *
        field_simp
        simp only [Complex.conj_conj]
        rw [mul_comm ((starRingEnd ℂ) b) b, hbb]
        push_cast; ring
      rw [e] at h4
      simp at h4
      linarith [h4.1]
  · rintro ⟨hc, ha⟩ z hz
    rw [Complex.le_def] at ha
    simp only [Complex.ofReal_re, Complex.ofReal_im] at ha
    subst hc
    have hw := Complex.abs_re_le_norm (b * z)
    rw [norm_mul, hz, mul_one] at hw
    have e : a + b * z + star b * star z = a + ((2 * (b * z).re : ℝ) : ℂ) := by
      rw [add_assoc, ← star_mul', Complex.star_def, Complex.add_conj]
    rw [e, Complex.nonneg_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · linarith [neg_abs_le (b * z).re]
    · linarith

end OMA.P504020

open OMA.S_mo_504020 OMA.P504020 ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_504020.main := by
  intro a b c
  refine ⟨circle a b c, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ↔
      star a = a ∧ star c = b := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.conjTranspose_apply]
    simp
    intro h1 h2
    exact ⟨by rw [← h2, Complex.conj_conj], h1⟩
  rw [hH]
  have hQ : ∀ x : Fin 2 → ℂ, star x ⬝ᵥ (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).mulVec x
      = star (x 0) * (a * x 0 + 2 * b * x 1) + star (x 1) * (2 * c * x 0 + a * x 1) := by
    intro x
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  simp only [hQ]
  have hbb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  constructor
  · rintro ⟨⟨ha, hcb⟩, hpos⟩
    have hc : c = star b := by rw [← hcb, star_star]
    subst hc
    have him : a.im = 0 := Complex.conj_eq_iff_im.1 ha
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, a = r := ⟨a.re, Complex.ext rfl (by simp [him])⟩
    refine ⟨rfl, ?_⟩
    rw [Complex.real_le_real]
    by_cases hb : b = 0
    · have h1 := hpos ![1, 0]
      simp [hb] at h1
      subst hb; simpa using h1
    · have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
      have h1 := hpos ![b, -((‖b‖ : ℝ) : ℂ)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have e : star b * ((r : ℂ) * b + 2 * b * -((‖b‖ : ℝ) : ℂ)) +
          star (-((‖b‖ : ℝ) : ℂ)) * (2 * star b * b + (r : ℂ) * -((‖b‖ : ℝ) : ℂ))
          = ((2 * ‖b‖ ^ 2 * (r - 2 * ‖b‖) : ℝ) : ℂ) := by
        have hs : star (-((‖b‖ : ℝ) : ℂ)) = -((‖b‖ : ℝ) : ℂ) := by
          rw [star_neg, Complex.star_def, Complex.conj_ofReal]
        rw [hs]
        push_cast at hbb ⊢
        linear_combination ((r : ℂ) - 4 * (‖b‖ : ℂ)) * hbb
      rw [e, Complex.zero_le_real] at h1
      have h2 : 0 < 2 * ‖b‖ ^ 2 := by positivity
      linarith [(mul_nonneg_iff_of_pos_left h2).1 h1]
  · rintro ⟨rfl, ha⟩
    rw [Complex.le_def] at ha
    simp only [Complex.ofReal_re, Complex.ofReal_im] at ha
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, a = r := ⟨a.re, Complex.ext rfl (by simp [ha.2])⟩
    simp only [Complex.ofReal_re] at ha
    refine ⟨⟨by rw [Complex.star_def, Complex.conj_ofReal], star_star b⟩, fun x => ?_⟩
    set w := star (x 0) * b * x 1 with hwdef
    have h0 : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    have h1 : star (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    have hw : w + star (x 1) * star b * x 0 = ((2 * w.re : ℝ) : ℂ) := by
      rw [show star (x 1) * star b * x 0 = star w by
        rw [hwdef]; simp only [star_mul', star_star]; ring]
      rw [Complex.star_def, Complex.add_conj]
    have e : star (x 0) * ((r : ℂ) * x 0 + 2 * b * x 1) +
        star (x 1) * (2 * star b * x 0 + (r : ℂ) * x 1)
        = ((r * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 4 * w.re : ℝ) : ℂ) := by
      rw [hwdef] at hw
      push_cast at h0 h1 hw ⊢
      linear_combination (r : ℂ) * h0 + (r : ℂ) * h1 + 2 * hw
    rw [e, Complex.zero_le_real]
    have hwn : ‖w‖ = ‖x 0‖ * ‖b‖ * ‖x 1‖ := by
      rw [hwdef, norm_mul, norm_mul, norm_star]
    have hre := Complex.abs_re_le_norm w
    rw [hwn] at hre
    nlinarith [neg_abs_le w.re, mul_nonneg (norm_nonneg b) (sq_nonneg (‖x 0‖ - ‖x 1‖)),
      mul_nonneg (sub_nonneg.2 ha.1) (add_nonneg (sq_nonneg ‖x 0‖) (sq_nonneg ‖x 1‖))]
