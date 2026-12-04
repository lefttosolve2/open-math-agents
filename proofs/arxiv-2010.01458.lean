import OMAStatements.S_arxiv_2010_01458

open MeasureTheory
open OMA.S_arxiv_2010_01458
namespace D7Activation

theorem whole : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  let c : ℝ := a⁻¹ * ξ
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hphase (b : ℝ) : (ξ : ℂ) * Complex.I + (-(a : ℂ) * (c + b) * Complex.I) =
      -(a : ℂ) * b * Complex.I := by
    dsimp [c]
    push_cast
    field_simp [haC]
    ring
  have hpoint (b : ℝ) : σ (c + b) * Complex.exp (-(a : ℂ) * b * Complex.I) =
      Complex.exp ((ξ : ℂ) * Complex.I) *
        (σ (c + b) * Complex.exp (-(a : ℂ) * (c + b) * Complex.I)) := by
    calc
      _ = σ (c + b) * Complex.exp ((ξ : ℂ) * Complex.I +
          (-(a : ℂ) * (c + b) * Complex.I)) := by rw [hphase]
      _ = _ := by rw [Complex.exp_add]; ring
  have hint : (∫ b : ℝ, σ (c + b) * Complex.exp (-(a : ℂ) * b * Complex.I)) =
      Complex.exp ((ξ : ℂ) * Complex.I) *
        (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) := by
    simp_rw [hpoint]
    rw [integral_const_mul]
    congr 1
    simpa only [Complex.ofReal_add] using
      (integral_add_left_eq_self (fun t : ℝ => σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) c)
  have hI : (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) ≠ 0 := by
    intro h
    apply hF
    simp only [activationFourier, h, mul_zero]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hn : 2 * (Real.pi : ℂ) * activationFourier σ a =
      ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I) := by
    unfold activationFourier
    rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  change Complex.exp ((ξ : ℂ) * Complex.I) =
    (2 * (Real.pi : ℂ) * activationFourier σ a)⁻¹ *
      ∫ b : ℝ, σ (c + b) * Complex.exp (-(a : ℂ) * b * Complex.I)
  rw [hint, hn, mul_left_comm, inv_mul_cancel₀ hI, mul_one]

end D7Activation

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := D7Activation.whole
