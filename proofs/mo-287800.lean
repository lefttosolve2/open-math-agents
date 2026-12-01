import OMAStatements.S_mo_287800
import Mathlib

namespace OMA.P_mo_287800

lemma norm_sq_le (v : Fin 2 → ℤ) : ‖v‖ ^ 2 ≤ 2 * ((v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2) := by
  have h1 : ‖v‖ ≤ |(v 0 : ℝ)| + |(v 1 : ℝ)| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Int.norm_eq_abs]
      have := abs_nonneg (v 1 : ℝ)
      linarith
    · simp only [Fin.mk_one, Int.norm_eq_abs]
      have := abs_nonneg (v 0 : ℝ)
      linarith
  have h0 : 0 ≤ ‖v‖ := norm_nonneg v
  have h2 : ‖v‖ ^ 2 ≤ (|(v 0 : ℝ)| + |(v 1 : ℝ)|) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_abs (v 0 : ℝ), sq_abs (v 1 : ℝ), sq_nonneg (|(v 0 : ℝ)| - |(v 1 : ℝ)|)]

lemma norm_pos' (v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}) : 0 < ‖v.1‖ := by
  rw [norm_pos_iff]
  intro h
  have := v.2
  rw [h] at this
  simp at this

noncomputable def f (t : ℝ) (v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}) : ℝ :=
  ((((v.1 0 : ℝ)) ^ 2 / t + t * (v.1 1 : ℝ) ^ 2) ^ 2)⁻¹

lemma f_nonneg (t : ℝ) (v) : 0 ≤ f t v := by
  unfold f
  positivity

lemma f_le (t : ℝ) (ht : 1 ≤ t) (v) : f t v ≤ (2 * t) ^ 2 * (‖v.1‖ ^ 4)⁻¹ := by
  have hN := norm_pos' v
  have h1 := norm_sq_le v.1
  have ht0 : 0 < t := by linarith
  set a : ℝ := (v.1 0 : ℝ)
  set b : ℝ := (v.1 1 : ℝ)
  set Q : ℝ := a ^ 2 / t + t * b ^ 2 with hQ
  have h2 : ‖v.1‖ ^ 2 ≤ 2 * t * Q := by
    have : 2 * t * Q = 2 * a ^ 2 + 2 * t ^ 2 * b ^ 2 := by
      rw [hQ]; field_simp
    rw [this]
    nlinarith [sq_nonneg b, mul_nonneg (sq_nonneg b) (by nlinarith : (0:ℝ) ≤ t ^ 2 - 1)]
  have hQpos : 0 < Q := by
    have : 0 < ‖v.1‖ ^ 2 := by positivity
    have h3 : 0 < 2 * t * Q := lt_of_lt_of_le this h2
    have h4 : 0 < 2 * t := by positivity
    exact (mul_pos_iff_of_pos_left h4).1 h3
  have h5 : (‖v.1‖ ^ 2) ^ 2 ≤ (2 * t * Q) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  show (Q ^ 2)⁻¹ ≤ _
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h5]

lemma f_summable (t : ℝ) (ht : 1 ≤ t) : Summable (f t) := by
  have h0 : Summable fun (x : Fin 2 → ℤ) => ‖x‖ ^ (-(4:ℝ)) :=
    EisensteinSeries.summable_one_div_norm_rpow (by norm_num)
  have h1 : Summable fun (v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}) => ‖v.1‖ ^ (-(4:ℝ)) :=
    h0.comp_injective Subtype.val_injective
  have h2 := h1.mul_left ((2 * t) ^ 2)
  refine Summable.of_nonneg_of_le (f_nonneg t) ?_ h2
  intro v
  have := f_le t ht v
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
  exact this

lemma zeta_eq (t : ℝ) :
    OMA.S_mo_287800.zetaOne (Matrix.diagonal ![1 / t, t]) 2 = (((1 / 2 : ℝ) * ∑' v, f t v : ℝ) : ℂ) := by
  unfold OMA.S_mo_287800.zetaOne
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  · push_cast; rfl
  · congr 1
    funext v
    have hQ : (∑ i : Fin 2, ∑ j : Fin 2, (v.1 i : ℝ) * (Matrix.diagonal ![1 / t, t] : Matrix (Fin 2) (Fin 2) ℝ) i j * (v.1 j : ℝ))
        = (v.1 0 : ℝ) ^ 2 / t + t * (v.1 1 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_two, Matrix.diagonal]
      ring
    rw [hQ, Complex.cpow_neg, Complex.cpow_ofNat]
    unfold f
    push_cast
    rfl

end OMA.P_mo_287800

open OMA.P_mo_287800 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287800.main) := by
  intro h
  obtain ⟨c, α, hc⟩ := h 2 (by norm_num)
  have ht1 : (1:ℝ) ≤ |c| + 2 := by have := abs_nonneg c; linarith
  have ht0 : (0:ℝ) < |c| + 2 := by linarith
  have hg : (Matrix.diagonal ![1 / (|c| + 2), |c| + 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · simp; positivity
    · simp; positivity
  have hdet : (Matrix.diagonal ![1 / (|c| + 2), |c| + 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp
    field_simp
  have key := hc _ hg
  rw [hdet, Real.one_rpow, mul_one, zeta_eq, Complex.norm_real, Real.norm_eq_abs] at key
  have hs := f_summable _ ht1
  have hle := hs.le_tsum ⟨![1, 0], by simp⟩ (fun j _ => f_nonneg _ j)
  have hval : f (|c| + 2) ⟨![1, 0], by simp⟩ = (|c| + 2) ^ 2 := by
    unfold f
    simp
  rw [hval] at hle
  have := le_abs_self ((1 / 2 : ℝ) * ∑' v, f (|c| + 2) v)
  nlinarith [abs_nonneg c, le_abs_self c]
