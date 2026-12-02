import OMAStatements.S_arxiv_2610_10894
import Mathlib

namespace OMA.S_arxiv_2610_10894

private lemma quad_sq_eq {p : ℕ} [Fact p.Prime] (z : QuadraticAlgebra ℚ_[p] (-1) 0)
    (hz : z ^ 2 = algebraMap ℚ_[p] _ (-1 / 3)) :
    (∃ a : ℚ_[p], a ^ 2 = -1 / 3) ∨ (∃ b : ℚ_[p], b ^ 2 = 1 / 3) := by
  rw [sq, Algebra.algebraMap_eq_smul_one] at hz
  have hre : z.re ^ 2 - z.im ^ 2 = -1 / 3 := by
    have h1 := congrArg QuadraticAlgebra.re hz
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
      smul_eq_mul, mul_one, neg_mul, one_mul] at h1
    linear_combination h1
  have him : 2 * z.re * z.im = 0 := by
    have h1 := congrArg QuadraticAlgebra.im hz
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
      smul_eq_mul, mul_zero, zero_mul, add_zero] at h1
    linear_combination h1
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  rcases mul_eq_zero.mp him with h2a | hb
  · have ha : z.re = 0 := (mul_eq_zero.mp h2a).resolve_left h2
    rw [ha] at hre
    right
    exact ⟨z.im, by linear_combination -hre⟩
  · rw [hb] at hre
    left
    exact ⟨z.re, by linear_combination hre⟩

private lemma no_sq_padic2 (c : ℚ_[2]) (hc : c = -1 / 3 ∨ c = 1 / 3) (x : ℚ_[2]) :
    x ^ 2 ≠ c := by
  intro hx
  have h3_norm : ‖(3 : ℚ_[2])‖ = 1 := by
    have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
      simpa using Padic.norm_p (p := 2)
    have h1_norm : ‖(1 : ℚ_[2])‖ = 1 := norm_one
    have hle : ‖(3 : ℚ_[2])‖ ≤ 1 := by
      have h : ‖(1 : ℚ_[2]) + 2‖ ≤ max ‖(1 : ℚ_[2])‖ ‖(2 : ℚ_[2])‖ :=
        Padic.nonarchimedean (1 : ℚ_[2]) (2 : ℚ_[2])
      rw [show (1 : ℚ_[2]) + 2 = 3 by norm_num, h1_norm, h2_norm] at h
      linarith [max_le (le_refl (1 : ℝ)) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)]
    have hge : 1 ≤ ‖(3 : ℚ_[2])‖ := by
      have h : ‖(3 : ℚ_[2]) + (-2)‖ ≤ max ‖(3 : ℚ_[2])‖ ‖(-2 : ℚ_[2])‖ :=
        Padic.nonarchimedean (3 : ℚ_[2]) (-2 : ℚ_[2])
      rw [show (3 : ℚ_[2]) + (-2) = 1 by norm_num, h1_norm, norm_neg, h2_norm] at h
      rcases le_max_iff.mp h with h3 | h2
      · exact h3
      · norm_num at h2
    linarith
  have hnorm_c : ‖c‖ = 1 := by
    rcases hc with rfl | rfl
    · rw [neg_div, norm_neg, one_div, norm_inv, h3_norm, inv_one]
    · rw [one_div, norm_inv, h3_norm, inv_one]
  have hnorm_x : ‖x‖ ≤ 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, hx, hnorm_c]
    nlinarith [norm_nonneg x]
  let xi : ℤ_[2] := ⟨x, hnorm_x⟩
  have h3x : (3 : ℤ_[2]) * xi ^ 2 = -1 ∨ (3 : ℤ_[2]) * xi ^ 2 = 1 := by
    rcases hc with rfl | rfl
    · left
      apply Subtype.ext
      push_cast
      change (3 : ℚ_[2]) * x ^ 2 = -1
      rw [hx]
      ring
    · right
      apply Subtype.ext
      push_cast
      change (3 : ℚ_[2]) * x ^ 2 = 1
      rw [hx]
      ring
  let r : ZMod (2 ^ 3) := PadicInt.toZModPow 3 xi
  have hr : (3 : ZMod (2 ^ 3)) * r ^ 2 = -1 ∨ (3 : ZMod (2 ^ 3)) * r ^ 2 = 1 := by
    rcases h3x with h | h
    · left
      have := congrArg (PadicInt.toZModPow 3) h
      simpa [r, map_ofNat] using this
    · right
      have := congrArg (PadicInt.toZModPow 3) h
      simpa [r, map_ofNat] using this
  have hno : ∀ u : ZMod (2 ^ 3), ¬ ((3 : ZMod (2 ^ 3)) * u ^ 2 = -1 ∨ (3 : ZMod (2 ^ 3)) * u ^ 2 = 1) := by
    decide
  exact hno r hr

private lemma no_sq_padic3 (c : ℚ_[3]) (hc : c = -1 / 3 ∨ c = 1 / 3) (x : ℚ_[3]) :
    x ^ 2 ≠ c := by
  intro hx
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hx
    exact hc0 hx.symm
  have hval_neg1 : Padic.valuation (-1 : ℚ_[3]) = 0 := by
    have h := Padic.valuation_mul (show (-1 : ℚ_[3]) ≠ 0 by norm_num) (show (-1 : ℚ_[3]) ≠ 0 by norm_num)
    simp at h
    omega
  have hval_3 : Padic.valuation (3 : ℚ_[3]) = 1 := by simp
  have hval_c : Padic.valuation c = -1 := by
    rcases hc with rfl | rfl
    · rw [show (-1 / 3 : ℚ_[3]) = (-1) * (3 : ℚ_[3])⁻¹ by ring,
        Padic.valuation_mul (by norm_num) (by norm_num), hval_neg1, Padic.valuation_inv, hval_3]
      omega
    · rw [one_div, Padic.valuation_inv, hval_3]
  have hval_sq : Padic.valuation (x ^ 2) = 2 * Padic.valuation x := by
    rw [sq, Padic.valuation_mul hx0 hx0]
    ring
  rw [hx, hval_c] at hval_sq
  omega

lemma solution_aux :
    (∀ z : QuadraticAlgebra ℚ_[2] (-1) 0, z ^ 2 ≠ algebraMap ℚ_[2] _ (-1 / 3)) ∧
    (∀ z : QuadraticAlgebra ℚ_[3] (-1) 0, z ^ 2 ≠ algebraMap ℚ_[3] _ (-1 / 3)) := by
  constructor
  · intro z hz
    rcases quad_sq_eq z hz with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact no_sq_padic2 (-1 / 3) (Or.inl rfl) a ha
    · exact no_sq_padic2 (1 / 3) (Or.inr rfl) b hb
  · intro z hz
    rcases quad_sq_eq z hz with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact no_sq_padic3 (-1 / 3) (Or.inl rfl) a ha
    · exact no_sq_padic3 (1 / 3) (Or.inr rfl) b hb

end OMA.S_arxiv_2610_10894

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main := OMA.S_arxiv_2610_10894.solution_aux
