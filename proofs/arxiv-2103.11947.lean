import OMAStatements.S_arxiv_2103_11947
import Mathlib

open OMA.S_arxiv_2103_11947 Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  set φ : ℝ := 2 * Real.pi * θ with hφ
  set E := Complex.exp ((φ : ℂ) * I) with hE
  set F := Complex.exp (-(φ : ℂ) * I) with hF
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEF : E * F = 1 := by
    rw [hE, hF, ← Complex.exp_add, show (φ : ℂ) * I + -(φ : ℂ) * I = 0 by ring,
      Complex.exp_zero]
  have hFE : F = E⁻¹ := eq_inv_of_mul_eq_one_right hEF
  have hnE : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hnF : ‖F‖ = 1 := by
    rw [hF, show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hξ : ‖(q : ℂ) * E‖ < 1 := by
    rw [norm_mul, Complex.norm_real, hnE, mul_one, Real.norm_eq_abs]
    exact hq
  have hξ' : ‖(q : ℂ) * F‖ < 1 := by
    rw [norm_mul, Complex.norm_real, hnF, mul_one, Real.norm_eq_abs]
    exact hq
  have h1 : HasSum (fun n : ℕ => spectralTerm q θ n) (1 - (q : ℂ) * E)⁻¹ := by
    have := hasSum_geometric_of_norm_lt_one hξ
    have e : (fun n : ℕ => spectralTerm q θ n) = fun n : ℕ => ((q : ℂ) * E) ^ n := by
      funext n
      simp only [spectralTerm, Int.natAbs_natCast, mul_pow, hE, ← Complex.exp_nat_mul]
      congr 2
      rw [hφ]
      push_cast
      ring
    rw [e]
    exact this
  have h2 : HasSum (fun n : ℕ => spectralTerm q θ (-((n : ℤ) + 1)))
      ((q : ℂ) * F * (1 - (q : ℂ) * F)⁻¹) := by
    have := (hasSum_geometric_of_norm_lt_one hξ').mul_left ((q : ℂ) * F)
    have e : (fun n : ℕ => spectralTerm q θ (-((n : ℤ) + 1))) =
        fun n : ℕ => (q : ℂ) * F * ((q : ℂ) * F) ^ n := by
      funext n
      rw [← pow_succ']
      simp only [spectralTerm, show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, mul_pow, hF,
        ← Complex.exp_nat_mul]
      congr 2
      rw [hφ]
      push_cast
      ring
    rw [e]
    exact this
  rw [(h1.of_nat_of_neg_add_one h2).tsum_eq]
  have hc : ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) = (E + F) / 2 := by
    rw [← hφ, Complex.ofReal_cos]
    rfl
  rw [hc, hFE]
  have hd1 : 1 - (q : ℂ) * E ≠ 0 := by
    intro h
    have : (q : ℂ) * E = 1 := (sub_eq_zero.1 h).symm
    rw [this, norm_one] at hξ
    exact lt_irrefl _ hξ
  have hd2 : 1 - (q : ℂ) * E⁻¹ ≠ 0 := by
    intro h
    have : (q : ℂ) * E⁻¹ = 1 := (sub_eq_zero.1 h).symm
    rw [hFE, this, norm_one] at hξ'
    exact lt_irrefl _ hξ'
  have hd3 : 1 - 2 * (q : ℂ) * ((E + E⁻¹) / 2) + (q : ℂ) ^ 2 =
      (1 - (q : ℂ) * E) * (1 - (q : ℂ) * E⁻¹) := by
    field_simp
    ring
  have h4 : -(q : ℂ) + E ≠ 0 := by
    intro h
    apply hd2
    have hEq : E = q := by linear_combination h
    have hq0 : (q : ℂ) ≠ 0 := hEq ▸ hE0
    rw [hEq, mul_inv_cancel₀ hq0, sub_self]
  have h5 : E - (q : ℂ) ≠ 0 := by
    intro h
    apply h4
    linear_combination h
  rw [hd3]
  field_simp
  ring
