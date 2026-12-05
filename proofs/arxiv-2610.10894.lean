import OMAStatements.S_arxiv_2610_10894
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main := by
  have red : ∀ {p : ℕ} [Fact p.Prime] (z : QuadraticAlgebra ℚ_[p] (-1) 0),
      z ^ 2 = algebraMap ℚ_[p] _ (-1 / 3) → ∃ x : ℚ_[p], 3 * x ^ 2 = 1 ∨ 3 * x ^ 2 = -1 := by
    intro p _ z h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] at hre him
    have hm : z.re * z.im = 0 := by linear_combination him / 2
    rcases mul_eq_zero.mp hm with h0 | h0
    · refine ⟨z.im, Or.inl ?_⟩
      rw [h0] at hre
      linear_combination -3 * hre
    · refine ⟨z.re, Or.inr ?_⟩
      rw [h0] at hre
      linear_combination 3 * hre
  have val : ∀ {p : ℕ} [Fact p.Prime] (x : ℚ_[p]), (3 * x ^ 2 = 1 ∨ 3 * x ^ 2 = -1) →
      2 * x.valuation + (3 : ℚ_[p]).valuation = 0 := by
    intro p _ x h
    have hy : (3 * x ^ 2) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    have hx : x ≠ 0 := by rintro rfl; norm_num at hy
    have := congrArg Padic.valuation hy
    rw [Padic.valuation_pow, Padic.valuation_one,
      Padic.valuation_mul three_ne_zero (pow_ne_zero 2 hx), Padic.valuation_pow] at this
    push_cast at this
    omega
  constructor
  · intro z h
    obtain ⟨x, hx⟩ := red z h
    have hv := val x hx
    have h3 : (3 : ℚ_[2]).valuation = 0 := by
      rw [show (3 : ℚ_[2]) = ((3 : ℕ) : ℚ_[2]) by norm_num, Padic.valuation_natCast,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      rfl
    have hxv : x.valuation = 0 := by omega
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    have hn : ‖x‖ ≤ 1 := by rw [Padic.norm_eq_zpow_neg_valuation hx0, hxv]; simp
    let X : ℤ_[2] := ⟨x, hn⟩
    have hX : (X : ℚ_[2]) = x := rfl
    have hXe : 3 * X ^ 2 = 1 ∨ 3 * X ^ 2 = -1 := by
      rcases hx with h | h
      · left
        apply Subtype.ext
        change ((3 * X ^ 2 : ℤ_[2]) : ℚ_[2]) = ((1 : ℤ_[2]) : ℚ_[2])
        push_cast
        rw [hX]
        exact h
      · right
        apply Subtype.ext
        change ((3 * X ^ 2 : ℤ_[2]) : ℚ_[2]) = ((-1 : ℤ_[2]) : ℚ_[2])
        push_cast
        rw [hX]
        exact h
    rcases hXe with h | h
    · have h' := congrArg (PadicInt.toZModPow 3) h
      simp only [map_mul, map_pow, map_one, map_ofNat] at h'
      generalize (PadicInt.toZModPow 3) X = t at h'
      revert t
      decide
    · have h' := congrArg (PadicInt.toZModPow 3) h
      simp only [map_mul, map_pow, map_one, map_neg, map_ofNat] at h'
      generalize (PadicInt.toZModPow 3) X = t at h'
      revert t
      decide
  · intro z h
    obtain ⟨x, hx⟩ := red z h
    have hv := val x hx
    have h3 : (3 : ℚ_[3]).valuation = 1 := by
      have := Padic.valuation_p (p := 3)
      exact_mod_cast this
    omega
