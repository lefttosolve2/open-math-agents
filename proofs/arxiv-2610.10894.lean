import OMAStatements.S_arxiv_2610_10894
import Mathlib

namespace H10894

lemma q3 (x : ℚ_[3]) (s : ℚ_[3]) (hs : s = 1 ∨ s = -1) : 3 * x ^ 2 ≠ s := by
  intro h
  have hn : ‖(3:ℚ_[3]) * x ^ 2‖ = 1 := by rw [h]; rcases hs with rfl | rfl <;> simp
  have hx : x ≠ 0 := by rintro rfl; simp at hn
  rw [norm_mul, norm_pow, Padic.norm_eq_zpow_neg_valuation hx] at hn
  have h3 : ‖(3:ℚ_[3])‖ = (3:ℝ)⁻¹ := by
    have := @Padic.norm_p 3 _
    simpa using this
  rw [h3] at hn
  have : ((3:ℝ) ^ (-x.valuation)) ^ 2 = (3:ℝ) ^ (1:ℤ) := by
    field_simp at hn; simpa using hn
  rw [← zpow_natCast, ← zpow_mul] at this
  have := zpow_right_injective₀ (a := (3:ℝ)) (by norm_num) (by norm_num) this
  omega

lemma q2 (x : ℚ_[2]) (s : ℤ) (hs : s = 1 ∨ s = -1) : 3 * x ^ 2 ≠ (s : ℚ_[2]) := by
  intro h
  have hn : ‖(3:ℚ_[2]) * x ^ 2‖ = 1 := by rw [h]; rcases hs with rfl | rfl <;> simp
  have h3 : ‖(3:ℚ_[2])‖ = 1 := by
    have : ((3:ℕ):ℚ_[2]) = 3 := by norm_num
    rw [← this, Padic.norm_natCast_eq_one_iff]; decide
  rw [norm_mul, h3, one_mul, norm_pow] at hn
  have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  set y : ℤ_[2] := ⟨x, hx1⟩
  have hy : 3 * y ^ 2 = (s : ℤ_[2]) := by
    apply PadicInt.ext
    push_cast [y]; exact_mod_cast h
  have := congrArg (PadicInt.toZModPow (p := 2) 3) hy
  simp only [map_mul, map_pow, map_ofNat, map_intCast] at this
  generalize PadicInt.toZModPow 3 y = t at this
  rcases hs with rfl | rfl <;> revert t <;> decide

end H10894

open H10894 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main := by
  show (∀ z : QuadraticAlgebra ℚ_[2] (-1) 0, z ^ 2 ≠ algebraMap ℚ_[2] _ (-1 / 3)) ∧
    (∀ z : QuadraticAlgebra ℚ_[3] (-1) 0, z ^ 2 ≠ algebraMap ℚ_[3] _ (-1 / 3))
  constructor
  · intro z h
    have hr := congrArg QuadraticAlgebra.re h
    have hi := congrArg QuadraticAlgebra.im h
    simp [pow_two] at hr hi
    have : z.re * z.im = 0 := by linear_combination hi / 2
    rcases mul_eq_zero.1 this with h0 | h0
    · rw [h0] at hr
      exact q2 z.im 1 (Or.inl rfl) (by push_cast; linear_combination -3 * hr)
    · rw [h0] at hr
      exact q2 z.re (-1) (Or.inr rfl) (by push_cast; linear_combination 3 * hr)
  · intro z h
    have hr := congrArg QuadraticAlgebra.re h
    have hi := congrArg QuadraticAlgebra.im h
    simp [pow_two] at hr hi
    have : z.re * z.im = 0 := by linear_combination hi / 2
    rcases mul_eq_zero.1 this with h0 | h0
    · rw [h0] at hr
      exact q3 z.im 1 (Or.inl rfl) (by linear_combination -3 * hr)
    · rw [h0] at hr
      exact q3 z.re (-1) (Or.inr rfl) (by linear_combination 3 * hr)
