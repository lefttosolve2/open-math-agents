import OMAStatements.S_arxiv_2610_10894
import Mathlib

open OMA.S_arxiv_2610_10894

namespace OMA.P_arxiv_2610_10894

/-- ±1/3 is not a square in ℚ_3: its norm 3 has odd 3-adic valuation. -/
lemma no3 (x : ℚ_[3]) (h : x ^ 2 = 1 / 3 ∨ x ^ 2 = -1 / 3) : False := by
  have hn : ‖x‖ ^ 2 = 3 := by
    have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
      have := Padic.norm_p (p := 3); push_cast at this; exact this
    rw [← norm_pow]
    rcases h with h | h <;> rw [h] <;> simp [h3]
  have hx : x ≠ 0 := by rintro rfl; norm_num at hn
  rw [Padic.norm_eq_zpow_neg_valuation hx] at hn
  have : ((3:ℕ):ℝ) ^ (-x.valuation * 2) = ((3:ℕ):ℝ) ^ (1:ℤ) := by
    rw [zpow_mul, show (2:ℤ) = ((2:ℕ):ℤ) by rfl, zpow_natCast]; push_cast at hn ⊢; simpa using hn
  have := zpow_right_injective₀ (a := ((3:ℕ):ℝ)) (by norm_num) (by norm_num) this
  omega

/-- ±1/3 is not a square in ℚ_2: x would be a 2-adic unit with 3x² ≡ ±1 (mod 8). -/
lemma no2 (x : ℚ_[2]) (h : x ^ 2 = 1 / 3 ∨ x ^ 2 = -1 / 3) : False := by
  have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
    have := Padic.eq_padicNorm (p := 2) 3
    push_cast at this
    rw [this]
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 2) 3).2 (by norm_num)
  have hn : ‖x‖ ^ 2 = 1 := by
    rw [← norm_pow]
    rcases h with h | h <;> rw [h] <;> simp [h3]
  have hle : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  set X : ℤ_[2] := ⟨x, hle⟩ with hX
  have key : 3 * X ^ 2 = 1 ∨ 3 * X ^ 2 = -1 := by
    rcases h with h | h
    · left; apply Subtype.ext
      rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_one]
      show (3 : ℚ_[2]) * x ^ 2 = 1
      rw [h]; norm_num
    · right; apply Subtype.ext
      rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one]
      show (3 : ℚ_[2]) * x ^ 2 = -1
      rw [h]; norm_num
  have hd : ∀ a : ZMod (2 ^ 3), 3 * a ^ 2 ≠ 1 ∧ 3 * a ^ 2 ≠ -1 := by decide
  rcases key with k | k
  · have := congrArg (PadicInt.toZModPow 3) k
    simp only [map_mul, map_pow, map_ofNat, map_one] at this
    exact (hd _).1 this
  · have := congrArg (PadicInt.toZModPow 3) k
    simp only [map_mul, map_pow, map_ofNat, map_neg, map_one] at this
    exact (hd _).2 this

/-- In ℚ_p(i), z² = −1/3 forces re(z)·im(z) = 0, hence ±1/3 is a square in ℚ_p. -/
lemma red {p : ℕ} [Fact p.Prime] (hp : ∀ x : ℚ_[p], x ^ 2 = 1 / 3 ∨ x ^ 2 = -1 / 3 → False)
    (z : QuadraticAlgebra ℚ_[p] (-1) 0) : z ^ 2 ≠ algebraMap ℚ_[p] _ (-1 / 3) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp [pow_two] at hre him
  have h0 : z.re * z.im = 0 := by
    have h2 : (2 : ℚ_[p]) * (z.re * z.im) = 0 := by linear_combination him
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact absurd h2 two_ne_zero
    · exact h2
  rcases mul_eq_zero.1 h0 with h0 | h0
  · apply hp z.im; left; rw [h0] at hre; linear_combination -hre
  · apply hp z.re; right; rw [h0] at hre; linear_combination hre

end OMA.P_arxiv_2610_10894

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main :=
  ⟨OMA.P_arxiv_2610_10894.red (fun x hx => OMA.P_arxiv_2610_10894.no2 x hx),
    OMA.P_arxiv_2610_10894.red (fun x hx => OMA.P_arxiv_2610_10894.no3 x hx)⟩
