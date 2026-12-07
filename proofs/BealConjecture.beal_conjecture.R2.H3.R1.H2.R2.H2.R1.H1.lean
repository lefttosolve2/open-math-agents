import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Proof of R2.H3.R1.H2.R2.H2.R1.H1: Semistable Frey-Hellegouarch Curve for `a^3 + b^5 = 2 * (2^m)^2`

Proves `OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1.H1` completely from scratch with
zero `sorry`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R2_H2_R1_H1

lemma not_dvd_288 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 288 := by
  intro h
  have h1 : l ∣ 2 ^ 5 * 3 ^ 2 := by simpa [show 2 ^ 5 * 3 ^ 2 = 288 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma not_dvd_13824 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 13824 := by
  intro h
  have h1 : l ∣ 2 ^ 9 * 3 ^ 3 := by simpa [show 2 ^ 9 * 3 ^ 3 = 13824 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso; exact hc (Int.natCast_dvd.mp h1)
  · exact h2

end OMA.Proof_R2_H3_R1_H2_R2_H2_R1_H1

open OMA.Proof_R2_H3_R1_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro a b m ha hb hao hbo hg _hmod8 heq
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hsum_ge : 270 ≤ a ^ 3 + b ^ 5 := by
    have h1 : 3 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha3 3
    have h2 : 3 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left hb3 5
    omega
  have hm4 : 4 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm3 : m ≤ 3 := by omega
    have hpow : 2 * (2 ^ m) ^ 2 ≤ 2 * (2 ^ 3) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hm3) 2)
    omega
  have h512 : 512 ∣ a ^ 3 + b ^ 5 := by
    rw [heq, ← pow_mul, ← pow_succ']
    exact (show 512 = 2 ^ 9 by norm_num) ▸ pow_dvd_pow 2 (by omega)
  refine ⟨hm4, h512, ?_⟩
  have heqZ : (a : ℤ) ^ 3 + (b : ℤ) ^ 5 = 2 * ((2 : ℤ) ^ m) ^ 2 := by exact_mod_cast heq
  let E : WeierstrassCurve ℤ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -6 * (a : ℤ), a₆ := 8 * (2 : ℤ) ^ m }
  have hc4 : E.c₄ = 288 * (a : ℤ) := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hΔ : E.Δ = -13824 * (b : ℤ) ^ 5 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination 13824 * heqZ
  have hΔ0 : E.Δ ≠ 0 := by rw [hΔ]; exact mul_ne_zero (by norm_num) (pow_ne_zero 5 (by positivity))
  have hab : a.Coprime b := hg
  refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
  · intro l hl h5 hlΔ hlc4
    have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    rw [hΔ] at hlΔ; rw [hc4] at hlc4
    have hlb : (l : ℤ) ∣ b := hlZ.dvd_of_dvd_pow
      (int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_13824 hl h5) hlΔ)
    have hla : (l : ℤ) ∣ a :=
      int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_288 hl h5) hlc4
    exact hlZ.not_isUnit (hab.isCoprime.isUnit_of_dvd' hla hlb)
  · intro l hl h5
    have hnat : E.Δ.natAbs = 13824 * b ^ 5 := by
      rw [hΔ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; norm_num
    rw [hnat, Nat.factorization_mul (by norm_num) (pow_ne_zero 5 (by omega)), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_13824 hl h5), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right 5 _
