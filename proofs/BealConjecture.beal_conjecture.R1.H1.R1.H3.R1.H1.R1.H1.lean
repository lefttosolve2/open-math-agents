import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H1_R1
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Proof of R1.H1.R1.H3.R1.H1.R1.H1: Coprimality, Mod-8, and Semistable `(5, p, 3)` Frey Curve

Proves `OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H1_R1.H1` completely from scratch with
zero `sorry`.
-/

namespace OMA.Proof_R1_H1_R1_H3_R1_H1_R1_H1

lemma not_dvd_144 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 144 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show 2 ^ 4 * 3 ^ 2 = 144 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma not_dvd_6912 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 6912 := by
  intro h
  have h1 : l ∣ 2 ^ 8 * 3 ^ 3 := by simpa [show 2 ^ 8 * 3 ^ 3 = 6912 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso; exact hc (Int.natCast_dvd.mp h1)
  · exact h2

lemma odd_pow_odd_mod8 {a x : ℕ} (ha : Odd a) (hx : Odd x) : a ^ x % 8 = a % 8 := by
  obtain ⟨m, rfl⟩ := hx
  have hsq : a ^ 2 % 8 = 1 := by
    obtain ⟨k, rfl⟩ := ha
    have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    have hev : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    obtain ⟨t, ht⟩ := hev; rw [h1, ht]; omega
  have hpow : ∀ n : ℕ, (a ^ 2) ^ n % 8 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  rw [pow_succ, pow_mul, Nat.mul_mod, hpow m, one_mul]
  exact Nat.mod_mod a 8

end OMA.Proof_R1_H1_R1_H3_R1_H1_R1_H1

open OMA.Proof_R1_H1_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro a b c p ha hb hc hab hp hp109 hb2 _hb15 _h3c _h29 _h1119 heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hbo : Odd b := Nat.odd_iff.mpr hb2
  have hac : a.Coprime c := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqc
    have hq_sum : q ∣ a ^ 5 + b ^ p := by rw [heq]; exact dvd_pow hqc (by norm_num)
    have hqb : q ∣ b := hq.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hqa (by norm_num))).mp hq_sum)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqa, hqb⟩) hab
  have hbc : b.Coprime c := by
    apply Nat.coprime_of_dvd
    intro q hq hqb hqc
    have hq_sum : q ∣ a ^ 5 + b ^ p := by rw [heq]; exact dvd_pow hqc (by norm_num)
    have hqa : q ∣ a := hq.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hqb hp.ne_zero)).mp hq_sum)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqa, hqb⟩) hab
  have hpar : (Even a ∧ Odd c ∧ b % 8 = c % 8) ∨ (Odd a ∧ Even c ∧ 8 ∣ a + b) := by
    rcases Nat.even_or_odd a with hae | hao
    · left
      have hco : Odd c := by
        rcases Nat.even_or_odd c with hce | hco
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨2, Nat.prime_two, even_iff_two_dvd.mp hae, even_iff_two_dvd.mp hce⟩) hac
        · exact hco
      have h8a : 8 ∣ a ^ 5 :=
        (show 8 = 2 ^ 3 by norm_num) ▸ (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hae) 3).trans (pow_dvd_pow a (by norm_num))
      have ha5 : a ^ 5 % 8 = 0 := Nat.mod_eq_zero_of_dvd h8a
      have hbp : b ^ p % 8 = b % 8 := odd_pow_odd_mod8 hbo hp_odd
      have hc3 : c ^ 3 % 8 = c % 8 := odd_pow_odd_mod8 hco (by decide)
      have hmod : (a ^ 5 + b ^ p) % 8 = c ^ 3 % 8 := congrArg (· % 8) heq
      rw [Nat.add_mod, ha5, zero_add, Nat.mod_mod, hbp, hc3] at hmod
      exact ⟨hae, hco, hmod⟩
    · right
      have hce : Even c := by
        have ha2 : a % 2 = 1 := Nat.odd_iff.mp hao
        have hsum2 : (a ^ 5 + b ^ p) % 2 = 0 := by
          rw [Nat.add_mod, Nat.pow_mod a, ha2, one_pow, Nat.pow_mod b, hb2, one_pow]; decide
        rw [heq] at hsum2
        exact even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hsum2))
      have h8c : 8 ∣ c ^ 3 :=
        (show 8 = 2 ^ 3 by norm_num) ▸ pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hce) 3
      have h8sum : (a ^ 5 + b ^ p) % 8 = 0 := by rw [heq]; exact Nat.mod_eq_zero_of_dvd h8c
      have ha5 : a ^ 5 % 8 = a % 8 := odd_pow_odd_mod8 hao (by decide)
      have hbp : b ^ p % 8 = b % 8 := odd_pow_odd_mod8 hbo hp_odd
      have h8ab : 8 ∣ a + b := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, ← ha5, ← hbp, ← Nat.add_mod]
        exact h8sum
      exact ⟨hao, hce, h8ab⟩
  refine ⟨⟨hac, hbc⟩, hpar, ?_⟩
  have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ p = (c : ℤ) ^ 3 := by exact_mod_cast heq
  let E : WeierstrassCurve ℤ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * (c : ℤ) ^ 2, a₆ := 2 * ((a : ℤ) ^ 5 - (b : ℤ) ^ p) }
  have hc4 : E.c₄ = 144 * (c : ℤ) ^ 2 := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hΔ : E.Δ = 6912 * (a : ℤ) ^ 5 * (b : ℤ) ^ p := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination 1728 * ((c : ℤ) ^ 3 + (a : ℤ) ^ 5 + (b : ℤ) ^ p) * heqZ.symm
  have hΔ0 : E.Δ ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 (by positivity))) (pow_ne_zero p (by positivity))
  have hnat : E.Δ.natAbs = 6912 * a ^ 5 * b ^ p := by
    rw [hΔ, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    norm_num
  refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_, ?_⟩
  · intro l hl h5 hlΔ hlc4
    have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    rw [hΔ] at hlΔ; rw [hc4] at hlc4
    have hlc : (l : ℤ) ∣ c := hlZ.dvd_of_dvd_pow
      (int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_144 hl h5) hlc4)
    have hlab : (l : ℤ) ∣ (a : ℤ) ^ 5 * (b : ℤ) ^ p :=
      int_dvd_of_prime_dvd_mul_const (c := 6912) hl (by simpa using not_dvd_6912 hl h5)
        (by simpa [mul_assoc] using hlΔ)
    rcases hlZ.dvd_or_dvd hlab with hla5 | hlbp
    · exact hlZ.not_isUnit (hac.isCoprime.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hla5) hlc)
    · exact hlZ.not_isUnit (hbc.isCoprime.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlbp) hlc)
  · intro l hl h5 hlb
    have hla_not : ¬ l ∣ a := fun hla => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlb⟩) hab
    rw [hnat, Nat.factorization_mul (by positivity) (pow_ne_zero p (by omega)), Finsupp.add_apply,
      Nat.factorization_mul (by norm_num) (pow_ne_zero 5 (by omega)), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_6912 hl h5), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hla_not, mul_zero, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right p _
  · intro l hl h5 hla
    have hlb_not : ¬ l ∣ b := fun hlb => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlb⟩) hab
    rw [hnat, Nat.factorization_mul (by positivity) (pow_ne_zero p (by omega)), Finsupp.add_apply,
      Nat.factorization_mul (by norm_num) (pow_ne_zero 5 (by omega)), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_6912 hl h5), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hlb_not, mul_zero, add_zero]
    exact dvd_mul_right 5 _
