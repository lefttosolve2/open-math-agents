import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Proof of R1.H1.R1.H1.R1.H4.R1.H1: Coprimality, Parity, Mod-8, and Kraus (3,3,z) Frey Curve

Proves `OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1.H1` completely from scratch with
zero `sorry`, including Kraus's semistable Frey-Hellegouarch elliptic curve for all prime
exponents `z >= 5` on `WeierstrassCurve ℤ`.
-/

namespace OMA.Proof_R1_H1_R1_H1_R1_H4_R1_H1

lemma not_dvd_432 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 432 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 3 := by simpa [show 2 ^ 4 * 3 ^ 3 = 432 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma not_dvd_144 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 144 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show 2 ^ 4 * 3 ^ 2 = 144 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso
    exact hc (Int.natCast_dvd.mp h1)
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
    obtain ⟨t, ht⟩ := hev
    rw [h1, ht]
    omega
  have hpow : ∀ n : ℕ, (a ^ 2) ^ n % 8 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  rw [pow_succ, pow_mul, Nat.mul_mod, hpow m, one_mul]
  exact Nat.mod_mod a 8

end OMA.Proof_R1_H1_R1_H1_R1_H4_R1_H1

open OMA.Proof_R1_H1_R1_H1_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro a b c x y z ha hb hc hab hx2 hy2 hz2 hx hy hz _hxy heq
  have hac : a.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpc
    have hp_sum : p ∣ a ^ x + b ^ y := by rw [heq]; exact dvd_pow hpc (by omega)
    have hp_b : p ∣ b := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpa (by omega))).mp hp_sum)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hp_b⟩) hab
  have hbc : b.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpc
    have hp_sum : p ∣ a ^ x + b ^ y := by rw [heq]; exact dvd_pow hpc (by omega)
    have hp_a : p ∣ a := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hpb (by omega))).mp hp_sum)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hp_a, hpb⟩) hab
  have hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c) := by
    rcases Nat.even_or_odd a with hae | hao
    · have hbo : Odd b := by
        rcases Nat.even_or_odd b with hbe | hbo
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, even_iff_two_dvd.mp hae, even_iff_two_dvd.mp hbe⟩) hab
        · exact hbo
      have hco : Odd c := by
        rcases Nat.even_or_odd c with hce | hco
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, even_iff_two_dvd.mp hae, even_iff_two_dvd.mp hce⟩) hac
        · exact hco
      exact Or.inl ⟨hae, hbo, hco⟩
    · rcases Nat.even_or_odd b with hbe | hbo
      · have hco : Odd c := by
          rcases Nat.even_or_odd c with hce | hco
          · exfalso
            exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, even_iff_two_dvd.mp hbe, even_iff_two_dvd.mp hce⟩) hbc
          · exact hco
        exact Or.inr (Or.inl ⟨hao, hbe, hco⟩)
      · have hce : Even c := by
          have ha2 : a % 2 = 1 := Nat.odd_iff.mp hao
          have hb2 : b % 2 = 1 := Nat.odd_iff.mp hbo
          have hsum2 : (a ^ x + b ^ y) % 2 = 0 := by
            rw [Nat.add_mod, Nat.pow_mod a, ha2, one_pow, Nat.pow_mod b, hb2, one_pow]; decide
          rw [heq] at hsum2
          exact even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hsum2))
        exact Or.inr (Or.inr ⟨hao, hbo, hce⟩)
  have hmod8 : Even c → 8 ∣ a + b := by
    intro hce
    have hao : Odd a := by
      rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨hao, _, _⟩
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact hao
    have hbo : Odd b := by
      rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨_, hbo, _⟩
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact hbo
    have h8c : 8 ∣ c ^ z := by
      have : 2 ^ 3 ∣ c ^ z := (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hce) 3).trans (pow_dvd_pow c (by omega))
      simpa using this
    have h8sum : (a ^ x + b ^ y) % 8 = 0 := by rw [heq]; exact Nat.mod_eq_zero_of_dvd h8c
    have hax : a ^ x % 8 = a % 8 := odd_pow_odd_mod8 hao (hx.odd_of_ne_two (by omega))
    have hby : b ^ y % 8 = b % 8 := odd_pow_odd_mod8 hbo (hy.odd_of_ne_two (by omega))
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← hax, ← hby, ← Nat.add_mod]
    exact h8sum
  refine ⟨⟨hac, hbc⟩, hpar, hmod8, ?_⟩
  intro hx3 hy3 _hz5
  subst hx3; subst hy3
  have heqZ : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 = (c : ℤ) ^ z := by exact_mod_cast heq
  let E : WeierstrassCurve ℤ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 3 * (a : ℤ) * b, a₆ := (a : ℤ) ^ 3 - (b : ℤ) ^ 3 }
  have hc4 : E.c₄ = -144 * (a : ℤ) * b := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ : E.Δ = -432 * (c : ℤ) ^ (2 * z) := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hc2z : (c : ℤ) ^ (2 * z) = ((c : ℤ) ^ z) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hc2z]
    linear_combination -432 * ((a : ℤ) ^ 3 + (b : ℤ) ^ 3 + (c : ℤ) ^ z) * heqZ
  have hΔ0 : E.Δ ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero (2 * z) (by positivity))
  refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
  · intro l hl h5 hlΔ hlc4
    have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    rw [hΔ] at hlΔ
    rw [hc4] at hlc4
    have hc2z : (l : ℤ) ∣ (c : ℤ) ^ (2 * z) :=
      int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_432 hl h5) hlΔ
    have hlc : (l : ℤ) ∣ (c : ℤ) := hlZ.dvd_of_dvd_pow hc2z
    have hab_l : (l : ℤ) ∣ (a : ℤ) * b :=
      int_dvd_of_prime_dvd_mul_const (c := -144) hl (by simpa using not_dvd_144 hl h5)
        (by simpa [mul_assoc] using hlc4)
    rcases hlZ.dvd_or_dvd hab_l with hla | hlb
    · exact hlZ.not_isUnit (hac.isCoprime.isUnit_of_dvd' hla hlc)
    · exact hlZ.not_isUnit (hbc.isCoprime.isUnit_of_dvd' hlb hlc)
  · intro l hl h5
    have hnat : E.Δ.natAbs = 432 * c ^ (2 * z) := by
      rw [hΔ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      norm_num
    rw [hnat, Nat.factorization_mul (by norm_num) (pow_ne_zero (2 * z) (by omega)),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (not_dvd_432 hl h5), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right (2 * z) _
