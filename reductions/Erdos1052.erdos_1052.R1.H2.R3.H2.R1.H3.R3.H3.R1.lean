import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3
import Mathlib

/-!
# 3-Divisibility Case Split with Subbarao–Warren 3-adic and Mod-12 Obstructions (`R1`)

Splits `Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3.H3` into the `3 ∣ n` regime (`H1`) and
the `¬ 3 ∣ n` regime (`H2`), discharging in `main` the Subbarao–Warren 3-adic parity
obstructions (`Even (padicValNat 2 n)` and `Even (n.factorization p)` for `p ≡ 2 (mod 3)`)
and deducing via the 2-adic valuation hypothesis that every odd prime `p ∣ n` with
`v₂(1 + p^{v_p(n)}) ≥ 2` satisfies `p ≡ 7 (mod 12)` and `Odd (n.factorization p)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3_H3_R1

open Finset
open scoped BigOperators

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (h : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    exact absurd h hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨x, hx, hfx⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private lemma three_dvd_one_add_pow_of_mod_three_eq_two {p e : ℕ}
    (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hpow : ∀ m : ℕ, p ^ (2 * m + 1) % 3 = 2 := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      have hstep : p ^ (2 * (m + 1) + 1) = p ^ (2 * m + 1) * p * p := by ring
      have h1 : (p ^ (2 * m + 1) * p) % 3 = 1 := by rw [Nat.mul_mod, ih, hp]
      rw [hstep, Nat.mul_mod, h1, hp]
  have hmod : (1 + p ^ (2 * k + 1)) % 3 = 0 := by
    rw [Nat.add_mod, hpow k]
  exact Nat.dvd_of_mod_eq_zero hmod

/-- Bound on odd prime factors in the `3 ∣ n` regime (`H1`). -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ∣ n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    (n.primeFactors.erase 2).card ≤ K

/-- Bound on odd prime factors in the `¬ 3 ∣ n` regime, equipped with derived 3-adic and
mod-12 parity obstructions (`H2`). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n →
    Even (padicValNat 2 n) →
    (∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 → Even (n.factorization p)) →
    (∀ p ∈ n.primeFactors.erase 2, 2 ≤ (1 + p ^ n.factorization p).factorization 2 →
      p % 12 = 7 ∧ Odd (n.factorization p)) →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    (n.primeFactors.erase 2).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H3 := by
  intro hH1 hH2 _ _ hv2
  obtain ⟨K1, hK1⟩ := hH1
  obtain ⟨K2, hK2⟩ := hH2
  refine ⟨max K1 K2, fun n hup hv2_pos hrep heq hsum => ?_⟩
  by_cases h3 : 3 ∣ n
  · exact le_trans (hK1 n hup h3 hv2_pos hrep heq hsum) (le_max_left K1 K2)
  · have h3_prime : Nat.Prime 3 := by decide
    have h3_not_dvd_rhs :
        ¬ 3 ∣ 2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
      intro hdvd
      rcases h3_prime.dvd_mul.mp hdvd with h2pow | hprod
      · have h32 : 3 ∣ 2 := h3_prime.dvd_of_dvd_pow h2pow
        omega
      · rcases prime_dvd_finset_prod h3_prime hprod with ⟨p, hp, hdp⟩
        have h3p : 3 ∣ p := h3_prime.dvd_of_dvd_pow hdp
        have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_eq : p = 3 := ((Nat.prime_dvd_prime_iff_eq h3_prime hp_prime).mp h3p).symm
        subst hp_eq
        exact h3 (Nat.dvd_of_mem_primeFactors hp_mem)
    have h_even_a : Even (padicValNat 2 n) := by
      rcases Nat.even_or_odd (padicValNat 2 n) with heven | hodd
      · exact heven
      · exfalso
        have h3_dvd_2a : 3 ∣ 1 + 2 ^ padicValNat 2 n :=
          three_dvd_one_add_pow_of_mod_three_eq_two (by decide) hodd
        have h3_dvd_lhs :
            3 ∣ (1 + 2 ^ padicValNat 2 n) *
              ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
          dvd_mul_of_dvd_left h3_dvd_2a _
        rw [heq] at h3_dvd_lhs
        exact h3_not_dvd_rhs h3_dvd_lhs
    have h_even_mod3 : ∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 → Even (n.factorization p) := by
      intro p hp hpmod
      rcases Nat.even_or_odd (n.factorization p) with heven | hodd
      · exact heven
      · exfalso
        have h3_dvd_pe : 3 ∣ 1 + p ^ n.factorization p :=
          three_dvd_one_add_pow_of_mod_three_eq_two hpmod hodd
        have hpe_dvd_prod :
            1 + p ^ n.factorization p ∣
              ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) :=
          Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
        have h3_dvd_lhs :
            3 ∣ (1 + 2 ^ padicValNat 2 n) *
              ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) :=
          dvd_mul_of_dvd_right (dvd_trans h3_dvd_pe hpe_dvd_prod) _
        rw [heq] at h3_dvd_lhs
        exact h3_not_dvd_rhs h3_dvd_lhs
    have h_mod12 :
        ∀ p ∈ n.primeFactors.erase 2, 2 ≤ (1 + p ^ n.factorization p).factorization 2 →
          p % 12 = 7 ∧ Odd (n.factorization p) := by
      intro p hp hv2ge
      have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have h_not_even : ¬ Even (n.factorization p) := by
        intro heven
        have h1 := hv2 p (n.factorization p) hp_prime hp_ne2 (Or.inl heven)
        omega
      have h_odd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp h_not_even
      have h_mod4_ne1 : p % 4 ≠ 1 := by
        intro h1mod4
        have h1 := hv2 p (n.factorization p) hp_prime hp_ne2 (Or.inr h1mod4)
        omega
      have hp_odd : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp_ne2
        · exact hodd
      have h_mod4 : p % 4 = 3 := by omega
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        exact h3 (Nat.dvd_of_mem_primeFactors hp_mem)
      have h_mod3_ne0 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have : 3 = p := (Nat.prime_dvd_prime_iff_eq h3_prime hp_prime).mp h3p
        exact hp_ne3 this.symm
      have h_mod3_ne2 : p % 3 ≠ 2 := by
        intro h2mod3
        exact h_not_even (h_even_mod3 p hp h2mod3)
      have h_mod3 : p % 3 = 1 := by omega
      refine ⟨by omega, h_odd⟩
    exact le_trans
      (hK2 n hup h3 h_even_a h_even_mod3 h_mod12 hv2_pos hrep heq hsum)
      (le_max_right K1 K2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3_H3_R1
