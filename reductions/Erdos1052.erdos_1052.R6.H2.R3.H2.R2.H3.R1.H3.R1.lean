import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H3.R1.H3
-- Credit: @TheBarLab

/-!
# Mod-4 Parity Split (`5 ∣ n` vs `4 ∣ a` with Catalan Prime `r ≥ 7`) (`R6.H2.R3.H2.R2.H3.R1.H3.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1.H3` (even `a = v₂(n) ≥ 6`, `2 ≤ v₃(n)`,
`5 ≤ ω(n)`, `¬ 3 ∣ 1 + 2^a`, forced odd `q ≡ 2 (mod 3)`, `(2^a + 1) ∣ n / 2^a`, exact 2-adic and
3-adic conservation) by proving unconditionally:

1. **Mod-5 divisibility law for even `a` (`five_dvd_of_mod_four_two`, `not_five_dvd_of_four_dvd`)**:
   `a % 4 = 2 → 5 ∣ 2 ^ a + 1` (forcing `5 ∈ (n.primeFactors.erase 2).erase 3`), whereas
   `4 ∣ a → ¬ 5 ∣ 2 ^ a + 1` (forcing `8 ≤ a` and upgrading any Catalan prime `r > 3` dividing
   `2 ^ a + 1` from `H1` to `7 ≤ r` in `(n.primeFactors.erase 2).erase 3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1_H3_R1

open scoped BigOperators
open Finset

/-- Catalan/Mihăilescu `(2, 3)` prime supplier: for every `a ≥ 4`, `2 ^ a + 1` has a prime divisor
`r > 3`. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2 ^ a + 1

/-- Even-`v₂` `a ≡ 2 (mod 4)` branch (`6 ≤ a`, `a % 4 = 2`, forced `5 ∈ (n.primeFactors.erase 2).erase 3`,
`5 ∣ 2 ^ a + 1`, forced odd `q ≡ 2 (mod 3)`). -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    2 ≤ n.factorization 3 → 5 ≤ n.primeFactors.card → 6 ≤ a → a % 4 = 2 →
    5 ∈ (n.primeFactors.erase 2).erase 3 → 5 ∣ 2 ^ a + 1 → (2 ^ a + 1) ∣ n / 2 ^ a →
    (∃ q ∈ (n.primeFactors.erase 2).erase 3,
      q % 3 = 2 ∧ Odd (n.factorization q) ∧ 3 ∣ 1 + q ^ n.factorization q) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = a + 1 →
    (∑ p ∈ (n.primeFactors.erase 3).erase 2, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 →
    a ≤ A₁

/-- Even-`v₂` `4 ∣ a` branch (`8 ≤ a`, `4 ∣ a`, `¬ 5 ∣ 2 ^ a + 1`, forced Catalan prime
`r ∈ (n.primeFactors.erase 2).erase 3` with `7 ≤ r` and `r ∣ 2 ^ a + 1`, forced odd `q ≡ 2 (mod 3)`). -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    2 ≤ n.factorization 3 → 5 ≤ n.primeFactors.card → 8 ≤ a → 4 ∣ a →
    ¬ 5 ∣ 2 ^ a + 1 → (2 ^ a + 1) ∣ n / 2 ^ a →
    (∃ r ∈ (n.primeFactors.erase 2).erase 3, 7 ≤ r ∧ r ∣ 2 ^ a + 1) →
    (∃ q ∈ (n.primeFactors.erase 2).erase 3,
      q % 3 = 2 ∧ Odd (n.factorization q) ∧ 3 ∣ 1 + q ^ n.factorization q) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = a + 1 →
    (∑ p ∈ (n.primeFactors.erase 3).erase 2, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 →
    a ≤ A₂

lemma two_pow_four_mul_mod_five (m : ℕ) : 2 ^ (4 * m) % 5 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 := by ring
    rw [h1, Nat.mul_mod, ih]

lemma five_dvd_of_mod_four_two {a : ℕ} (hmod : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hdiv : a = 4 * (a / 4) + 2 := by omega
  have h : 2 ^ a % 5 = 4 := by
    rw [hdiv, pow_add, Nat.mul_mod, two_pow_four_mul_mod_five]
    norm_num
  omega

lemma not_five_dvd_of_four_dvd {a : ℕ} (h4 : 4 ∣ a) : ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := h4
  have h := two_pow_four_mul_mod_five m
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1.H3 := by
  rintro hcat ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, fun n hn hv3 hω ha6 hev hnd3 h2a hex_q hbal2 hbal3 => ?_⟩
  set a := padicValNat 2 n
  have hn_ne : n ≠ 0 := hn.2.ne'
  have hmod : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, hm⟩ := hev; omega
  rcases hmod with h0 | h2
  · have h4a : 4 ∣ a := Nat.dvd_of_mod_eq_zero h0
    have ha8 : 8 ≤ a := by omega
    have hnot5 : ¬ 5 ∣ 2 ^ a + 1 := not_five_dvd_of_four_dvd h4a
    obtain ⟨r, hrp, hr3, hrdvd⟩ := hcat a (by omega)
    have hr7 : 7 ≤ r := by
      have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
      have hne5 : r ≠ 5 := fun h => by subst h; exact hnot5 hrdvd
      have hne6 : r ≠ 6 := fun h => by subst h; exact absurd hrp (by decide)
      omega
    have hrdvd_n : r ∣ n := hrdvd.trans (h2a.trans (Nat.div_dvd_of_dvd (pow_padicValNat_dvd)))
    have hrmem : r ∈ (n.primeFactors.erase 2).erase 3 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
        Nat.mem_primeFactors.mpr ⟨hrp, hrdvd_n, hn_ne⟩⟩⟩
    exact (hA₂ n hn hv3 hω ha8 h4a hnot5 h2a ⟨r, hrmem, hr7, hrdvd⟩ hex_q hbal2 hbal3).trans
      (le_max_right _ _)
  · have h5dvd : 5 ∣ 2 ^ a + 1 := five_dvd_of_mod_four_two h2
    have h5dvd_n : 5 ∣ n := h5dvd.trans (h2a.trans (Nat.div_dvd_of_dvd (pow_padicValNat_dvd)))
    have h5mem : 5 ∈ (n.primeFactors.erase 2).erase 3 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Nat.mem_primeFactors.mpr ⟨by decide, h5dvd_n, hn_ne⟩⟩⟩
    exact (hA₁ n hn hv3 hω ha6 h2 h5mem h5dvd h2a hex_q hbal2 hbal3).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1_H3_R1
