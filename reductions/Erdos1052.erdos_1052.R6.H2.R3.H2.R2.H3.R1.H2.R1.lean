import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H3.R1.H2
-- Credit: @TheBarLab

/-!
# Catalan Prime `r ≥ 5` Dividing `2^a + 1` and Mod-9 `3 ∣ a` Split (`R6.H2.R3.H2.R2.H3.R1.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1.H2` (odd `a = v₂(n) ≥ 7`, `2 ≤ v₃(n)`,
`5 ≤ ω(n)`, `3 ∣ 1 + 2^a`, `(2^a + 1) ∣ n / 2^a`, exact 2-adic and 3-adic conservation) by proving
unconditionally:

1. **Mod-9 divisibility law (`nine_dvd_one_add_two_pow_iff`)**: For every odd `a`, `9 ∣ 1 + 2 ^ a`
   if and only if `3 ∣ a`.
2. **Forced odd `3`-supplier when `¬ 3 ∣ a`**: When `Odd a`, `¬ 3 ∣ a`, and `2 ≤ n.factorization 3`,
   we have `(1 + 2 ^ a).factorization 3 = 1`, so exact 3-adic conservation forces an odd prime
   `q ∈ (n.primeFactors.erase 2).erase 3` with `q % 3 = 2`, `Odd (n.factorization q)`, and
   `3 ∣ 1 + q ^ n.factorization q`.
3. **Catalan prime supplier (`H1`)**: Every `a ≥ 4` admits a prime `r ≥ 5` with `r ∣ 2 ^ a + 1`,
   forcing `r ∈ (n.primeFactors.erase 2).erase 3` with `r ∣ 2 ^ a + 1` in both `¬ 3 ∣ a` (`H2`)
   and `3 ∣ a` (`H3`, where `9 ≤ a` and `9 ∣ 2 ^ a + 1`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1_H2_R1

open scoped BigOperators
open Finset

/-- Catalan/Mihăilescu `(2, 3)` prime supplier: for every `a ≥ 4`, `2 ^ a + 1` has a prime divisor
`r > 3`. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2 ^ a + 1

/-- Odd-`v₂` non-multiple-of-3 branch (`7 ≤ a` odd, `¬ 3 ∣ a`, `v₃(1 + 2^a) = 1`, forced Catalan
prime `r ≥ 5` dividing `2^a + 1` AND forced odd `3`-supplier `q ≡ 2 (mod 3)`). -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    2 ≤ n.factorization 3 → 5 ≤ n.primeFactors.card → 7 ≤ a → Odd a → ¬ 3 ∣ a →
    (2 ^ a + 1) ∣ n / 2 ^ a →
    (∃ r ∈ (n.primeFactors.erase 2).erase 3, 5 ≤ r ∧ r ∣ 2 ^ a + 1) →
    (∃ q ∈ (n.primeFactors.erase 2).erase 3,
      q % 3 = 2 ∧ Odd (n.factorization q) ∧ 3 ∣ 1 + q ^ n.factorization q) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = a + 1 →
    (∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 →
    a ≤ A₁

/-- Odd-`v₂` multiple-of-3 branch (`9 ≤ a` odd, `3 ∣ a`, `9 ∣ 2 ^ a + 1`, forced Catalan prime
`r ≥ 5` dividing `2 ^ a + 1`). -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    2 ≤ n.factorization 3 → 5 ≤ n.primeFactors.card → 9 ≤ a → Odd a → 3 ∣ a →
    9 ∣ 2 ^ a + 1 → (2 ^ a + 1) ∣ n / 2 ^ a →
    (∃ r ∈ (n.primeFactors.erase 2).erase 3, 5 ≤ r ∧ r ∣ 2 ^ a + 1) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = a + 1 →
    (∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 →
    a ≤ A₂

lemma two_pow_six_mul_mod_nine (m : ℕ) : 2 ^ (6 * m) % 9 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 ^ (6 * (m + 1)) = 2 ^ (6 * m) * 2 ^ 6 := by ring
    rw [h1, Nat.mul_mod, ih]
    norm_num

lemma two_pow_mod_nine_of_mod_six {a r : ℕ} (hr : a % 6 = r) :
    2 ^ a % 9 = 2 ^ r % 9 := by
  have hdiv : a = 6 * (a / 6) + r := by omega
  rw [hdiv, pow_add, Nat.mul_mod, two_pow_six_mul_mod_nine, one_mul, Nat.mod_mod]

lemma nine_dvd_of_odd_and_three_dvd {a : ℕ} (hodd : Odd a) (h3 : 3 ∣ a) : 9 ∣ 2 ^ a + 1 := by
  have hmod : a % 6 = 3 := by obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := h3; omega
  have h := two_pow_mod_nine_of_mod_six hmod
  omega

lemma not_nine_dvd_of_odd_and_not_three_dvd {a : ℕ} (hodd : Odd a) (h3 : ¬ 3 ∣ a) :
    ¬ 9 ∣ 1 + 2 ^ a := by
  have hmod : a % 6 = 1 ∨ a % 6 = 5 := by obtain ⟨k, hk⟩ := hodd; omega
  rcases hmod with h1 | h5
  · have h := two_pow_mod_nine_of_mod_six h1; omega
  · have h := two_pow_mod_nine_of_mod_six h5; omega

lemma pow_mod_three_eq_one_of_mod_one {p k : ℕ} (hp : p % 3 = 1) : p ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]

lemma pow_mod_three_of_mod_two_even {p k : ℕ} (hp : p % 3 = 2) (hk : Even k) : p ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  rw [← two_mul, pow_mul]
  exact pow_mod_three_eq_one_of_mod_one hsq

lemma mod_three_two_and_odd_of_three_dvd_one_add_pow {q e : ℕ}
    (hq : q.Prime) (hq3 : q ≠ 3) (hd : 3 ∣ 1 + q ^ e) :
    q % 3 = 2 ∧ Odd e := by
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have hnd : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h).symm
    omega
  rcases hqmod with h1 | h2
  · have := pow_mod_three_eq_one_of_mod_one (k := e) h1; omega
  · refine ⟨h2, ?_⟩
    rcases Nat.even_or_odd e with hev | hodd
    · have := pow_mod_three_of_mod_two_even h2 hev; omega
    · exact hodd

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1.H2 := by
  rintro hcat ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, fun n hn hv3 hω ha7 hodd h3dvd h2a hbal2 hbal3 => ?_⟩
  set a := padicValNat 2 n
  have hn_pos : 0 < n := hn.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨r, hrp, hr3, hrdvd⟩ := hcat a (by omega)
  have hr5 : 5 ≤ r := by
    have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
    omega
  have hrdvd_n : r ∣ n := hrdvd.trans (h2a.trans (Nat.div_dvd_of_dvd (pow_padicValNat_dvd)))
  have hrmem : r ∈ (n.primeFactors.erase 2).erase 3 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨hrp, hrdvd_n, hn_ne⟩⟩⟩
  have hex_r : ∃ r ∈ (n.primeFactors.erase 2).erase 3, 5 ≤ r ∧ r ∣ 2 ^ a + 1 :=
    ⟨r, hrmem, hr5, hrdvd⟩
  by_cases h3a : 3 ∣ a
  · have ha9 : 9 ≤ a := by obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := h3a; omega
    have h9dvd : 9 ∣ 2 ^ a + 1 := nine_dvd_of_odd_and_three_dvd hodd h3a
    exact (hA₂ n hn hv3 hω ha9 hodd h3a h9dvd h2a hex_r hbal2 hbal3).trans (le_max_right _ _)
  · have hnot9 : ¬ 9 ∣ 1 + 2 ^ a := not_nine_dvd_of_odd_and_not_three_dvd hodd h3a
    have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    have h2term_le : (1 + 2 ^ n.factorization 2).factorization 3 ≤ 1 := by
      rw [hfac2]
      by_contra hge2
      have h2le : 2 ≤ (1 + 2 ^ a).factorization 3 := by omega
      have hpow_dvd : 3 ^ 2 ∣ 1 + 2 ^ a :=
        (Nat.pow_dvd_pow 3 h2le).trans (Nat.ordProj_dvd (1 + 2 ^ a) 3)
      exact hnot9 hpow_dvd
    have hsum_er_pos : 0 < ∑ p ∈ (n.primeFactors.erase 3).erase 2,
        (1 + p ^ n.factorization p).factorization 3 := by
      by_cases h2mem : 2 ∈ n.primeFactors.erase 3
      · have hsum := Finset.add_sum_erase (n.primeFactors.erase 3)
          (fun p => (1 + p ^ n.factorization p).factorization 3) h2mem
        omega
      · rw [Finset.erase_eq_of_notMem h2mem, hbal3]
        omega
    obtain ⟨q, hqmem, hqpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_er_pos.ne'
    have hq3 : q ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hqmem)).1
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hqmem).1
    have hqpf : q ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqmem)
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqdvd : 3 ∣ 1 + q ^ n.factorization q := Nat.dvd_of_factorization_pos hqpos
    obtain ⟨hmod, hoddq⟩ := mod_three_two_and_odd_of_three_dvd_one_add_pow hqprime hq3 hqdvd
    have hex_q : ∃ q ∈ (n.primeFactors.erase 2).erase 3,
        q % 3 = 2 ∧ Odd (n.factorization q) ∧ 3 ∣ 1 + q ^ n.factorization q :=
      ⟨q, Finset.mem_erase.mpr ⟨hq3, Finset.mem_erase.mpr ⟨hq2, hqpf⟩⟩, hmod, hoddq, hqdvd⟩
    exact (hA₁ n hn hv3 hω ha7 hodd h3a h2a hex_r hex_q hbal2 hbal3).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1_H2_R1
