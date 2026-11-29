import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1

/-!
For the branch with a = v₂(n) congruent to 5 modulo 6, the quotient (2^a + 1) / 3
is 2 modulo 3. It has a prime factor r congruent to 2 modulo 3. The divisor
balance puts r in n, where the simple-prime residue restriction forces r to
be repeated. Its exponent is even and r is distinct from 5.

This reduces the uniform bound to the cases where 5 is absent, where the
repeated odd primes are exactly 5 and r, and where 5 is repeated alongside
at least two other primes.
-/

-- uses note #293042 for the choice of the two-repeated-prime case.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 5 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    ¬ 5 ∣ n →
    ∀ r ∈ S, r ≠ 5 → r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
      Even (n.factorization r) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 5 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    Even (n.factorization 5) →
    ∀ r : ℕ, S = {5, r} → r ≠ 5 → r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
      Even (n.factorization r) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 5 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    5 ∈ S → Even (n.factorization 5) →
    ∀ r ∈ S, r ≠ 5 → r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
      Even (n.factorization r) → padicValNat 2 n ≤ A

lemma seed_quotient_residue (a : ℕ) (ha : a % 6 = 5) :
    ((2 ^ a + 1) / 3) % 3 = 2 := by
  have hcycle : (2 ^ 6 : ℕ) ≡ 1 [MOD 9] := by decide
  have htail : (2 ^ 5 : ℕ) ≡ 5 [MOD 9] := by decide
  have hpow : (2 ^ a : ℕ) ≡ 5 [MOD 9] := by
    conv_lhs => rw [show a = 6 * (a / 6) + 5 by omega, pow_add, pow_mul]
    simpa using (hcycle.pow (a / 6)).mul htail
  have hrem : (2 ^ a : ℕ) % 9 = 5 := hpow
  omega

lemma prime_factor_of_residue_two (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases hpmod : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p k, hpmod⟩
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hlt : k < p * k := by
      calc
        k = 1 * k := (one_mul k).symm
        _ < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos
    rw [Nat.mul_mod] at hm
    have hp1 : p % 3 = 1 := by
      rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with hp0 | hp1
      · simp [hp0] at hm
      · exact hp1
    rw [hp1, one_mul, Nat.mod_mod] at hm
    obtain ⟨q, hq, hqk, hqmod⟩ := ih k hlt hm
    exact ⟨q, hq, hqk.trans (dvd_mul_left k p), hqmod⟩

lemma even_of_three_not_dvd_succ_pow {q e : ℕ} (hq : q % 3 = 2)
    (he : ¬ 3 ∣ 1 + q ^ e) : Even e := by
  by_contra hn
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
  have hbase : q ≡ 2 [MOD 3] := hq
  have hsq : (q ^ 2 : ℕ) ≡ 1 [MOD 3] := (hbase.pow 2).trans (by decide)
  have hpow : (q ^ (2 * k + 1) : ℕ) ≡ 2 [MOD 3] := by
    rw [pow_add, pow_mul, pow_one]
    simpa using (hsq.pow k).mul hbase
  have hsum : (1 + q ^ (2 * k + 1) : ℕ) ≡ 0 [MOD 3] :=
    ((Nat.ModEq.refl 1).add hpow).trans (by decide)
  exact he (Nat.dvd_iff_mod_eq_zero.mpr hsum)


lemma repeated_seed_prime {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) (hmod : padicValNat 2 n % 6 = 5)
    (hseed3 : 3 ∣ 2 ^ padicValNat 2 n + 1) (hseed5 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1)
    (hno3 : ∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q)
    (hsimple : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) :
    ∃ r ∈ S, r ≠ 5 ∧ r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization r) := by
  obtain ⟨r, hr, hrquot, hrmod⟩ :=
    prime_factor_of_residue_two _ (seed_quotient_residue _ hmod)
  have hrseed : r ∣ 2 ^ padicValNat 2 n + 1 :=
    hrquot.trans ⟨3, (Nat.div_mul_cancel hseed3).symm⟩
  have hr2 : r ≠ 2 := by
    have htwo : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    rintro rfl
    omega
  have hr3 : r ≠ 3 := by omega
  have hr5 : r ≠ 5 := by rintro rfl; exact hseed5 hrseed
  have hrn : r ∣ n := by
    have hd := hrseed.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.seed_dvd_two_mul hn ha)
    exact (hr.dvd_mul.mp hd).resolve_left (fun hd2 => hr2 ((Nat.prime_two.eq_one_or_self_of_dvd r hd2).resolve_left hr.ne_one))
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hrS : r ∈ S := by
    by_contra habs
    have := hsimple r hrmem hr2 hr3 habs
    omega
  exact ⟨r, hrS, hr5, hrmod, hrseed,
    even_of_three_not_dvd_succ_pow hrmod (hno3 r (Finset.mem_erase.mpr ⟨hr2, hrmem⟩))⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn S hS hcard hbad ha hmod hbudget hseed3 h3n hseed5 h3S h3val hno3 hsimple
  obtain ⟨r, hrS, hr5, hrmod, hrseed, hreven⟩ :=
    repeated_seed_prime hn ha hmod hseed3 hseed5 hno3 hsimple
  by_cases h5S : 5 ∈ S
  · have h5mem : 5 ∈ n.primeFactors := by
      obtain ⟨hp, _, hd⟩ := (hS 5).mp h5S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 5 (by decide)).trans hd, hn.2.ne'⟩
    have h5even : Even (n.factorization 5) :=
      even_of_three_not_dvd_succ_pow (by decide : (5 : ℕ) % 3 = 2)
        (hno3 5 (Finset.mem_erase.mpr ⟨by decide, h5mem⟩))
    by_cases hcard2 : S.card = 2
    · have hpair : S = {5, r} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact h5S
          · exact hrS
        · simp [hcard2, hr5.symm]
      exact (h₂ n hn S hS ha hmod hbudget hseed3 h3n hseed5 h3S h3val hno3 hsimple
        h5even r hpair hr5 hrmod hrseed hreven).trans
        ((le_max_left A₂ A₃).trans (le_max_right A₁ _))
    · exact (h₃ n hn S hS (by omega) ha hmod hbudget hseed3 h3n hseed5 h3S h3val hno3 hsimple
        h5S h5even r hrS hr5 hrmod hrseed hreven).trans
        ((le_max_right A₂ A₃).trans (le_max_right A₁ _))
  · have h5n : ¬ 5 ∣ n := by
      intro hd
      have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, hn.2.ne'⟩
      have := hsimple 5 h5mem (by decide) (by decide) h5S
      omega
    exact (h₁ n hn S hS hcard hbad ha hmod hbudget hseed3 h3n hseed5 h3S h3val hno3 hsimple
      h5n r hrS hr5 hrmod hrseed hreven).trans (le_max_left A₁ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R1
