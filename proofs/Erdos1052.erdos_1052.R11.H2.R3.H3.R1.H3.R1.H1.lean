import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R1

-- Step Erdos1052.erdos_1052.R11.H2.R3.H3.R1.H3.R1.H1
-- Credit: @abulafia123

namespace BoundedPrimeFactors

-- For even F, the number 2^a + 1 divides (2^F)^a - 1.
private lemma dvd_even_power (a k : ℕ) :
    2 ^ a + 1 ∣ (2 ^ (2 * k)) ^ a - 1 := by
  have hs : 2 ^ a + 1 ∣ (2 ^ a) ^ 2 - 1 := by
    have h := dvd_mul_right (2 ^ a + 1) (2 ^ a - 1)
    rw [← Nat.pow_two_sub_pow_two, one_pow] at h
    exact h
  have hm := (Nat.modEq_iff_dvd' (show 1 ≤ (2 ^ a) ^ 2 from Nat.succ_le_of_lt (by positivity))).mpr hs
  rw [← pow_mul, Nat.mul_comm (2 * k), pow_mul, pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ _ from Nat.succ_le_of_lt (by positivity))).mp
  simpa only [one_pow] using hm.pow k

-- Fermat supplies one common exponent for every odd prime up to P.
private lemma fermat {P q : ℕ} (hq : q.Prime) (hqP : q ≤ P) (h2 : ¬ q ∣ 2) :
    q ∣ 2 ^ (2 * P.factorial) - 1 := by
  have hq1 := hq.one_lt
  have hd : q - 1 ∣ 2 * P.factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) 2
  obtain ⟨k, hk⟩ := hd
  have hm := Nat.ModEq.pow_card_sub_one_eq_one hq (hq.coprime_iff_not_dvd.mpr h2).symm
  rw [hk, pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ _ from Nat.succ_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (hm.pow k).symm

-- Lifting the exponent bounds every prime multiplicity by that in a linear function of a.
private lemma dvd_linear {P a : ℕ} (ha : a ≠ 0)
    (hs : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q ≤ P) :
    2 ^ a + 1 ∣ (2 ^ (2 * P.factorial) - 1) * a := by
  let x := 2 ^ (2 * P.factorial)
  have hx : 1 < x := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by positivity)
  have hx1 : x - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hx
  have hxa : x ^ a - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx ha)
  have hn : 2 ^ a + 1 ≠ 0 := by positivity
  have hle := (Nat.factorization_le_iff_dvd hn hxa).mpr (dvd_even_power a P.factorial)
  apply (Nat.factorization_le_iff_dvd hn (mul_ne_zero hx1 ha)).mp
  intro q
  by_cases hq : q.Prime
  · by_cases hd : q ∣ 2 ^ a + 1
    · have h2 : ¬ q ∣ 2 := fun h =>
        hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow h ha)).mp hd)
      have hodd := hq.odd_of_ne_two (fun he => h2 (he ▸ dvd_refl q))
      have hdiv : q ∣ x - 1 := fermat hq (hs q hq hd) h2
      have hqx : ¬ q ∣ x := fun h => h2 (hq.dvd_of_dvd_pow h)
      have : Fact q.Prime := ⟨hq⟩
      refine (hle q).trans ?_
      rw [Nat.factorization_mul hx1 ha, Finsupp.add_apply, Nat.factorization_def _ hq,
        Nat.factorization_def _ hq, Nat.factorization_def _ hq]
      exact le_of_eq (by simpa only [one_pow] using padicValNat.pow_sub_pow hodd hx hdiv hqx ha)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

private lemma square_le_pow {a : ℕ} (ha : 4 ≤ a) : a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

end BoundedPrimeFactors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R1.H1 := by
  intro P
  refine ⟨max 4 (2 ^ (2 * P.factorial) - 1), ?_⟩
  intro a hs
  by_contra! h
  obtain ⟨ha, hm⟩ := max_lt_iff.mp h
  have hpos : 1 < (2 : ℕ) ^ (2 * P.factorial) := one_lt_pow₀ (by decide) (by positivity)
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hpos) (show 0 < a by omega))
    (BoundedPrimeFactors.dvd_linear (by omega) hs)
  have hsq := BoundedPrimeFactors.square_le_pow ha.le
  nlinarith
