import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R2

/-! Count shifts by charging an odd prime factor of each to the common budget. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R2.H3 := by
  classical
  intro c a S hc primes balance
  let T := S.filter fun p => ¬ (1+p).primeFactors ⊆ {2} ∧ ¬ ∃ q ∈ S, q ∣ 1+p
  change T.card ≤ c
  have pick (p : ℕ) (hp : p ∈ T) :
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1+p := by
    have h := (Finset.mem_filter.mp hp).2.1
    obtain ⟨r, hr, hn⟩ := Finset.not_subset.mp h
    exact ⟨r, Nat.prime_of_mem_primeFactors hr, by simpa using hn,
      Nat.dvd_of_mem_primeFactors hr⟩
  let f (p : ℕ) := if hp : p ∈ T then (pick p hp).choose else 1
  have spec (p : ℕ) (hp : p ∈ T) : (f p).Prime ∧ f p ≠ 2 ∧ f p ∣ 1+p := by
    simpa [f, hp] using (pick p hp).choose_spec
  let D := ∏ p ∈ T, f p
  have hd : D ∣ (2 * (2^a*c)) * ∏ p ∈ S, p :=
    (Finset.prod_dvd_prod_of_dvd f (fun p => 1+p) (fun p hp => (spec p hp).2.2)).trans
      ((Finset.prod_dvd_prod_of_subset T S (fun p => 1+p) (Finset.filter_subset ..)).trans balance)
  have htwo : D.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact ((Nat.coprime_primes (spec p hp).1) Nat.prime_two).mpr (spec p hp).2.1
  have hs : D.Coprime (∏ q ∈ S, q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply ((Nat.coprime_primes (spec p hp).1) (primes q hq)).mpr
    intro he
    exact (Finset.mem_filter.mp hp).2.2 ⟨q, hq, he ▸ (spec p hp).2.2⟩
  rw [show 2 * (2^a*c) = 2^(a+1)*c by rw [pow_succ]; ac_rfl] at hd
  have hdc := (htwo.pow_right (a+1)).dvd_of_dvd_mul_left (hs.dvd_of_dvd_mul_right hd)
  have lower : 2^T.card ≤ D := by
    simpa [D] using (Finset.prod_le_prod' (s := T) (f := fun _ => 2) (g := f)
      fun p hp => (spec p hp).1.two_le)
  exact (Nat.lt_two_pow_self (n := T.card)).le.trans (lower.trans (Nat.le_of_dvd hc hdc))
