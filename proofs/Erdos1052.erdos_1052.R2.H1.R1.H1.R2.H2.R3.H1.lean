import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

private lemma coprime_gcd_mul {a b Q : ℕ} (h : Nat.Coprime a b) :
    Nat.gcd (a * b) Q = Nat.gcd a Q * Nat.gcd b Q := by
  apply Nat.dvd_antisymm
  · obtain ⟨x, y, hx, hy, hxy⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.gcd_dvd_left (a * b) Q)
    have hdQ : x * y ∣ Q := hxy ▸ Nat.gcd_dvd_right (a * b) Q
    rw [hxy]
    exact Nat.mul_dvd_mul (Nat.dvd_gcd hx ((dvd_mul_right x y).trans hdQ))
      (Nat.dvd_gcd hy ((dvd_mul_left y x).trans hdQ))
  · have hcop : Nat.Coprime (Nat.gcd a Q) (Nat.gcd b Q) :=
      (h.coprime_dvd_left (Nat.gcd_dvd_left a Q)).coprime_dvd_right (Nat.gcd_dvd_left b Q)
    exact hcop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd ((Nat.gcd_dvd_left a Q).trans (dvd_mul_right a b)) (Nat.gcd_dvd_right a Q))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left b Q).trans (dvd_mul_left b a)) (Nat.gcd_dvd_right b Q))

private lemma gcd_prod_of_pairwise_coprime {S : Finset ℕ} (f : ℕ → ℕ) (Q : ℕ)
    (hcop : Set.Pairwise (S : Set ℕ) fun a b => Nat.Coprime (f a) (f b)) :
    Nat.gcd (∏ p ∈ S, f p) Q = ∏ p ∈ S, Nat.gcd (f p) Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ p ∈ s, f p) :=
      Nat.coprime_prod_right_iff.mpr fun b hb =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    rw [coprime_gcd_mul hcop_a, ih (hcop.mono (by simp [Finset.subset_insert]))]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro n Q
  refine gcd_prod_of_pairwise_coprime (fun p => p ^ n.factorization p) Q ?_
  intro p hp q hq hpq
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
