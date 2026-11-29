import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R2
-- Credit: @huddster2000
-- H2 := ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,     let b := 2 ^ a * c     let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)     5 ≤ a → S ⊆ Finset.Icc 3 u →     (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →     u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →     (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ c * ∏ s ∈ S, s ∧     ∀ t ∈ S, 2 * ordCompl[2] (1 + t) ≤ 1 + t ∧ ordCompl[2] (1 + t) < t

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R2.H2 := by
  intro c hc a S b u ha hSu hSp heq
  have hb : b = 2 ^ a * c := rfl
  have hne : ∀ t ∈ S, 1 + t ≠ 0 := fun t _ => by omega
  refine ⟨?_, ?_⟩
  · have h1 : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ ∏ t ∈ S, (1 + t) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun t _ => Nat.ordCompl_dvd _ _)
    have h2 : (∏ t ∈ S, (1 + t)) ∣ (c * ∏ s ∈ S, s) * 2 ^ (a + 1) := by
      refine Dvd.intro_left u ?_
      rw [heq, hb]
      ring
    have hcop : Nat.Coprime (∏ t ∈ S, ordCompl[2] (1 + t)) (2 ^ (a + 1)) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.prod_left
      intro t ht
      exact (Nat.coprime_ordCompl Nat.prime_two (hne t ht)).symm
    exact hcop.dvd_of_dvd_mul_right (h1.trans h2)
  · intro t ht
    have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hSu ht)).1
    have htp : t.Prime := (hSp t ht).1
    have hodd : Odd t := htp.odd_of_ne_two (by omega)
    have h2 : 2 ∣ 1 + t := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    have hv : 1 ≤ (1 + t).factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two (hne t ht) h2
    have hpow : 2 ≤ 2 ^ (1 + t).factorization 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (1 + t).factorization 2 := Nat.pow_le_pow_right (by norm_num) hv
    have hid := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    have hle : 2 * ordCompl[2] (1 + t) ≤ 1 + t := by
      calc 2 * ordCompl[2] (1 + t) ≤ 2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) :=
            Nat.mul_le_mul_right _ hpow
        _ = 1 + t := hid
    exact ⟨hle, by omega⟩
