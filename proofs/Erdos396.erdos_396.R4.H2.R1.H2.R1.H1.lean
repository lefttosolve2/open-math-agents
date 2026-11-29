import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R1.H2.R1
-- Credit: @al3j4ndr079
-- H1 := ∀ p q : ℕ, p.Prime →     (p * q).centralBinom.factorization p = q.centralBinom.factorization p
--
-- Proof: by Kummer's theorem (Mathlib's Nat.factorization_choose'), the exponent of p in
-- choose (m + m) m counts the positions i with p ^ i ≤ 2 * (m % p ^ i). Since
-- (p * q) % p ^ (i + 1) = p * (q % p ^ i), position i + 1 qualifies for m = p * q exactly when
-- position i qualifies for m = q, and position 1 never qualifies for p * q. So shifting indices
-- by one is a bijection between the two sets of carry positions.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  intro p q hp
  have hp0 : 0 < p := hp.pos
  have hmm : ∀ i : ℕ, p * q % p ^ (i + 1) = p * (q % p ^ i) := fun i => by
    rw [pow_succ', Nat.mul_mod_mul_left]
  have hlog : Nat.log p (q + q) ≤ Nat.log p (p * q + p * q) :=
    Nat.log_mono_right (by nlinarith)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul,
    Nat.factorization_choose' hp
      (show Nat.log p (p * q + p * q) < Nat.log p (p * q + p * q) + 2 by omega),
    Nat.factorization_choose' hp
      (show Nat.log p (q + q) < Nat.log p (p * q + p * q) + 1 by omega)]
  refine Finset.card_nbij' (fun a => a - 1) (fun a => a + 1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha ⊢
    obtain ⟨⟨ha1, ha2⟩, hle⟩ := ha
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    rw [hmm c, pow_succ', ← mul_add] at hle
    have hle' : p ^ c ≤ q % p ^ c + q % p ^ c := Nat.le_of_mul_le_mul_left hle hp0
    have hc : c ≠ 0 := by
      rintro rfl
      simp only [pow_zero, Nat.mod_one] at hle'
      omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa using hle'
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha ⊢
    obtain ⟨⟨ha1, ha2⟩, hle⟩ := ha
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hmm a, pow_succ', ← mul_add]
    exact Nat.mul_le_mul_left p hle
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha
    show a - 1 + 1 = a
    omega
  · intro a _
    show a + 1 - 1 = a
    omega
