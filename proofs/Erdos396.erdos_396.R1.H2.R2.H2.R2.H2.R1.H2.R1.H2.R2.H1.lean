import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2
-- Credit: @al3j4ndr079
-- H1 := ∀ p v u : ℕ, p.Prime → (p ^ v * u).centralBinom.factorization p = ((Finset.Icc 1 (Nat.log p (2 * u))).filter (fun j => p ^ j ≤ 2 * (u % p ^ j))).card
--
-- Proof: multiplying by p appends a zero base-p digit, which shifts every carry of m + m up by one
-- position (helper mul_p, by a bijection of carry positions); iterate v times, then apply Kummer to u.

namespace Erdos396StepHAux

theorem mul_p (p q : ℕ) (hp : p.Prime) :
    (p * q).centralBinom.factorization p = q.centralBinom.factorization p := by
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

end Erdos396StepHAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro p v u hp
  have hscale : (p ^ v * u).centralBinom.factorization p = u.centralBinom.factorization p := by
    induction v with
    | zero => simp
    | succ v ih => rw [pow_succ', mul_assoc, Erdos396StepHAux.mul_p p _ hp, ih]
  rw [hscale, Nat.centralBinom_eq_two_mul_choose, two_mul u,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (u + u)))]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, by rw [two_mul]; exact h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, by rw [two_mul] at h3; exact h3⟩
