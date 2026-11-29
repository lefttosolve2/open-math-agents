import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2

/-! A nonlinear collision supplies three distinct prime squares dividing the number. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2_H3_R1

/-- Two distinct components contributing the same odd prime supply its square. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, r ≠ s →
    ∀ d f k l : ℕ, n.factorization r = d * (2*k+1) → n.factorization s = f * (2*l+1) →
    q ∣ 1 + r^d → q ∣ 1 + s^f → q^2 ∣ n

/-- Uniform bound when three distinct primes occur with multiplicity at least two. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q r s : ℕ, q.Prime → r.Prime → s.Prime → q ≠ r → q ≠ s → r ≠ s →
    q^2 ∣ n → r^2 ∣ n → s^2 ∣ n → padicValNat 2 n ≤ A

lemma source {n q r d k : ℕ} (hn : n ≠ 0) (hr : r ∈ n.primeFactors)
    (hq : q.Prime) (hodd : q ≠ 2) (hd : d ≠ 1) (h : q ∣ 1 + r^d)
    (he : n.factorization r = d * (2*k+1)) : q ≠ r ∧ r^2 ∣ n := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  constructor
  · rintro rfl
    have hh := (Nat.dvd_add_left (dvd_pow_self q hd0)).mp h
    exact hq.not_dvd_one hh
  · apply ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hn).mpr
    rw [he]
    exact (show 2 ≤ d by omega).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2.H3 := by
  rintro collision ⟨A, bound⟩
  refine ⟨A, ?_⟩
  rintro n hn hc q hq hodd r hr s hs hrs d f _ _ h h' _ _ ⟨k, he⟩ ⟨l, he'⟩ hd hf
  obtain ⟨hqr, hrr⟩ := source hn.2.ne' hr hq hodd hd h he
  obtain ⟨hqs, hss⟩ := source hn.2.ne' hs hq hodd hf h' he'
  exact bound n hn hc q r s hq (Nat.prime_of_mem_primeFactors hr)
    (Nat.prime_of_mem_primeFactors hs) hqr hqs hrs
    (collision n hn q hq hodd r hr s hs hrs d f k l he he' h h') hrr hss

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2_H3_R1
