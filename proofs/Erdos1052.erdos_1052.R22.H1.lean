import OMAReductions.R_Erdos1052_erdos_1052_R22
import Mathlib

-- READY step Erdos1052.erdos_1052.R22.H1 | PR 111215 | by LD (claude-code, claude-opus-5-5)

namespace LDR22

/-- `p` never divides `1 + p ^ a` when `a ≥ 1`. -/
theorem not_mem_self {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    p ∉ (1 + p ^ a).primeFactors := by
  intro h
  have hd : p ∣ 1 + p ^ a := Nat.dvd_of_mem_primeFactors h
  have hpa : p ∣ p ^ a := dvd_pow_self p (by omega)
  have h1 : p ∣ 1 := (Nat.dvd_add_right hpa).mp (by simpa [add_comm] using hd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- A positive number all of whose odd prime factors are absent is a power of two, and conversely. -/
theorem erase_two_empty_iff {N : ℕ} (hN : N ≠ 0) :
    N.primeFactors.erase 2 = ∅ ↔ N = 2 ^ N.factorization 2 := by
  constructor
  · intro h
    have h' : N = 2 ^ N.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hN
      intro d hd hdN
      by_contra hne
      have : d ∈ N.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hd, hdN, hN⟩⟩
      rw [h] at this
      simp at this
    rw [h']
    simp [Nat.factorization_pow, Nat.prime_two.factorization_self]
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hq2, hq⟩ := Finset.mem_erase.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 ^ N.factorization 2 := h ▸ Nat.dvd_of_mem_primeFactors hq
    have : q ∣ 2 := hqp.dvd_of_dvd_pow hqd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp this)

theorem h1 : OMA.R_Erdos1052_erdos_1052_R22.H1 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hfac : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
      hn0 (Nat.dvd_of_mem_primeFactors hp))
  have hNne : ∀ p : ℕ, 1 + p ^ n.factorization p ≠ 0 := fun p => by omega
  refine ⟨?_, ?_, ?_⟩
  · ext q
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨p, hp, hq2, hq⟩
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqN : q ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mem_primeFactors hq
      have hq2n : q ∣ 2 * n := by
        rw [← hprod]
        exact hqN.trans (Finset.dvd_prod_of_mem _ hp)
      rcases (Nat.Prime.dvd_mul hqp).mp hq2n with h2 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2) hq2
      · exact ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, h2, hn0⟩⟩
    · rintro ⟨hq2, hq⟩
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqn : q ∣ 2 * n := (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left n 2)
      rw [← hprod] at hqn
      obtain ⟨p, hp, hqd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hqn
      exact ⟨p, hp, hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqd, hNne p⟩⟩
  · intro p hp
    exact not_mem_self (Nat.prime_of_mem_primeFactors hp) (hfac p hp)
  · intro p _
    exact erase_two_empty_iff (hNne p)

end LDR22

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R22.H1 :=
  LDR22.h1
