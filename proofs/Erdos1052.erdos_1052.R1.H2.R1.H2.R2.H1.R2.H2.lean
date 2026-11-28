import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R2.H2

From `3 ∣ n` and `∀ z ∈ S, 128 ≤ z`, `3 ∉ S` so `n.factorization 3 = 1`, `3 + 1 = 2 ^ 2` puts
`3` in the Mersenne-like simple prime filter, and `(1 + 3 ^ 1).factorization 2 = 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H1R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2.H2 := by
  intro n hn S hS hS128 h3n
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3notS : 3 ∉ S := fun h => by have := hS128 3 h; omega
  have h3pos : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3n
  have h3not2 : ¬ 2 ≤ n.factorization 3 := fun hle =>
    h3notS ((hS 3).mpr ⟨Nat.prime_three, by decide,
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
  have hf3 : n.factorization 3 = 1 := by omega
  have h4fac : (3 + 1 : ℕ).factorization 2 = 2 := by
    have : (3 + 1 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have h3mem : 3 ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩⟩, h3notS⟩, ?_⟩
    rw [h4fac]; norm_num
  have hv3 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [hf3, pow_one, add_comm]
    exact h4fac
  exact ⟨hf3, h3mem, hv3⟩

end ProofR1H2R1H2R2H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2.H2 :=
  ProofR1H2R1H2R2H1R2H2.h2
