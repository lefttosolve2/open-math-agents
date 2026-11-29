import OMAStatements.S_arxiv_1812_06566
import Mathlib

/-!
Proof. Multiplying the defining equation by K gives K = 1 + ∑_{p ∣ K} K/p in ℕ. When 6 ∣ K,
write K = 6m. The primes 2 and 3 contribute 3m + 2m, and every other prime factor p is
coprime to 6, so 6 ∣ K/p. Hence 6m = 1 + 5m + 6T, so m = 1 + 6T and K = 6 + 36T.
-/

namespace OMA.Proof_arxiv_1812_06566

open OMA.S_arxiv_1812_06566

theorem sum_eq (K : ℕ) (hK : 0 < K)
    (h : (1 : ℚ) / K + ∑ p ∈ K.primeFactors, (1 : ℚ) / p = 1) :
    K = 1 + ∑ p ∈ K.primeFactors, K / p := by
  have hKq : (K : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hterm : ∀ p ∈ K.primeFactors, ((K / p : ℕ) : ℚ) = (K : ℚ) * ((1 : ℚ) / p) := by
    intro p hp
    have hpd : p ∣ K := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_div hpd hp0]
    field_simp
  have : (K : ℚ) = 1 + ∑ p ∈ K.primeFactors, ((K / p : ℕ) : ℚ) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h2 : ∑ p ∈ K.primeFactors, (1 : ℚ) / p = 1 - 1 / K := by linarith
    rw [h2]
    field_simp
    ring
  exact_mod_cast this

theorem main_proof : ∀ K : ℕ, IsPrimaryPseudoperfect K → 6 ∣ K → K ≡ 6 [MOD 36] := by
  intro K ⟨hK1, h⟩ h6
  have hK : 0 < K := by omega
  have hs := sum_eq K hK h
  have h2 : 2 ∈ K.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, (by omega : (2 : ℕ) ∣ 6).trans h6, hK.ne'⟩
  have h3 : 3 ∈ K.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_three, (by omega : (3 : ℕ) ∣ 6).trans h6, hK.ne'⟩
  have h3' : 3 ∈ K.primeFactors.erase 2 := Finset.mem_erase.2 ⟨by omega, h3⟩
  rw [← Finset.add_sum_erase _ _ h2, ← Finset.add_sum_erase _ _ h3'] at hs
  have hT : 6 ∣ ∑ p ∈ (K.primeFactors.erase 2).erase 3, K / p := by
    apply Finset.dvd_sum
    intro p hp
    simp only [Finset.mem_erase] at hp
    obtain ⟨hp3, hp2, hpK⟩ := hp
    have hpp := Nat.prime_of_mem_primeFactors hpK
    have hpd := Nat.dvd_of_mem_primeFactors hpK
    have hcop : Nat.Coprime 6 p := by
      have c2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).2 (Ne.symm hp2)
      have c3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hpp).2 (Ne.symm hp3)
      exact Nat.Coprime.mul_left c2 c3
    have : 6 ∣ K / p * p := by rw [Nat.div_mul_cancel hpd]; exact h6
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨T, hT⟩ := hT
  obtain ⟨m, rfl⟩ := h6
  rw [hT] at hs
  have e2 : 6 * m / 2 = 3 * m := by omega
  have e3 : 6 * m / 3 = 2 * m := by omega
  rw [e2, e3] at hs
  unfold Nat.ModEq
  omega

end OMA.Proof_arxiv_1812_06566

open OMA.Proof_arxiv_1812_06566 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06566.main := main_proof
