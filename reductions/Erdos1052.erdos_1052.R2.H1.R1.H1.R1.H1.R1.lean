import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1

/-!
Reduction of the uniform bound on repeated seed primes dividing 2^v2+1 into its two odd residue classes mod 4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1

open Erdos1052

/-- Uniform bound on the repeated odd primes of n dividing 2 ^ v2(n) + 1 that are 1 mod 4. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → (R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 4 = 1)).card ≤ K

/-- Uniform bound on the repeated odd primes of n dividing 2 ^ v2(n) + 1 that are 3 mod 4. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → (R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 4 = 3)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K3, hK3⟩ := h2
  dsimp only at hK1 hK3
  refine ⟨K1 + K3, ?_⟩
  intro n hn
  dsimp only
  intro hS4
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hle1 : (R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 4 = 1)).card ≤ K1 := by
    simpa [R] using (hK1 n hn hS4)
  have hle3 : (R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 4 = 3)).card ≤ K3 := by
    simpa [R] using (hK3 n hn hS4)
  let A := R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1)
  let A1 := R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 4 = 1)
  let A3 := R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 4 = 3)
  have hsplit : A = A1 ∪ A3 := by
    ext p
    simp only [A, A1, A3, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpR, hpdiv⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpR).1
      have hpne2 : p ≠ 2 := (Finset.mem_filter.mp hpR).2.1
      have hodd : Odd p := hpprime.odd_of_ne_two hpne2
      have hm2 : p % 2 = 1 := by
        simpa [Nat.odd_iff] using hodd
      have hlt : p % 4 < 4 := Nat.mod_lt p (by omega)
      have hmod : (p % 4) % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4)
      have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hpmod with h | h
      · exact Or.inl ⟨hpR, hpdiv, h⟩
      · exact Or.inr ⟨hpR, hpdiv, h⟩
    · rintro (⟨hpR, hpdiv, _⟩ | ⟨hpR, hpdiv, _⟩)
      · exact ⟨hpR, hpdiv⟩
      · exact ⟨hpR, hpdiv⟩
  have hdisj : Disjoint A1 A3 := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpA1 hpA3
    have h1 : p % 4 = 1 := (Finset.mem_filter.mp hpA1).2.2
    have h3 : p % 4 = 3 := (Finset.mem_filter.mp hpA3).2.2
    omega
  change A.card ≤ K1 + K3
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  exact add_le_add hle1 hle3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1
