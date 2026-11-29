import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
A squared odd prime is 1 or 3 mod 4.
Each residue gets its own bound on the chain length.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3

private theorem mod4_of_odd_prime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    q % 4 = 1 ∨ q % 4 = 3 := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
  have hd : 2 ∣ 4 := by decide
  have hmod : (q % 4) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd q hd, hodd]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    ∀ p ∈ S, p ≠ z → ∀ i : ℕ,
      (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1
                q ∈ n.primeFactors ∧ q ∉ S) → p % 4 = 1 → i ≤ B

def H2 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    ∀ p ∈ S, p ≠ z → ∀ i : ℕ,
      (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1
                q ∈ n.primeFactors ∧ q ∉ S) → p % 4 = 3 → i ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h3
  intro K z
  obtain ⟨B1, k1⟩ := h1 K z
  obtain ⟨B3, k3⟩ := h3 K z
  refine ⟨B1 + B3, ?_⟩
  intro n hn hnsq S hS hbad hK hz p hpS hpz i hchain
  have hs := le_sum B1 B3
  have hchar := (hS p).mp hpS
  rcases mod4_of_odd_prime hchar.1 hchar.2.1 with h | h
  · exact (k1 n hn hnsq S hS hbad hK hz p hpS hpz i hchain h).trans hs.1
  · exact (k3 n hn hnsq S hS hbad hK hz p hpS hpz i hchain h).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3
