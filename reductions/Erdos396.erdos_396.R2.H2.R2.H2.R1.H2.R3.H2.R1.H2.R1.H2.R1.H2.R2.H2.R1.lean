import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

/-- Large prime divisors contribute logarithmic weight on average over smooth shifts. -/
def H1 : Prop :=
  ∀ k u M C : ℕ, 0 < u → k + 1 < M → ∃ L : ℕ, ∀ T ≥ L,
      let A := (range T).filter fun t =>
        ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T
      let D := fun (i p : ℕ) => A.filter fun t => p ∣ M * (t + 1) - 1 - i
      let P := (range (T + 1)).filter fun p => Nat.Prime p ∧ C < p ∧ p ^ u ≤ T
      ∀ i ∈ range (k + 1),
        Nat.log 2 T * A.card ≤ (4 * u) * (∑ p ∈ P, Nat.log 2 p * (D i p).card)

/-- For a suitable smoothness exponent, digit exceptions have small mean multiplicity. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ u : ℕ, 0 < u ∧ ∀ M : ℕ, k + 1 < M →
    ∃ C L : ℕ, ∀ T ≥ L,
      let A := (range T).filter fun t =>
        ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T
      let D := fun (i p : ℕ) => A.filter fun t => p ∣ M * (t + 1) - 1 - i
      let E := fun (i p : ℕ) => (D i p).filter fun t =>
        2 * i < p ∧ ∀ a : ℕ, a < M * (t + 1) →
          2 * ((((M * (t + 1) - 1 - i) / p) / p ^ a) % p) < p
      let P := (range (T + 1)).filter fun p => Nat.Prime p ∧ C < p ∧ p ^ u ≤ T
      ∀ i ∈ range (k + 1),
        (4 * u) * (6 * (k + 1) * (∑ p ∈ P, (E i p).card)) ≤ A.card

lemma combine (b c l e n w : ℕ) (hb : 0 < b) (hc : b * (c * e) ≤ n)
    (hw : l * n ≤ b * w) : c * l * e ≤ w := by
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b * (c * l * e) = l * (b * (c * e)) := by ring
    _ ≤ l * n := Nat.mul_le_mul_left l hc
    _ ≤ b * w := hw

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro weight exceptions k
  obtain ⟨u, hu, h⟩ := exceptions k
  refine ⟨u, hu, ?_⟩
  intro M hM
  obtain ⟨C, L, he⟩ := h M hM
  obtain ⟨N, hw⟩ := weight k u M C hu hM
  refine ⟨C, max L N, ?_⟩
  intro T hT A D E P i hi
  exact combine (4 * u) (6 * (k + 1)) (Nat.log 2 T) (∑ p ∈ P, (E i p).card)
    A.card (∑ p ∈ P, Nat.log 2 p * (D i p).card) (by positivity)
    (he T (le_trans (le_max_left _ _) hT) i hi)
    (hw T (le_trans (le_max_right _ _) hT) i hi)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
