import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-! Bound the exceptional union by weighted prime incidences. -/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- The logarithmic weight of distinct prime divisors is bounded by the size of each progression value. -/
def H1 : Prop :=
  ∀ k u M C T : ℕ, k + 1 < M → M ≤ T → 2 ≤ T →
      let A := (range T).filter fun t =>
        ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T
      let D := fun (i p : ℕ) => A.filter fun t => p ∣ M * (t + 1) - 1 - i
      let P := (range (T + 1)).filter fun p => Nat.Prime p ∧ C < p ∧ p ^ u ≤ T
      ∀ i ∈ range (k + 1),
        (∑ p ∈ P, Nat.log 2 p * (D i p).card) ≤ 3 * Nat.log 2 T * A.card

/-- In each shift, digit-restricted prime incidences consume only a small fraction
of the logarithmically weighted divisor count on smooth tuples. -/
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
        6 * (k + 1) * Nat.log 2 T * (∑ p ∈ P, (E i p).card) ≤
          ∑ p ∈ P, Nat.log 2 p * (D i p).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro weight digits k
  obtain ⟨u, hu, h⟩ := digits k
  refine ⟨u, hu, ?_⟩
  intro M hM
  obtain ⟨C, L, hL⟩ := h M hM
  refine ⟨C, max L (max M 2), ?_⟩
  intro T hT
  have hLT : L ≤ T := by omega
  have hMT : M ≤ T := by omega
  have h2T : 2 ≤ T := by omega
  let A := (range T).filter fun t =>
    ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime →
      p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T
  let D := fun (i p : ℕ) => A.filter fun t => p ∣ M * (t + 1) - 1 - i
  let E := fun (i p : ℕ) => (D i p).filter fun t =>
    2 * i < p ∧ ∀ a : ℕ, a < M * (t + 1) →
      2 * ((((M * (t + 1) - 1 - i) / p) / p ^ a) % p) < p
  let P := (range (T + 1)).filter fun p => Nat.Prime p ∧ C < p ∧ p ^ u ≤ T
  let I := range (k + 1)
  have logpos : 0 < Nat.log 2 T := Nat.log_pos (by decide) h2T
  have bound (i) (hi : i ∈ I) :
      (k + 1) * (2 * ∑ p ∈ P, (E i p).card) ≤ A.card := by
    have hd := (hL T hLT i hi).trans (weight k u M C T hM hMT h2T i hi)
    change 6 * (k + 1) * Nat.log 2 T * (∑ p ∈ P, (E i p).card) ≤
      3 * Nat.log 2 T * A.card at hd
    have hmul : 3 * Nat.log 2 T * ((k + 1) * (2 * ∑ p ∈ P, (E i p).card)) ≤ 3 * Nat.log 2 T * A.card := by
      convert hd using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have total := sum_le_sum (s := I) bound
  simp only [← mul_sum, sum_const, smul_eq_mul, I, card_range] at total
  have hs := Nat.le_of_mul_le_mul_left total (by omega : 0 < k + 1)
  let U := I.biUnion fun i => P.biUnion fun p => E i p
  have hc : U.card ≤ ∑ i ∈ I, ∑ p ∈ P, (E i p).card :=
    card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
  apply le_trans _ (le_trans (Nat.mul_le_mul_left 2 hc) hs)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨ha, i, hi, p, hp, hC, hpow, hd, hip, hf⟩ := mem_filter.mp ht
  have hpt : p ≤ T := (Nat.le_self_pow (by omega : u ≠ 0) p).trans hpow
  apply mem_biUnion.mpr
  refine ⟨i, hi, ?_⟩
  apply mem_biUnion.mpr
  refine ⟨p, ?_, ?_⟩
  · exact
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hC, hpow⟩
  · dsimp only [E]
    apply (@Finset.mem_filter _ _ _ _ _).mpr
    refine ⟨?_, hip, fun a ha => hf a (mem_range.mpr ha)⟩
    exact mem_filter.mpr ⟨ha, hd⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
