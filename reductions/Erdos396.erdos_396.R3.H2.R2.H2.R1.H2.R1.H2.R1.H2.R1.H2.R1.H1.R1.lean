import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Separate exponent-one divisibility from sparse repeated-prime exceptions. -/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

-- An exponent-one prime needs only a single carry.
def H1 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter fun n => k < n ∧
      ∀ i ≤ k, ∀ p, (n - i).factorization p = 1 →
        1 ≤ (n - i).centralBinom.factorization p).card

-- Deficient repeated prime factors have density zero across fixed shifts.
def H2 : Prop :=
  ∀ k d : ℕ, ∃ L : ℕ, ∀ N ≥ L,
    d * ((range N).filter fun n => ∃ i ≤ k, ∃ p,
      2 ≤ (n - i).factorization p ∧
      (n - i).centralBinom.factorization p < (n - i).factorization p).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro single repeated k
  obtain ⟨d, hd⟩ := single k
  refine ⟨2 * d, fun L => ?_⟩
  obtain ⟨M, hM⟩ := repeated k (2 * d)
  obtain ⟨N, hN, hc⟩ := hd (max L M)
  refine ⟨N, le_trans (le_max_left ..) hN, ?_⟩
  have hb := hM N (le_trans (le_max_right ..) hN)
  let A := (range N).filter fun n => k < n ∧
    ∀ i ≤ k, ∀ p, (n - i).factorization p = 1 → 1 ≤ (n - i).centralBinom.factorization p
  let B := (range N).filter fun n => ∃ i ≤ k, ∃ p, 2 ≤ (n - i).factorization p ∧
    (n - i).centralBinom.factorization p < (n - i).factorization p
  let G := (range N).filter fun n => k < n ∧ ∀ i ≤ k, n - i ∣ (n - i).centralBinom
  change N < d * A.card at hc
  change 2 * d * B.card ≤ N at hb
  change N < 2 * d * G.card
  have sub : A ⊆ G ∪ B := by
    intro n hn
    obtain ⟨hr, hk, hs⟩ := mem_filter.mp hn
    apply mem_union.mpr
    by_cases h : n ∈ B
    · exact Or.inr h
    left
    apply mem_filter.mpr
    refine ⟨hr, hk, fun i hi => ?_⟩
    apply (Nat.factorization_le_iff_dvd (by omega : n - i ≠ 0)
      (Nat.centralBinom_ne_zero _)).mp
    intro p
    by_contra! hf
    have he := hs i hi p
    exact h (mem_filter.mpr ⟨hr, i, hi, p, by omega, hf⟩)
  have bound := Nat.mul_le_mul_left d ((card_le_card sub).trans (card_union_le G B))
  rw [Nat.mul_add] at bound
  simp only [Nat.two_mul, Nat.add_mul] at hb ⊢
  omega

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
