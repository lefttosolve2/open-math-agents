import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1

/-! A union bound for failed carries among smooth windows of length eighteen. -/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1_H3_R1

open Finset
open scoped Classical

/-- Positive upper density of windows smooth at any fixed power cutoff. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    let S := (range N).filter fun n => 18 ≤ n ∧
      ∀ i < 18, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ b ≤ N
    N < C * S.card

/-- Relative first moment of failed carries on sufficiently smooth windows. -/
def H2 : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ ∀ d : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    let S := (range N).filter fun n => 18 ≤ n ∧
      ∀ i < 18, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ b ≤ N
    let B := fun i : ℕ => S.filter fun n => ∃ p : ℕ, p.Prime ∧
      p ^ b ≤ N ∧ N < p ^ d ∧ p ∣ n - i ∧ ∀ j : ℕ, 2 * (n % p ^ j) < p ^ j
    2 * (∑ i ∈ range 18, (B i).card) ≤ S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1.H3 := by
  intro density moment d₀
  obtain ⟨b, hb, hmoment⟩ := moment
  obtain ⟨C, hC⟩ := density b hb
  let d := max d₀ (2 * C)
  refine ⟨d, le_max_left _ _, ?_⟩
  intro L
  obtain ⟨M, hM⟩ := hmoment d
  obtain ⟨N, hN, hsize⟩ := hC (max L M)
  let S := (range N).filter fun n => 18 ≤ n ∧
    ∀ i < 18, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ b ≤ N
  let B := fun i : ℕ => S.filter fun n => ∃ p : ℕ, p.Prime ∧
    p ^ b ≤ N ∧ N < p ^ d ∧ p ∣ n - i ∧ ∀ j : ℕ, 2 * (n % p ^ j) < p ^ j
  let U := (range 18).biUnion B
  have hsum : 2 * (∑ i ∈ range 18, (B i).card) ≤ S.card :=
    hM N ((le_max_right L M).trans hN)
  have hu : U.card ≤ ∑ i ∈ range 18, (B i).card := card_biUnion_le
  have hhalf : S.card ≤ 2 * (S \ U).card := by
    have hdiff : S.card ≤ (S \ U).card + U.card := card_le_card_sdiff_add_card
    omega
  refine ⟨N, (le_max_left L M).trans hN, ?_⟩
  apply lt_of_lt_of_le (show N < C * S.card from hsize)
  calc
    C * S.card ≤ C * (2 * (S \ U).card) := Nat.mul_le_mul_left _ hhalf
    _ = (2 * C) * (S \ U).card := by ring
    _ ≤ d * _ := Nat.mul_le_mul (le_max_right _ _) (card_le_card ?_)
  intro n hn
  obtain ⟨hs, hu'⟩ := mem_sdiff.mp hn
  simp only [S, mem_filter] at hs
  obtain ⟨hnN, hn18, hsmooth⟩ := hs
  refine mem_filter.mpr ⟨hnN, hn18, ?_⟩
  intro p hp hpd i hi hpi
  by_contra! hfail
  exact hu' (mem_biUnion.mpr ⟨i, mem_range.mpr hi,
    mem_filter.mpr ⟨(by simpa only [S, mem_filter] using And.intro hnN (And.intro hn18 hsmooth)), p, hp, hsmooth i hi p hp hpi, hpd, hpi, hfail⟩⟩)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1_H3_R1
