import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-! Count smooth tuples and discard indices with an exceptional prime divisor. -/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Simultaneous smooth values in the progression exceed twice the boundary budget
at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ k u : ℕ, 0 < u → ∃ B ≥ 2, k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ N : ℕ, ∃ T ≥ N,
      let A := (range T).filter fun t =>
        ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T
      2 * (T / B + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < A.card

/-- On sufficiently smooth tuples, at most half the indices have an exceptional
prime above the fixed cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ u : ℕ, 0 < u ∧ ∀ M : ℕ, k + 1 < M →
    ∃ C L : ℕ, ∀ T ≥ L,
      let A := (range T).filter fun t =>
        ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T
      2 * (A.filter (fun t => ∃ i ∈ range (k + 1), ∃ p : ℕ,
      p.Prime ∧ C < p ∧ p ^ u ≤ T ∧ p ∣ M * (t + 1) - 1 - i ∧ 2 * i < p ∧
      ∀ a ∈ range (M * (t + 1)),
        2 * ((((M * (t + 1) - 1 - i) / p) / p ^ a) % p) < p)).card ≤ A.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro mass sieve k
  obtain ⟨u, hu, hs⟩ := sieve k
  obtain ⟨B, hB, hk, hm⟩ := mass k u hu
  refine ⟨B, hB, hk, ?_⟩
  intro M hM hpr
  obtain ⟨C, L, hL⟩ := hs M hM
  refine ⟨max C B, le_max_right _ _, ?_⟩
  intro N
  obtain ⟨T, hT, hmass⟩ := hm M hM hpr (max N L)
  let A := (range T).filter fun t =>
        ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T
  let E := A.filter (fun t => ∃ i ∈ range (k + 1), ∃ p : ℕ,
      p.Prime ∧ C < p ∧ p ^ u ≤ T ∧ p ∣ M * (t + 1) - 1 - i ∧ 2 * i < p ∧
      ∀ a ∈ range (M * (t + 1)),
        2 * ((((M * (t + 1) - 1 - i) / p) / p ^ a) % p) < p)
  have hbad : 2 * E.card ≤ A.card := hL T ((le_max_right N L).trans hT)
  have he : E ⊆ A := filter_subset _ _
  have hcard := card_sdiff_add_card_eq_card he
  change 2 * _ < A.card at hmass
  refine ⟨T, (le_max_left N L).trans hT, A \ E,
    (sdiff_subset.trans (filter_subset _ _)), by omega, ?_⟩
  intro t ht i hi p hp hC hd hip
  obtain ⟨ha, hn⟩ := mem_sdiff.mp ht
  by_contra! hf
  apply hn
  exact mem_filter.mpr ⟨ha, i, hi, p, hp, (le_max_left C B).trans_lt hC,
    (mem_filter.mp ha).2 i hi p hp hd, hd, hip, hf⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
