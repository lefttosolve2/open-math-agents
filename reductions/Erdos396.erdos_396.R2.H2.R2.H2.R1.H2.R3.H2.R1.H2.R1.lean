import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1

/-! Split the exceptional indices at a fixed prime cutoff. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1

open Finset
open scoped Classical

/-- For a fixed finite set of bases, cofactors missing every upper-half
digit occur with density zero on a nonconstant arithmetic progression. -/
def H1 : Prop :=
  ∀ k M C D : ℕ, k + 1 < M → 0 < D → ∃ N : ℕ, ∀ T ≥ N,
    ∃ E : Finset ℕ, E.card ≤ T / D ∧
      ∀ t < T, ∀ p ≤ C, p.Prime → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
        (∀ a ∈ range (M * (t + 1)),
          2 * ((((M * (t + 1) - 1 - i) / p) / p ^ a) % p) < p) → t ∈ E

/-- Beyond a fixed prime cutoff, simultaneous upper-half digit witnesses
hold on a set of indices large enough to absorb the boundary terms. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B ≥ 2, k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ C ≥ B, ∀ N : ℕ, ∃ T ≥ N, ∃ S ⊆ range T,
      T / B + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
      ∀ t ∈ S, ∀ i ∈ range (k + 1), ∀ p : ℕ, p.Prime → C < p →
        p ∣ M * (t + 1) - 1 - i → 2 * i < p →
        ∃ a ∈ range (M * (t + 1)),
          p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ a) % p)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1.H2 := by
  classical
  intro sparse large k
  obtain ⟨B, hB, hk, hlarge⟩ := large k
  refine ⟨B, hB, hk, ?_⟩
  intro M hM hpr
  obtain ⟨C, _, hseq⟩ := hlarge M hM hpr
  obtain ⟨N, hN⟩ := sparse k M C B hM (by omega)
  obtain ⟨T, hT, S, hS, hcard, hw⟩ := hseq N
  refine ⟨T, ?_⟩
  obtain ⟨E, hE, hcover⟩ := hN T hT
  have bound := Finset.card_sdiff_add_card_eq_card hS
  rw [card_range] at bound
  apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_le_card (t := (range T \ S) ∪ E) ?_) _)
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_union_le _ _) _) (by omega)
  · intro t ht
    obtain ⟨ht, p, _, hp, _, i, hi, hip, hall⟩ := mem_filter.mp ht
    by_cases hs : t ∈ S
    · have hz : 0 ∈ range (M * (t + 1)) := mem_range.mpr (Nat.mul_pos (by omega) (by omega))
      have hd := (hall 0 hz).2
      by_cases hc : C < p
      · obtain ⟨a, ha, hdig⟩ := hw t hs i hi p hp hc hd hip
        exact False.elim ((Nat.not_lt_of_ge hdig) (hall a ha).1)
      · exact mem_union_right _ (hcover t (mem_range.mp ht) p (Nat.le_of_not_gt hc)
          hp i (Nat.le_of_lt_succ (mem_range.mp hi)) hd (fun a ha => (hall a ha).1))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, hs⟩)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1
