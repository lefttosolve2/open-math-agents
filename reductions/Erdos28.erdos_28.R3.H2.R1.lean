import OMAReductions.R_Erdos28_erdos_28_R3

namespace OMA.R_Erdos28_erdos_28_R3_H2_R1

open Set AdditiveCombinatorics
open scoped Pointwise

/-- Each new summand can occur in either coordinate, with the other forced. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (F : Finset ℕ) (n : ℕ),
    sumRep (A ∪ (F : Set ℕ)) n ≤ sumRep A n + 2 * F.card

/-- Finite obstruction. For each cap there is a single interval on which every
cover by pair sums already exceeds the cap somewhere inside the interval. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ L : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Iic L →
    (∀ n : ℕ, n ≤ L → ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    ∃ n : ℕ, n ≤ L ∧ B < sumRep (S : Set ℕ) n

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R3.H2 := by
  classical
  intro cost obstruction A hA M N
  obtain ⟨K, hK⟩ := hA.bddAbove
  let F := Finset.Iic K
  let D := A ∪ (F : Set ℕ)
  have cover : ∀ n : ℕ, n ∈ D + D := by
    intro n
    by_cases hn : n ∈ A + A
    · obtain ⟨a, ha, b, hb, e⟩ := Set.mem_add.mp hn
      exact Set.mem_add.mpr ⟨a, Or.inl ha, b, Or.inl hb, e⟩
    · exact Set.mem_add.mpr ⟨n, Or.inr (Finset.mem_Iic.mpr (hK hn)),
        0, Or.inr (Finset.mem_Iic.mpr (Nat.zero_le K)), Nat.add_zero n⟩
  obtain ⟨C, hC⟩ := ((Set.finite_Iic N).image (sumRep A)).bddAbove
  obtain ⟨L, hL⟩ := obstruction (C + M + 2 * F.card)
  let S := (Finset.Iic L).filter (fun x => x ∈ D)
  have trunc : ∀ n : ℕ, n ≤ L → ∃ a ∈ S, ∃ b ∈ S, a + b = n := by
    intro n hn
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_add.mp (cover n)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), ha⟩,
      b, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hb⟩, e⟩
  obtain ⟨n, _, large⟩ := hL S (Finset.filter_subset _ _) trunc
  have sub : (S : Set ℕ) ⊆ D := fun x hx => (Finset.mem_filter.mp hx).2
  have monotoneRep : ∀ X Y : Set ℕ, X ⊆ Y → sumRep X n ≤ sumRep Y n := by
    intro X Y inc
    rw [sumRep_def, sumRep_def]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, ha, hb⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, inc ha, inc hb⟩
  have mono := monotoneRep _ _ sub
  have bound := large.trans_le (mono.trans (cost A F n))
  refine ⟨n, ?_, by omega⟩
  by_contra! hn
  have small : sumRep A n ≤ C := hC ⟨n, hn.le, rfl⟩
  omega

end OMA.R_Erdos28_erdos_28_R3_H2_R1
