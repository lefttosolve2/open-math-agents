import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2
import Mathlib

/-!
# Pre-verified proof of PR #40278 H1 (`Erdos101.erdos_101.R3.H2.R2.H1`)
Credit: @DPS0340
-/

namespace Scratch40278H1

open EuclideanGeometry
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma card_le_choose_two {X : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ line[ℝ, a, b] = L) :
    B.card ≤ X.card.choose 2 := by
  let f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L =>
    if h : L ∈ B then
      let a := (hB L h).choose
      let b := (hB L h).choose_spec.2.choose
      {a, b}
    else ∅
  have hmaps : ∀ L ∈ B, f L ∈ X.powersetCard 2 := by
    intro L hL
    simp only [f, dif_pos hL]
    set a := (hB L hL).choose
    have ha := (hB L hL).choose_spec.1
    set b := (hB L hL).choose_spec.2.choose
    have hb := (hB L hL).choose_spec.2.choose_spec.1
    have hab := (hB L hL).choose_spec.2.choose_spec.2.1
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]; exact hb
  have hinj : Set.InjOn f (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h₁ : L₁ ∈ B := hL₁
    have h₂ : L₂ ∈ B := hL₂
    simp only [f, dif_pos h₁, dif_pos h₂] at heq
    set a₁ := (hB L₁ h₁).choose
    set b₁ := (hB L₁ h₁).choose_spec.2.choose
    have hab₁ := (hB L₁ h₁).choose_spec.2.choose_spec.2.1
    have hline₁ := (hB L₁ h₁).choose_spec.2.choose_spec.2.2
    set a₂ := (hB L₂ h₂).choose
    set b₂ := (hB L₂ h₂).choose_spec.2.choose
    have hline₂ := (hB L₂ h₂).choose_spec.2.choose_spec.2.2
    have ha₁_mem : a₁ ∈ ({a₂, b₂} : Finset ℝ²) := heq ▸ Finset.mem_insert_self a₁ {b₁}
    have hb₁_mem : b₁ ∈ ({a₂, b₂} : Finset ℝ²) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    have ha₂L₂ : a₂ ∈ line[ℝ, a₂, b₂] := left_mem_affineSpan_pair ℝ a₂ b₂
    have hb₂L₂ : b₂ ∈ line[ℝ, a₂, b₂] := right_mem_affineSpan_pair ℝ a₂ b₂
    have ha₁L₂ : a₁ ∈ line[ℝ, a₂, b₂] := by
      rcases Finset.mem_insert.mp ha₁_mem with h | h
      · rw [h]; exact ha₂L₂
      · rw [Finset.mem_singleton.mp h]; exact hb₂L₂
    have hb₁L₂ : b₁ ∈ line[ℝ, a₂, b₂] := by
      rcases Finset.mem_insert.mp hb₁_mem with h | h
      · rw [h]; exact ha₂L₂
      · rw [Finset.mem_singleton.mp h]; exact hb₂L₂
    calc L₁ = line[ℝ, a₁, b₁] := hline₁.symm
      _ = line[ℝ, a₂, b₂] := affineSpan_pair_eq_of_mem_of_mem_of_ne ha₁L₂ hb₁L₂ hab₁
      _ = L₂ := hline₂
  calc B.card ≤ (X.powersetCard 2).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = X.card.choose 2 := Finset.card_powersetCard 2 X

theorem four_line_split_bound :
    ∀ T G U : Finset ℝ², (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ G.card.choose 2 + U.card.choose 2 := by
  intro T G U hG
  let hfin := four_lines_finite T
  let A := hfin.toFinset
  have hncard : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  let P : AffineSubspace ℝ ℝ² → Prop :=
    fun L => 3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card
  let A₁ := A.filter P
  let A₂ := A.filter (fun L => ¬ P L)
  have hsplit : A.card = A₁.card + A₂.card := (Finset.card_filter_add_card_filter_not P).symm
  have h₁ : A₁.card ≤ G.card.choose 2 := by
    refine card_le_choose_two fun L hL => ?_
    obtain ⟨hLA, hPL⟩ := Finset.mem_filter.mp hL
    exact hG L (hfin.mem_toFinset.mp hLA) hPL
  have h₂ : A₂.card ≤ U.card.choose 2 := by
    refine card_le_choose_two fun L hL => ?_
    obtain ⟨hLA, hnotP⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := hfin.mem_toFinset.mp hLA
    have hcard4 : (T.filter (fun p => p ∈ L)).card = 4 := four_points hL4
    have hpart : ((T.filter (fun p => p ∈ L)).filter (fun p => p ∈ U)).card +
        ((T.filter (fun p => p ∈ L)).filter (fun p => p ∉ U)).card = 4 := by
      exact (Finset.card_filter_add_card_filter_not (fun p => p ∈ U)).trans hcard4
    have hle2 : ((T.filter (fun p => p ∈ L)).filter (fun p => p ∉ U)).card ≤ 2 := by
      dsimp [P] at hnotP; omega
    have hgt1 : 1 < ((T.filter (fun p => p ∈ L)).filter (fun p => p ∈ U)).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have huL := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have huU := (Finset.mem_filter.mp hu).2
    have hvL := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hvU := (Finset.mem_filter.mp hv).2
    exact ⟨u, huU, v, hvU, huv, line_through hL4 huL hvL huv⟩
  rw [hncard, hsplit]
  exact Nat.add_le_add h₁ h₂

end Scratch40278H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2.H1 := Scratch40278H1.four_line_split_bound
