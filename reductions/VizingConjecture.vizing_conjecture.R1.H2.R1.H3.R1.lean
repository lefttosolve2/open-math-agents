import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1
import Mathlib

/-!
Reduction of `VizingConjecture.vizing_conjecture.R1.H2.R1.H3` (`4 ≤ γ(G)` and `4 ≤ γ(H)`) by
proving `γ(G) ≤ |α|`, `γ(H) ≤ |β|`, unconditionally discharging the edgeless cases `G = ⊥` and
`H = ⊥` (via fiberwise domination summation), and splitting `γ(G) = 4 ∨ γ(H) = 4` (`H1`) from
`5 ≤ γ(G) ∧ 5 ≤ γ(H)` (`H2`) with `∃ u v, G.Adj u v` and `∃ x y, H.Adj x y`.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1

open SimpleGraph
open scoped Classical

private lemma dominationNumber_le_card {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    G.dominationNumber ≤ Fintype.card α := by
  have hdom : G.IsDominating ((Finset.univ : Finset α) : Set α) :=
    fun v => Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v))
  have hle := SimpleGraph.dominationNumber_le_of_isDominating G Finset.univ hdom
  simpa using hle

private lemma vizing_of_left_bot {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hbot : ∀ u v : α, ¬ G.Adj u v) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hDcard⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber (G □ H)
  have hfiber : ∀ a : α, H.dominationNumber ≤ (D.filter (fun p : α × β => p.1 = a)).card := by
    intro a
    let Fa : Finset β := (D.filter (fun p : α × β => p.1 = a)).image Prod.snd
    have hdomFa : H.IsDominating (Fa : Set β) := by
      intro b
      rcases hD (a, b) with hmem | ⟨q, hqD, hadj⟩
      · left
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, rfl⟩, rfl⟩)
      · rw [SimpleGraph.boxProd_adj] at hadj
        rcases hadj with ⟨hGadj, _⟩ | ⟨hHadj, haq⟩
        · exact absurd hGadj (hbot a q.1)
        · right
          refine ⟨q.2, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q,
            Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hqD, haq.symm⟩, rfl⟩), hHadj⟩
    have hle := SimpleGraph.dominationNumber_le_of_isDominating H Fa hdomFa
    exact hle.trans Finset.card_image_le
  have hsum : Fintype.card α * H.dominationNumber ≤ D.card := by
    calc
      Fintype.card α * H.dominationNumber
          = ∑ _a : α, H.dominationNumber := by simp
      _ ≤ ∑ a : α, (D.filter (fun p : α × β => p.1 = a)).card :=
            Finset.sum_le_sum (fun a _ => hfiber a)
      _ = D.card := by
            symm
            exact Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)
  have hGcard : G.dominationNumber ≤ Fintype.card α := dominationNumber_le_card G
  calc
    G.dominationNumber * H.dominationNumber
        ≤ Fintype.card α * H.dominationNumber := Nat.mul_le_mul_right _ hGcard
    _ ≤ D.card := hsum
    _ = (G □ H).dominationNumber := hDcard

private lemma vizing_of_right_bot {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hbot : ∀ u v : β, ¬ H.Adj u v) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  have hcomm := OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.dominationNumber_boxProd_comm_le G H
  have hsw := vizing_of_left_bot H G hbot
  rw [mul_comm]
  exact hsw.trans hcomm

/-- Boundary case `γ(G) = 4 ∨ γ(H) = 4` with nonempty edge sets and `4 ≤ |α|, |β|`. -/
def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    4 ≤ G.dominationNumber → 4 ≤ H.dominationNumber →
    (G.dominationNumber = 4 ∨ H.dominationNumber = 4) →
    4 ≤ Fintype.card α → 4 ≤ Fintype.card β →
    (∃ u v : α, G.Adj u v) → (∃ x y : β, H.Adj x y) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Main open core `5 ≤ γ(G) ∧ 5 ≤ γ(H)` with nonempty edge sets and `5 ≤ |α|, |β|`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    5 ≤ G.dominationNumber → 5 ≤ H.dominationNumber →
    5 ≤ Fintype.card α → 5 ≤ Fintype.card β →
    (∃ u v : α, G.Adj u v) → (∃ x y : β, H.Adj x y) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 α β _ _ _ _ G H hG4 hH4
  by_cases hGedge : ∃ u v : α, G.Adj u v
  · by_cases hHedge : ∃ x y : β, H.Adj x y
    · have hα := dominationNumber_le_card G
      have hβ := dominationNumber_le_card H
      by_cases h4 : G.dominationNumber = 4 ∨ H.dominationNumber = 4
      · exact h1 G H hG4 hH4 h4 (by omega) (by omega) hGedge hHedge
      · push Not at h4
        exact h2 G H (by omega) (by omega) (by omega) (by omega) hGedge hHedge
    · push Not at hHedge
      exact vizing_of_right_bot G H hHedge
  · push Not at hGedge
    exact vizing_of_left_bot G H hGedge

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1
