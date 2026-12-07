import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-! Finite incidence analysis of a weight-nineteen layout. -/

-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3

open Finset

private def layout (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5], [1, 5], [2, 5], [3, 4, 5], [3], [4], [5], [], [], []] : List (List (Fin 6)))[p.val]!).toFinset

private def lift (p : Fin 12) : Finset (Fin 6) := layout ⟨p.val, by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma classify : ∀ p q r : Fin 12, p ≠ q → p ≠ r → q ≠ r →
    Disjoint (lift p) (lift q) → Disjoint (lift p) (lift r) → Disjoint (lift q) (lift r) →
    ({p, q, r} : Finset (Fin 12)) = {3, 7, 11} ∨
    ({p, q, r} : Finset (Fin 12)) = {3, 8, 10} ∨
    ({p, q, r} : Finset (Fin 12)) = {4, 6, 11} ∨
    ({p, q, r} : Finset (Fin 12)) = {4, 8, 9} ∨
    ({p, q, r} : Finset (Fin 12)) = {5, 6, 10} ∨
    ({p, q, r} : Finset (Fin 12)) = {5, 7, 9} := by decide +kernel

private lemma maximal0 : ∀ t : Fin 12, t ≠ 3 → t ≠ 7 → t ≠ 11 →
    ¬ Disjoint (lift t) (lift 3) ∨ ¬ Disjoint (lift t) (lift 7) ∨
      ¬ Disjoint (lift t) (lift 11) := by decide
private lemma maximal1 : ∀ t : Fin 12, t ≠ 3 → t ≠ 8 → t ≠ 10 →
    ¬ Disjoint (lift t) (lift 3) ∨ ¬ Disjoint (lift t) (lift 8) ∨
      ¬ Disjoint (lift t) (lift 10) := by decide
private lemma maximal2 : ∀ t : Fin 12, t ≠ 4 → t ≠ 6 → t ≠ 11 →
    ¬ Disjoint (lift t) (lift 4) ∨ ¬ Disjoint (lift t) (lift 6) ∨
      ¬ Disjoint (lift t) (lift 11) := by decide
private lemma maximal3 : ∀ t : Fin 12, t ≠ 4 → t ≠ 8 → t ≠ 9 →
    ¬ Disjoint (lift t) (lift 4) ∨ ¬ Disjoint (lift t) (lift 8) ∨
      ¬ Disjoint (lift t) (lift 9) := by decide
private lemma maximal4 : ∀ t : Fin 12, t ≠ 5 → t ≠ 6 → t ≠ 10 →
    ¬ Disjoint (lift t) (lift 5) ∨ ¬ Disjoint (lift t) (lift 6) ∨
      ¬ Disjoint (lift t) (lift 10) := by decide
private lemma maximal5 : ∀ t : Fin 12, t ≠ 5 → t ≠ 7 → t ≠ 9 →
    ¬ Disjoint (lift t) (lift 5) ∨ ¬ Disjoint (lift t) (lift 7) ∨
      ¬ Disjoint (lift t) (lift 9) := by decide

theorem main : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro s compatible many
  have disj : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (lift p) (lift q) := compatible
  obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ := Finset.two_lt_card.mp many
  have sub : ({p, q, r} : Finset (Fin 12)) ⊆ s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rcases classify p q r pq pr qr (disj p hp q hq pq) (disj p hp r hr pr)
      (disj q hq r hr qr) with e | e | e | e | e | e <;> rw [e] at sub
  · have hp' : (3 : Fin 12) ∈ s := sub (by decide)
    have hq' : (7 : Fin 12) ∈ s := sub (by decide)
    have hr' : (11 : Fin 12) ∈ s := sub (by decide)
    have eq : s = {3, 7, 11} := by
      apply Subset.antisymm ?_ sub
      intro t ht
      by_cases hout : t ∈ ({3, 7, 11} : Finset (Fin 12))
      · exact hout
      exfalso
      have ne₁ : t ≠ 3 := fun h => hout (h ▸ (by decide : (3 : Fin 12) ∈ ({3, 7, 11} : Finset (Fin 12))))
      have ne₂ : t ≠ 7 := fun h => hout (h ▸ (by decide : (7 : Fin 12) ∈ ({3, 7, 11} : Finset (Fin 12))))
      have ne₃ : t ≠ 11 := fun h => hout (h ▸ (by decide : (11 : Fin 12) ∈ ({3, 7, 11} : Finset (Fin 12))))
      rcases maximal0 t ne₁ ne₂ ne₃ with h | h | h
      · exact h (disj t ht _ hp' ne₁)
      · exact h (disj t ht _ hq' ne₂)
      · exact h (disj t ht _ hr' ne₃)
    exact Or.inl (eq)
  · have hp' : (3 : Fin 12) ∈ s := sub (by decide)
    have hq' : (8 : Fin 12) ∈ s := sub (by decide)
    have hr' : (10 : Fin 12) ∈ s := sub (by decide)
    have eq : s = {3, 8, 10} := by
      apply Subset.antisymm ?_ sub
      intro t ht
      by_cases hout : t ∈ ({3, 8, 10} : Finset (Fin 12))
      · exact hout
      exfalso
      have ne₁ : t ≠ 3 := fun h => hout (h ▸ (by decide : (3 : Fin 12) ∈ ({3, 8, 10} : Finset (Fin 12))))
      have ne₂ : t ≠ 8 := fun h => hout (h ▸ (by decide : (8 : Fin 12) ∈ ({3, 8, 10} : Finset (Fin 12))))
      have ne₃ : t ≠ 10 := fun h => hout (h ▸ (by decide : (10 : Fin 12) ∈ ({3, 8, 10} : Finset (Fin 12))))
      rcases maximal1 t ne₁ ne₂ ne₃ with h | h | h
      · exact h (disj t ht _ hp' ne₁)
      · exact h (disj t ht _ hq' ne₂)
      · exact h (disj t ht _ hr' ne₃)
    exact Or.inr (Or.inl (eq))
  · have hp' : (4 : Fin 12) ∈ s := sub (by decide)
    have hq' : (6 : Fin 12) ∈ s := sub (by decide)
    have hr' : (11 : Fin 12) ∈ s := sub (by decide)
    have eq : s = {4, 6, 11} := by
      apply Subset.antisymm ?_ sub
      intro t ht
      by_cases hout : t ∈ ({4, 6, 11} : Finset (Fin 12))
      · exact hout
      exfalso
      have ne₁ : t ≠ 4 := fun h => hout (h ▸ (by decide : (4 : Fin 12) ∈ ({4, 6, 11} : Finset (Fin 12))))
      have ne₂ : t ≠ 6 := fun h => hout (h ▸ (by decide : (6 : Fin 12) ∈ ({4, 6, 11} : Finset (Fin 12))))
      have ne₃ : t ≠ 11 := fun h => hout (h ▸ (by decide : (11 : Fin 12) ∈ ({4, 6, 11} : Finset (Fin 12))))
      rcases maximal2 t ne₁ ne₂ ne₃ with h | h | h
      · exact h (disj t ht _ hp' ne₁)
      · exact h (disj t ht _ hq' ne₂)
      · exact h (disj t ht _ hr' ne₃)
    exact Or.inr (Or.inr (Or.inl (eq)))
  · have hp' : (4 : Fin 12) ∈ s := sub (by decide)
    have hq' : (8 : Fin 12) ∈ s := sub (by decide)
    have hr' : (9 : Fin 12) ∈ s := sub (by decide)
    have eq : s = {4, 8, 9} := by
      apply Subset.antisymm ?_ sub
      intro t ht
      by_cases hout : t ∈ ({4, 8, 9} : Finset (Fin 12))
      · exact hout
      exfalso
      have ne₁ : t ≠ 4 := fun h => hout (h ▸ (by decide : (4 : Fin 12) ∈ ({4, 8, 9} : Finset (Fin 12))))
      have ne₂ : t ≠ 8 := fun h => hout (h ▸ (by decide : (8 : Fin 12) ∈ ({4, 8, 9} : Finset (Fin 12))))
      have ne₃ : t ≠ 9 := fun h => hout (h ▸ (by decide : (9 : Fin 12) ∈ ({4, 8, 9} : Finset (Fin 12))))
      rcases maximal3 t ne₁ ne₂ ne₃ with h | h | h
      · exact h (disj t ht _ hp' ne₁)
      · exact h (disj t ht _ hq' ne₂)
      · exact h (disj t ht _ hr' ne₃)
    exact Or.inr (Or.inr (Or.inr (Or.inl (eq))))
  · have hp' : (5 : Fin 12) ∈ s := sub (by decide)
    have hq' : (6 : Fin 12) ∈ s := sub (by decide)
    have hr' : (10 : Fin 12) ∈ s := sub (by decide)
    have eq : s = {5, 6, 10} := by
      apply Subset.antisymm ?_ sub
      intro t ht
      by_cases hout : t ∈ ({5, 6, 10} : Finset (Fin 12))
      · exact hout
      exfalso
      have ne₁ : t ≠ 5 := fun h => hout (h ▸ (by decide : (5 : Fin 12) ∈ ({5, 6, 10} : Finset (Fin 12))))
      have ne₂ : t ≠ 6 := fun h => hout (h ▸ (by decide : (6 : Fin 12) ∈ ({5, 6, 10} : Finset (Fin 12))))
      have ne₃ : t ≠ 10 := fun h => hout (h ▸ (by decide : (10 : Fin 12) ∈ ({5, 6, 10} : Finset (Fin 12))))
      rcases maximal4 t ne₁ ne₂ ne₃ with h | h | h
      · exact h (disj t ht _ hp' ne₁)
      · exact h (disj t ht _ hq' ne₂)
      · exact h (disj t ht _ hr' ne₃)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq)))))
  · have hp' : (5 : Fin 12) ∈ s := sub (by decide)
    have hq' : (7 : Fin 12) ∈ s := sub (by decide)
    have hr' : (9 : Fin 12) ∈ s := sub (by decide)
    have eq : s = {5, 7, 9} := by
      apply Subset.antisymm ?_ sub
      intro t ht
      by_cases hout : t ∈ ({5, 7, 9} : Finset (Fin 12))
      · exact hout
      exfalso
      have ne₁ : t ≠ 5 := fun h => hout (h ▸ (by decide : (5 : Fin 12) ∈ ({5, 7, 9} : Finset (Fin 12))))
      have ne₂ : t ≠ 7 := fun h => hout (h ▸ (by decide : (7 : Fin 12) ∈ ({5, 7, 9} : Finset (Fin 12))))
      have ne₃ : t ≠ 9 := fun h => hout (h ▸ (by decide : (9 : Fin 12) ∈ ({5, 7, 9} : Finset (Fin 12))))
      rcases maximal5 t ne₁ ne₂ ne₃ with h | h | h
      · exact h (disj t ht _ hp' ne₁)
      · exact h (disj t ht _ hq' ne₂)
      · exact h (disj t ht _ hr' ne₃)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq)))))


end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3.main
