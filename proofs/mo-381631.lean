import OMAStatements.S_mo_381631
import Mathlib

open OMA.S_mo_381631

namespace Y381631

def ga : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j => (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2))
def gb : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j => (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4))
def gc : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j => (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
    (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4))

def a : Fin 5 → ℕ := ![2, 1, 1, 0, 0]
def b : Fin 5 → ℕ := ![1, 3, 0, 2, 2]

lemma ga_deg : HasDegrees ga a := by
  intro v
  fin_cases v
  · exact ⟨{1, 2}, by intro w; fin_cases w <;> simp [ga, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{0}, by intro w; fin_cases w <;> simp [ga, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{0}, by intro w; fin_cases w <;> simp [ga, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨∅, by intro w; fin_cases w <;> simp [ga, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨∅, by intro w; fin_cases w <;> simp [ga, SimpleGraph.fromRel_adj], rfl⟩

lemma gb_deg : HasDegrees gb b := by
  intro v
  fin_cases v
  · exact ⟨{1}, by intro w; fin_cases w <;> simp [gb, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{0, 3, 4}, by intro w; fin_cases w <;> simp [gb, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨∅, by intro w; fin_cases w <;> simp [gb, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{1, 4}, by intro w; fin_cases w <;> simp [gb, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{1, 3}, by intro w; fin_cases w <;> simp [gb, SimpleGraph.fromRel_adj], rfl⟩

lemma gc_deg : HasDegrees gc (a + b) := by
  intro v
  fin_cases v
  · exact ⟨{1, 3, 4}, by intro w; fin_cases w <;> simp [gc, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{0, 2, 3, 4}, by intro w; fin_cases w <;> simp [gc, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{1}, by intro w; fin_cases w <;> simp [gc, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{0, 1}, by intro w; fin_cases w <;> simp [gc, SimpleGraph.fromRel_adj], rfl⟩
  · exact ⟨{0, 1}, by intro w; fin_cases w <;> simp [gc, SimpleGraph.fromRel_adj], rfl⟩

lemma no_pack (Ga Gb : SimpleGraph (Fin 5)) (hd : Disjoint Ga Gb)
    (ha : HasDegrees Ga a) (hb : HasDegrees Gb b) : False := by
  obtain ⟨s0, hs0, c0⟩ := ha 0
  obtain ⟨s3, hs3, c3⟩ := ha 3
  obtain ⟨s4, hs4, c4⟩ := ha 4
  obtain ⟨t1, ht1, d1⟩ := hb 1
  obtain ⟨t2, ht2, d2⟩ := hb 2
  simp only [a, b, Matrix.cons_val] at c0 c3 c4 d1 d2
  rw [Finset.card_eq_zero] at c3 c4 d2
  subst c3 c4 d2
  have sub0 : s0 ⊆ {1, 2} := by
    intro w hw
    have h := (hs0 w).mp hw
    fin_cases w
    · exact (Ga.ne_of_adj h rfl).elim
    · simp
    · simp
    · exact absurd ((hs3 0).mpr h.symm) (Finset.notMem_empty _)
    · exact absurd ((hs4 0).mpr h.symm) (Finset.notMem_empty _)
  have e0 : s0 = {1, 2} := Finset.eq_of_subset_of_card_le sub0 (by rw [c0]; rfl)
  have h01 : Ga.Adj 0 1 := (hs0 1).mp (by rw [e0]; simp)
  have sub1 : t1 ⊆ {3, 4} := by
    intro w hw
    have h := (ht1 w).mp hw
    fin_cases w
    · exfalso
      have hle : Ga ⊓ Gb ≤ ⊥ := hd.le_bot
      exact hle ⟨h01.symm, h⟩
    · exact (Gb.ne_of_adj h rfl).elim
    · exact absurd ((ht2 1).mpr h.symm) (Finset.notMem_empty _)
    · simp
    · simp
  have := Finset.card_le_card sub1
  rw [d1] at this
  simp at this

end Y381631

open Y381631 in

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381631.main) := by
  intro h
  obtain ⟨Ga, Gb, hd, ha, hb⟩ := h 5 a b ⟨ga, ga_deg⟩ ⟨gb, gb_deg⟩ ⟨gc, gc_deg⟩
  exact no_pack Ga Gb hd ha hb
