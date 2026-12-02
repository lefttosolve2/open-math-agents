import OMAStatements.S_mo_296411
import Mathlib
open OMA.S_mo_296411

namespace OMA.Sol296411

def c (v : Fin 8 → ℤ) : Prop :=
  ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8

instance (v : Fin 8 → ℤ) : Decidable (c v) := by unfold c; infer_instance

def O : Finset (Fin 8 → ℤ) := Fintype.piFinset fun _ => ({-1, 1} : Finset ℤ)
def E : Finset (Fin 8 → ℤ) := Fintype.piFinset fun _ => ({-2, 0, 2} : Finset ℤ)

theorem key : roots = O.filter c ∪ E.filter c := by
  ext v
  simp only [roots, cube, O, E, c, Finset.mem_filter, Finset.mem_union, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, hp, h2⟩
    rcases hp with hp | hp
    · right
      refine ⟨fun i => ?_, Or.inl hp, h2⟩
      obtain ⟨k, hk⟩ := hp i
      have := hb i
      omega
    · left
      refine ⟨fun i => ?_, Or.inr hp, h2⟩
      obtain ⟨k, hk⟩ := hp i
      have := hb i
      omega
  · rintro (⟨hb, h⟩ | ⟨hb, h⟩)
    · exact ⟨fun i => by rcases hb i with h | h <;> rw [h] <;> norm_num, h⟩
    · exact ⟨fun i => by rcases hb i with h | h | h <;> rw [h] <;> norm_num, h⟩

theorem disj : Disjoint (O.filter c) (E.filter c) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [O, E, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton] at h1 h2
  have a := h1.1 0
  have b := h2.1 0
  omega

set_option maxHeartbeats 0 in
theorem cO : (O.filter c).card = 128 := by decide +kernel

set_option maxHeartbeats 0 in
theorem cE : (E.filter c).card = 112 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sO : ∑ v ∈ (O.filter c).filter lastNonzeroPos, v = ![0, 0, 0, 0, 0, 0, 0, 64] := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem sE : ∑ v ∈ (E.filter c).filter lastNonzeroPos, v = ![0, 4, 8, 12, 16, 20, 24, 28] := by
  decide +kernel

end OMA.Sol296411

open OMA.Sol296411 in
theorem OMA.solution : type_of% @OMA.S_mo_296411.main := by
  rw [key]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_union_of_disjoint disj, cO, cE]
  · rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter disj), sO, sE]
    funext i
    fin_cases i <;> rfl
