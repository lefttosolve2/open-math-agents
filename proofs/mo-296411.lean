import OMAStatements.S_mo_296411
import Mathlib

open OMA.S_mo_296411

theorem OMA.e8_roots_eq : roots =
    ((Fintype.piFinset fun _ => ({-2, 0, 2} : Finset ℤ)) ∪
      (Fintype.piFinset fun _ => ({-1, 1} : Finset ℤ))).filter fun v =>
    ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8 := by
  ext v
  rw [roots, cube, Finset.mem_filter, Finset.mem_filter, Finset.mem_union, Fintype.mem_piFinset,
    Fintype.mem_piFinset, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hp, h4, h8⟩
    refine ⟨?_, hp, h4, h8⟩
    rcases hp with he | ho
    · left
      intro i
      have := hc i
      obtain ⟨k, hk⟩ := he i
      omega
    · right
      intro i
      have := hc i
      obtain ⟨k, hk⟩ := ho i
      omega
  · rintro ⟨hc, hp, h4, h8⟩
    refine ⟨fun i => ?_, hp, h4, h8⟩
    rcases hc with h | h
    · have := h i
      omega
    · have := h i
      omega

theorem OMA.e8_disj : Disjoint (Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)) (Fintype.piFinset fun _ : Fin 8 => ({-1, 1} : Finset ℤ)) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [Fintype.mem_piFinset] at h1 h2
  have a := h1 0
  have b := h2 0
  simp only [Finset.mem_insert, Finset.mem_singleton] at a b
  omega

theorem OMA.e8_even : ((Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)).filter fun v => ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8) =
    ((Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 8).filter fun v => ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8 := by
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro v _
  constructor
  · intro h
    exact ⟨h.2.2, h⟩
  · intro h
    exact h.2

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_296411.main := by
  rw [OMA.e8_roots_eq, Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter OMA.e8_disj),
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.disjoint_filter_filter OMA.e8_disj)),
    OMA.e8_even]
  refine ⟨?_, ?_⟩
  · have h1 : (((Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 8).filter fun v => ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8).card = 112 := by
      decide +kernel
    have h2 : ((Fintype.piFinset fun _ : Fin 8 => ({-1, 1} : Finset ℤ)).filter fun v => ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8).card = 128 := by
      decide +kernel
    rw [h1, h2]
  · decide +kernel
