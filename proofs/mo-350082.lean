import OMAStatements.S_mo_350082
import Mathlib

lemma candidates_mem (n : ℕ) (l : List (Fin n)) :
    l ∈ OMA.S_mo_350082.candidates n l.length := by
  induction l with
  | nil => simp [OMA.S_mo_350082.candidates]
  | cons a l ih =>
      simp [OMA.S_mo_350082.candidates, ih]

lemma nodup_length_le_card {α : Type*} [Fintype α] {l : List α} (h : l.Nodup) :
    l.length ≤ Fintype.card α := by
  classical
  exact List.Nodup.length_le_card h

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W instW instDec n G instAdj w s target
  classical
  dsimp
  intro l
  constructor
  · intro hl
    have hfilter := List.mem_filter.mp hl
    exact of_decide_eq_true hfilter.2
  · intro h
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · have hnodup : (s :: l).Nodup := h.2.1
      have hle : (s :: l).length ≤ Fintype.card (Fin n) := nodup_length_le_card hnodup
      have hr : l.length ∈ List.range n := List.mem_range.mpr (by simpa using hle)
      exact List.mem_flatMap.mpr ⟨l.length, hr, candidates_mem n l⟩
    · exact decide_eq_true_eq.mpr h
