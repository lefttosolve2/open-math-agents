import OMAStatements.S_mo_350082
import Mathlib

/-!
By induction, candidates n k is exactly the set of lists of length k. A tour l has
(s :: l) without duplicates in Fin n, so its length is below n, hence l is enumerated.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target
  have hc : ∀ k (l : List (Fin n)), l ∈ OMA.S_mo_350082.candidates n k ↔ l.length = k := by
    intro k
    induction k with
    | zero =>
      intro l
      simp only [OMA.S_mo_350082.candidates, List.mem_singleton, List.length_eq_zero_iff]
    | succ k ih =>
      intro l
      simp only [OMA.S_mo_350082.candidates, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and, ih]
      constructor
      · rintro ⟨m, hm, b, rfl⟩
        rw [List.length_cons, hm]
      · intro hl
        cases l with
        | nil => exact absurd hl (Nat.succ_ne_zero k).symm
        | cons a t => exact ⟨t, Nat.succ_injective hl, a, rfl⟩
  intro tours l
  simp only [tours, List.mem_filter, List.mem_flatMap, List.mem_range, hc, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨l.length, ?_, rfl⟩, h⟩
    have := h.2.1.length_le_card
    rw [Fintype.card_fin, List.length_cons] at this
    omega
