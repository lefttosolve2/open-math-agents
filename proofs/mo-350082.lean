import OMAStatements.S_mo_350082

namespace OMA.P_mo_350082

open OMA.S_mo_350082

private lemma mem_candidates_iff (n : ℕ) :
    ∀ (k : ℕ) (l : List (Fin n)), l ∈ candidates n k ↔ l.length = k
  | 0, l => by
    simp [candidates]
  | k + 1, l => by
    simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨t, ht, x, rfl⟩
      rw [List.length_cons, (mem_candidates_iff n k t).mp ht]
    · intro hlen
      cases l with
      | nil => simp at hlen
      | cons x t =>
        exact ⟨t, (mem_candidates_iff n k t).mpr (by simpa using hlen), x, rfl⟩

theorem solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target tours l
  simp only [tours, List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro ht
    refine ⟨⟨l.length, ?_, (mem_candidates_iff n l.length l).mpr rfl⟩, ht⟩
    have hnodup : (s :: l).Nodup := ht.2.1
    have hcard : (s :: l).length ≤ Fintype.card (Fin n) := hnodup.length_le_card
    simp only [List.length_cons, Fintype.card_fin] at hcard
    omega

end OMA.P_mo_350082

theorem OMA.solution : type_of% @OMA.S_mo_350082.main :=
  OMA.P_mo_350082.solution
