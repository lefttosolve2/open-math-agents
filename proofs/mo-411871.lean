import OMAStatements.S_mo_411871
open OMA.S_mo_411871 Finset
theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
  classical
  refine fun n _ f _ => ⟨fun h L c a b hab => ?_, fun h P hp a b hab A hA => ?_⟩
  · let A := {x | L x < c}; let B := {x | c ≤ L x}
    refine h {A, B} ⟨fun S hS => ?_, fun x => ?_⟩ a b hab A (by simp)
    · rcases mem_insert.1 hS with rfl | hS <;> [exact .lt L c; exact mem_singleton.1 hS ▸ .ge L c]
    · by_cases hx : L x < c
      · refine ⟨A, ⟨by simp, hx⟩, ?_⟩; aesop (add safe (by linarith))
      · refine ⟨B, ⟨by simp, not_lt.1 hx⟩, ?_⟩; aesop (add safe (by linarith))
  · have hc := hp.1 A hA; clear hA; induction hc with
    | whole => exact ⟨∅, fun _ _ _ _ _ _ => .rfl⟩
    | lt L c => exact h L c a b hab
    | ge L c =>
      let ⟨D, d⟩ := h L c a b hab
      exact ⟨D, fun s t hs hst ht hu => not_lt.symm.trans ((d s t hs hst ht hu).not.trans not_lt)⟩
    | meet _ _ i j =>
      let ⟨D, d⟩ := i; let ⟨F, e⟩ := j
      exact ⟨D ∪ F, fun s t hs hst ht hu =>
        (d s t hs hst ht fun u h => hu u (mem_union_left F h)).and
        (e s t hs hst ht fun u h => hu u (mem_union_right D h))⟩
