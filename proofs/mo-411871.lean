import OMAStatements.S_mo_411871
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
  refine fun n _ f _ ↦ ⟨fun h L c a b hab ↦ ?_, fun h P hp a b hab A hA ↦ ?_⟩
  · let S := {x | L x < c}; let T := {x | c ≤ L x}
    refine h {S, T} ⟨fun U hU ↦ ?_, fun x ↦ ?_⟩ a b hab S (by simp)
    · rcases mem_insert.1 hU with rfl | hU
      exacts [.lt L c, mem_singleton.1 hU ▸ .ge L c]
    · by_cases hx : L x < c <;>
      refine ⟨if L x < c then S else T, by simp [S, T, *]; try linarith, ?_⟩ <;>
      rintro B ⟨hB, hxB⟩ <;>
      rcases show B = S ∨ B = T by simpa using hB with rfl | rfl <;>
      simp_all [S, T] <;> try linarith
  · have hc := hp.1 A hA; clear hA; induction hc with
    | whole => exact ⟨∅, by simp⟩
    | lt L c => exact h L c a b hab
    | ge L c =>
      let ⟨D, d⟩ := h L c a b hab
      exact ⟨D, fun s t hs hst ht hu ↦ by simpa [not_lt] using (d s t hs hst ht hu).not⟩
    | meet _ _ i j =>
      let ⟨D, d⟩ := i; let ⟨F, e⟩ := j
      exact ⟨D ∪ F, fun s t hs hst ht hu ↦
        (d s t hs hst ht fun u h ↦ hu u (by simp [h])).and
        (e s t hs hst ht fun u h ↦ hu u (by simp [h]))⟩
