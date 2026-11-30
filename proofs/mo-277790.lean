import OMAStatements.S_mo_277790

-- Problem: Longest string with all unique substrings
-- Upstream: formal-conjectures statements/mo-277790.lean:0 (declaration OMA.S_mo_277790.main)
-- Credit: @bepolabs (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_277790

open OMA.S_mo_277790

/-- Among five windows of length two over a binary alphabet, two coincide. -/
lemma five_windows (a b c d e f : Fin 2) :
    ¬ [[a, b], [b, c], [c, d], [d, e], [e, f]].Nodup := by
  revert a b c d e f
  decide

/-- No binary string of length at least six has pairwise distinct windows of length two. -/
lemma long_not_unique (s : List (Fin 2)) (hs : 6 ≤ s.length) : ¬ UniqueWindows 2 s := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hs <;> try omega
  intro h
  unfold UniqueWindows windows at h
  have hl : (a :: b :: c :: d :: e :: f :: t).length + 1 - 2 = 5 + t.length := by
    simp only [List.length_cons]
    omega
  rw [hl, List.range_add, List.map_append] at h
  have h5 := (List.nodup_append.mp h).1
  apply five_windows a b c d e f
  simpa [List.range_succ] using h5

end OMA.P_mo_277790

theorem OMA.solution : type_of% @OMA.S_mo_277790.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_277790.long_not_unique⟩ <;>
    unfold OMA.S_mo_277790.UniqueWindows OMA.S_mo_277790.windows <;> decide
