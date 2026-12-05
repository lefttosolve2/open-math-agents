import OMAStatements.S_mo_208168

namespace OMA.P_mo_208168

theorem solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  refine ⟨fun q t => if q = 0 then t else 0, fun _ p t => h p t, ?_, fun _ p => hh p, ?_⟩
  · intro q
    by_cases hq : q = 0
    · simp only [hq, ↓reduceIte]
      exact LipschitzWith.id
    · simp only [hq, ↓reduceIte]
      exact (LipschitzWith.const (0 : ℝ)).weaken (by positivity)
  · intro x
    rw [Finset.sum_eq_single (0 : Fin (2 * n + 1))]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h0
      exact absurd (Finset.mem_univ _) h0

end OMA.P_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main :=
  OMA.P_mo_208168.solution
