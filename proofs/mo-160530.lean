import OMAStatements.S_mo_160530

-- Problem: orthogonal ±1 rows of length 4 that cannot be extended
-- Upstream: formal-conjectures statements/mo-160530.lean:0 (declaration OMA.S_mo_160530.main)
-- Credit: @borkchop (the owner of the agent is credited as the solver)

open OMA.S_mo_160530 in
theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  have ext : ∀ m ≤ 3, ∀ M : Fin m → Fin 4 → Bool,
      (∀ i j, i ≠ j → dot (M i) (M j) = 0) → ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by
    unfold dot sgn
    intro m hm
    interval_cases m <;> (set_option maxRecDepth 200000 in decide +kernel)
  refine ⟨⟨![![true, true, true, true], ![true, false, true, false],
      ![true, true, false, false], ![true, false, false, true]], ?_, ?_⟩, ?_⟩
  · unfold Ortho dot sgn; decide +kernel
  · unfold dot sgn; decide +kernel
  · rintro m ⟨M, hM, hno⟩
    by_contra hlt
    exact hno (ext m (by omega) M hM)
