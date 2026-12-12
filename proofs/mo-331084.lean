import OMAStatements.S_mo_331084
open OMA.S_mo_331084
theorem OMA.solution : type_of% @OMA.S_mo_331084.main := by
  have hsq : ∀ x ∈ jCoset, x ^ 2 ≠ 1 := by
    rintro x ⟨h0, h1, _⟩ hx
    have := congrArg (fun q : Quaternion ℝ => q.re) hx
    simp [sq, h0, h1, show (1 : Quaternion ℝ).re = 1 from rfl] at this
    linarith [sq_nonneg x.imJ, sq_nonneg x.imK]
  refine ⟨⟨rfl, rfl, Or.inl one_ne_zero⟩, ?_, hsq, ?_⟩
  · ext <;> simp [sq]
  · rintro ⟨s, hs⟩
    apply hsq _ hs
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    have : (s (Multiplicative.ofAdd 1)) ^ 2 = 1 := by rw [← map_pow, h2, map_one]
    simpa using congrArg Units.val this
