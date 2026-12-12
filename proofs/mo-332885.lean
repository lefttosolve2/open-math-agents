import OMAStatements.S_mo_332885

open OMA.S_mo_332885


theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · refine ⟨⟨1, 1⟩, rfl, ?_⟩
    norm_num [Zsqrtd.norm]
  · intro z h
    have hcast : (z.re : ZMod 3) ^ 2 = -1 := by
      have hc := congrArg (fun n : ℤ => (n : ZMod 3)) h
      simp [Zsqrtd.norm] at hc
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3] at hc
      simpa [pow_two] using hc
    have hsq : ∀ x : ZMod 3, x ^ 2 ≠ -1 := by decide
    exact hsq z.re hcast
