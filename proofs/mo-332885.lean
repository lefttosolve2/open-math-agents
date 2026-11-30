import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, by decide⟩, ?_⟩
  intro z hz
  have h := congrArg (fun a : ℤ => (a : ZMod 3)) hz
  simp only [Zsqrtd.norm, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one] at h
  have hthree : (3 : ZMod 3) = 0 := by decide
  rw [hthree, zero_mul, zero_mul, sub_zero] at h
  have hs : ∀ a : ZMod 3, a * a ≠ -1 := by decide
  exact hs _ h
