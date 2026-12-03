import OMAStatements.S_mo_425670

open OMA.S_mo_425670 in
theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  intro k m A B
  have key : ∀ (C : Matrix (Fin m) (Fin k) ℝ) (x : Fin k → ℝ),
      (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) C).mulVecLin x = Sum.elim x (Matrix.mulVec C x) := by
    intro C x
    rw [Matrix.mulVecLin_apply, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  constructor
  · unfold colSpace
    rw [LinearMap.finrank_range_of_inj]
    · simp
    · intro x y hxy
      rw [key, key] at hxy
      funext i
      simpa using congrFun hxy (Sum.inl i)
  · intro h
    ext i j
    have hv : (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin (Pi.single j 1) ∈
        colSpace B := by
      rw [← h]
      exact LinearMap.mem_range_self _ _
    obtain ⟨x, hx⟩ := hv
    rw [key, key] at hx
    have hx1 : x = Pi.single j 1 := funext fun l => by simpa using congrFun hx (Sum.inl l)
    subst hx1
    have := congrFun hx (Sum.inr i)
    simp [Matrix.mulVec_single_one] at this
    exact this.symm
