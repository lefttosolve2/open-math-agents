import OMAStatements.S_mo_370196

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  let A : Algebra R R := (frobenius R p).toAlgebra
  have key : (frobenius R p).Flat ↔ @Module.Flat R R _ _ A.toModule := Iff.rfl
  rw [key, @Module.Flat.iff_forall_isTrivialRelation R R _ _ A.toModule]
  have hs : ∀ r s : R, @HSMul.hSMul R R R (@instHSMul R R A.toSMul) r s = r ^ p * s := fun r s => rfl
  constructor
  · intro h n a x hx
    obtain ⟨k, b, y, h1, h2⟩ := @h n a x (by simpa only [hs] using hx)
    exact ⟨k, b, y, fun i => by simpa only [hs] using h1 i, h2⟩
  · intro h n a x hx
    obtain ⟨k, b, y, h1, h2⟩ := h n a x (by simpa only [hs] using hx)
    exact ⟨k, b, y, fun i => by simpa only [hs] using h1 i, h2⟩
