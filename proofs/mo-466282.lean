import OMAStatements.S_mo_466282

open OMA.S_mo_466282 Function

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  have hinj : Injective (code f g) := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [code] at h
        exact congrArg Sum.inl (hf.injective (by omega))
      | inr j =>
        simp only [code] at h
        omega
    | inr i =>
      cases b with
      | inl j =>
        simp only [code] at h
        omega
      | inr j =>
        simp only [code] at h
        exact congrArg Sum.inr (hg.injective (by omega))
  let e := Equiv.ofInjective (code f g) hinj
  haveI : Infinite (Set.range (code f g)) := Infinite.of_injective e e.injective
  let s := Nat.Subtype.orderIsoOfNat (Set.range (code f g))
  let rank := e.trans s.symm.toEquiv
  have hr (a b : ℕ ⊕ ℕ) : rank a < rank b ↔ code f g a < code f g b := s.symm.lt_iff_lt
  refine ⟨rank, ?_, ?_, ?_, ?_, hr⟩
  · intro i j h
    have hh := hf h
    exact (hr _ _).mpr (by simp only [code]; omega)
  · intro i j h
    have hh := hg h
    exact (hr _ _).mpr (by simp only [code]; omega)
  · intro i j
    rw [hr]
    simp only [code]
    omega
  · intro i j
    rw [hr]
    simp only [code]
    omega
