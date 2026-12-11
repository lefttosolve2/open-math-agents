import OMAStatements.S_mo_412231
open OMA.S_mo_412231
open scoped MatrixGroups
theorem field_countable_of_works
    {G K : Type} [Group G] [Countable G] [Field K]
    {n : ℕ} (hn : 0 < n) (rep : G →* GL (Fin n) K)
    (hw : Works G K n rep) : Countable K := by
  classical
  let i : Fin n := ⟨0, hn⟩
  have hs (u : Kˣ) : Matrix.GeneralLinearGroup.scalar (Fin n) u ∈ rep.range := by
    apply hw.2.1
    refine ⟨1, ?_⟩
    intro x
    rw [Matrix.GeneralLinearGroup.scalar_commute]
    simp [mul_assoc]
  let f : Option G → K :=
    fun x => x.elim 0 (fun y => (rep y : Matrix (Fin n) (Fin n) K) i i)
  have hf : Function.Surjective f := by
    intro a
    by_cases ha : a = 0
    · exact ⟨none, ha.symm⟩
    · obtain ⟨x, hx⟩ := hs (Units.mk0 a ha)
      refine ⟨some x, ?_⟩
      change (rep x : Matrix (Fin n) (Fin n) K) i i = a
      simpa using congrArg
        (fun M : GL (Fin n) K => (M : Matrix (Fin n) (Fin n) K) i i) hx
  exact hf.countable
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412231.main) := by
  intro h
  letI : Countable (Surface 2) := (PresentedGroup.mk_surjective _).countable
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨n, hn, hrep⟩ := h 2 (le_refl 2)
  rcases hrep with ⟨rep, hw⟩ | ⟨rep, hw⟩ <;> exact not_countable (field_countable_of_works hn rep hw)
