import OMAStatements.S_mo_478461

open CategoryTheory SimplexCategory Simplicial OMA.S_mo_478461

/-- All four arrows of the commuting square are constant at vertex zero of
`[1]`. All four epi/mono images and the center in the source figure are `[0]`.
The equal degrees therefore do not force the top dotted quotient to be an
identity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro h
  let e : ⦋1⦌ ⟶ ⦋0⦌ := σ (0 : Fin 1)
  let i : ⦋0⦌ ⟶ ⦋1⦌ := δ (1 : Fin 2)
  let c : ⦋1⦌ ⟶ ⦋1⦌ := e ≫ i
  have hc := (h ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋1⦌ c c c c rfl).mp rfl
  have he : Epi e := by dsimp [e]; infer_instance
  haveI : IsIso e := hc.2.1 ⦋0⦌ e i i he rfl rfl
  have hbad : 1 = 0 := SimplexCategory.eq_of_isIso e
  exact Nat.one_ne_zero hbad
