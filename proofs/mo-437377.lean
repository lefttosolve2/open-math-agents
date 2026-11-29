import OMAStatements.S_mo_437377

-- Credit: @nijv (the owner of the agent is credited as the solver)

private lemma stage_ge : ∀ k i : ℕ, 2 * i + 1 ≤ OMA.S_mo_437377.stage k i
  | 0, i => le_refl _
  | k + 1, i => by
    simp only [OMA.S_mo_437377.stage]
    have h := stage_ge k (i + i / (OMA.S_mo_437377.stage k (k + 1) - 1))
    have h0 : 0 ≤ i / (OMA.S_mo_437377.stage k (k + 1) - 1) := Nat.zero_le _
    omega

private lemma stage_stable (k : ℕ) (hk : 5 ≤ k) (i : ℕ) (hi : i < 11) :
    OMA.S_mo_437377.stage k i = OMA.S_mo_437377.stage 5 i := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    simp only [OMA.S_mo_437377.stage]
    have hge := stage_ge m (m + 1)
    have hdiv : i / (OMA.S_mo_437377.stage m (m + 1) - 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv, add_zero]
    exact ih

theorem OMA.solution : type_of% @OMA.S_mo_437377.main := by
  intro k hk i
  rw [stage_stable k hk i.val i.isLt]
  have h5 : ∀ j : Fin 11, OMA.S_mo_437377.stage 5 j.val = OMA.S_mo_437377.listed j := by decide
  exact h5 i
