import OMAStatements.S_mo_348733

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def checkStops : ℕ → ℕ → Bool
  | 0, _ => false
  | 1, 0 => true
  | 1, _ + 1 => false
  | _ + 2, 0 => false
  | m + 2, k + 1 => checkStops (OMA.S_mo_348733.step (m + 2)) k

private theorem checkStops_sound : ∀ s n, checkStops n s = true →
    (OMA.S_mo_348733.step^[s]) n = 1 ∧
      ∀ j : Fin s, (OMA.S_mo_348733.step^[j.val]) n ≠ 1 := by
  intro s
  induction s with
  | zero =>
    intro n h
    match n with
    | 0 => simp [checkStops] at h
    | 1 => exact ⟨rfl, fun j => Fin.elim0 j⟩
    | m + 2 => simp [checkStops] at h
  | succ k ih =>
    intro n h
    match n with
    | 0 => simp [checkStops] at h
    | 1 => simp [checkStops] at h
    | m + 2 =>
      simp only [checkStops] at h
      obtain ⟨h1, h2⟩ := ih (OMA.S_mo_348733.step (m + 2)) h
      refine ⟨by simpa [Function.iterate_succ_apply] using h1, fun j => ?_⟩
      cases j with
      | mk jv hj =>
        cases jv with
        | zero => simp
        | succ jv' =>
          simpa [Function.iterate_succ_apply] using h2 ⟨jv', Nat.lt_of_succ_lt_succ hj⟩

private theorem checkStops_all :
    ∀ i : Fin 30, checkStops (2 ^ (i.val + 1) + 1) (OMA.S_mo_348733.listed i) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_348733.main :=
  fun i => checkStops_sound (OMA.S_mo_348733.listed i) (2 ^ (i.val + 1) + 1) (checkStops_all i)
