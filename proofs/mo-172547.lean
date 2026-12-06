import OMAStatements.S_mo_172547

open OMA.S_mo_172547

/-- Proof that the constant function `1` on the unit circle is smooth periodic with `H¹` norm `1`
and zero gradient pairing against all smooth periodic test functions, refuting any `C > 0`
coercivity bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, hbound⟩
  let u : ℝ → ℝ := fun _ => 1
  have hu_sp : SmoothPeriodic u := ⟨contDiff_const, fun _ => rfl⟩
  have hu_h1 : h1 u = 1 := by
    have hderiv : ∀ x : ℝ, deriv u x = 0 := fun x => deriv_const x 1
    simp [h1, u, hderiv]
  have hz_sp : SmoothPeriodic (fun _ : ℝ => (0 : ℝ)) :=
    ⟨contDiff_const, fun _ => rfl⟩
  have hz_h1 : h1 (fun _ : ℝ => (0 : ℝ)) ≤ 1 := by
    have hderiv : ∀ x : ℝ, deriv (fun _ : ℝ => (0 : ℝ)) x = 0 := fun x => deriv_const x 0
    simp [h1, hderiv]
  have hset : {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
      a = |∫ x in (0 : ℝ)..1, deriv u x * deriv v x|} = {0} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, _, _, rfl⟩
      have hderiv : ∀ x : ℝ, deriv u x = 0 := fun x => deriv_const x 1
      simp [hderiv]
    · rintro rfl
      refine ⟨fun _ => 0, hz_sp, hz_h1, ?_⟩
      have hderiv : ∀ x : ℝ, deriv u x = 0 := fun x => deriv_const x 1
      simp [hderiv]
  have hdual : dualSize u = 0 := by
    rw [dualSize, hset, csSup_singleton]
  have hle := hbound u hu_sp
  rw [hu_h1, hdual] at hle
  linarith
