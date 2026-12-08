import OMAStatements.S_mo_266783

open MvPolynomial OMA.S_mo_266783

theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  classical
  have : Infinite K := inferInstance
  obtain ⟨ω, hω⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  obtain ⟨hω0, hω1⟩ := hω
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_eq_mul_self ω
  have hρ0 : ρ ≠ 0 := by rintro rfl; apply hω0; simpa using hρ
  have hρ1 : ρ ≠ 1 := by rintro rfl; apply hω1; simpa using hρ
  have hρ1' : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ1
  have hω1' : ω + 1 ≠ 0 := by
    intro h; apply hω1; linear_combination h - h2
  subst hρ
  have hqp : (ρ * ρ + 1) ≠ 0 := hω1'
  refine ⟨![1, 1], ![ρ * ρ, 1], X 0 + C (ρ * ρ), C ρ * (X 0 + C 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hω0]
  · intro h
    have := congrFun h 0
    simp at this
    exact hω1 this.symm
  · intro h
    have := congrArg (eval (fun _ => (0 : K))) h
    simp at this
    apply hρ1
    have : ρ * (ρ - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hρ0
    · exact sub_eq_zero.1 h
  · intro z
    simp
    linear_combination (-(z 0) * ρ * (ρ * ρ + 1) - ρ * ((z 0) ^ 2 + ρ * ρ) + 2 * (z 0) * (ρ * ρ)) * h2
  · intro z
    simp
    field_simp
    linear_combination (-(z 0) * ρ * (ρ * ρ + 1) - ρ * ((z 0) ^ 2 + ρ * ρ) + 2 * (z 0) * (ρ * ρ)) * h2
  · simp
    linear_combination (ρ * ρ) * h2
  · simp
    right
    linear_combination h2
  · simp
    intro h
    exact hqp (by linear_combination h)
  · simp
    exact ⟨hρ0, hqp⟩
