import OMAStatements.S_mo_180010

-- Problem: mo-180010 (Jacobian rank and dimension of the torus part)
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- The statement as formalized is false: take n = m = 1 and the single generator (x - 1)^2.
-- The ideal is not radical, its radical is the maximal ideal of the point 1, the torus part
-- is that point (dimension 0), but the Jacobian of the generator vanishes there (1 - 0 = 1).

open MvPolynomial OMA.S_mo_180010

theorem OMAAux180010_zero (x : Fin 1 → ℂ)
    (hx : x ∈ zeroLocus ℂ (Ideal.span (Set.range
      (fun _ : Fin 1 => ((X 0 - 1) * (X 0 - 1) : MvPolynomial (Fin 1) ℂ))))) :
    x = fun _ => 1 := by
  rw [mem_zeroLocus_iff] at hx
  have h := hx _ (Ideal.subset_span ⟨0, rfl⟩)
  simp only [map_mul, map_sub, aeval_X, map_one, mul_self_eq_zero, sub_eq_zero] at h
  funext j
  rw [Subsingleton.elim j 0]
  exact h

theorem OMAAux180010_mem :
    (fun _ => 1 : Fin 1 → ℂ) ∈ zeroLocus ℂ (Ideal.span (Set.range
      (fun _ : Fin 1 => ((X 0 - 1) * (X 0 - 1) : MvPolynomial (Fin 1) ℂ)))) := by
  rw [mem_zeroLocus_iff]
  intro q hq
  have hle : Ideal.span (Set.range
      (fun _ : Fin 1 => ((X 0 - 1) * (X 0 - 1) : MvPolynomial (Fin 1) ℂ)))
      ≤ RingHom.ker (aeval (fun _ : Fin 1 => (1 : ℂ)) : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  exact RingHom.mem_ker.mp (hle hq)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180010.main) := by
  intro h
  have hZ : zeroLocus ℂ (Ideal.span (Set.range
      (fun _ : Fin 1 => ((X 0 - 1) * (X 0 - 1) : MvPolynomial (Fin 1) ℂ)))) =
      {fun _ => 1} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_singleton_iff.mpr (OMAAux180010_zero x hx)
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact OMAAux180010_mem
  have hT : torusPart (Ideal.span (Set.range
      (fun _ : Fin 1 => ((X 0 - 1) * (X 0 - 1) : MvPolynomial (Fin 1) ℂ)))) =
      {fun _ => 1} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ zeroLocus ℂ (Ideal.span (Set.range
          (fun _ : Fin 1 => ((X 0 - 1) * (X 0 - 1) : MvPolynomial (Fin 1) ℂ)))) ∧
          ∀ j, x j ≠ 0 := hx
      exact Set.mem_singleton_iff.mpr (OMAAux180010_zero x hx'.1)
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have h2 : ∀ j : Fin 1, (fun _ => (1 : ℂ) : Fin 1 → ℂ) j ≠ 0 := fun _ => one_ne_zero
      exact And.intro OMAAux180010_mem h2
  obtain ⟨p, hp, hdim⟩ := h 1 1 (fun _ => (X 0 - 1) * (X 0 - 1)) _ rfl
    (by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hZ]
      infer_instance)
    (by
      rw [hT]
      exact Set.singleton_nonempty _)
  rw [hT] at hp hdim
  have hp' : p = fun _ => 1 := hp
  subst hp'
  have hJ : jacobian (fun _ : Fin 1 => ((X 0 - 1) * (X 0 - 1) : MvPolynomial (Fin 1) ℂ))
      (fun _ => 1) = 0 := by
    ext i j
    simp [jacobian, pderiv_mul]
  rw [hJ, Matrix.rank_zero] at hdim
  have hfield : IsField (MvPolynomial (Fin 1) ℂ ⧸
      vanishingIdeal ℂ ({fun _ => 1} : Set (Fin 1 → ℂ))) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance
  rw [ringKrullDim_eq_zero_of_isField hfield] at hdim
  exact absurd hdim (by simp)
