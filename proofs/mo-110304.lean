import OMAStatements.S_mo_110304

open OMA.S_mo_110304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro claim
  let phase (s : ℝ) : ℝ := s / 2 + s ^ 2 / 4
  let κ (s : ℝ) : ℝ := 1 / 2 + s / 2
  let τ : ℝ → ℝ := fun _ => 0
  let T (s : ℝ) : V := ![Real.cos (phase s), Real.sin (phase s), 0]
  let N (s : ℝ) : V := ![-Real.sin (phase s), Real.cos (phase s), 0]
  let B : ℝ → V := fun _ => ![0, 0, 1]
  have phaseDeriv (s : ℝ) : HasDerivAt phase (κ s) s := by
    have derivative := ((hasDerivAt_id' s).div_const 2).fun_add
      (((hasDerivAt_id' s).fun_pow 2).div_const 4)
    apply derivative.congr_deriv
    dsimp [κ]
    ring
  have frenet : Frenet 1 T N B κ τ := by
    intro s hs
    have curvaturePos : 0 < κ s := by
      dsimp [κ]
      linarith [hs.1]
    refine ⟨curvaturePos, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [dot, T, Fin.sum_univ_three, pow_two] using Real.cos_sq_add_sin_sq (phase s)
    · simpa [dot, N, Fin.sum_univ_three, pow_two] using Real.sin_sq_add_cos_sq (phase s)
    · simp [dot, T, N, Fin.sum_univ_three]
      ring
    · ext i
      fin_cases i <;> simp [B, cross, T, N, ← pow_two, Real.cos_sq_add_sin_sq]
    · have cosDeriv := (Real.hasDerivAt_cos (phase s)).comp s (phaseDeriv s)
      have sinDeriv := (Real.hasDerivAt_sin (phase s)).comp s (phaseDeriv s)
      intro i
      fin_cases i
      · refine ⟨?_, ?_, ?_⟩
        · simpa [T, N, Function.comp_def, mul_comm] using cosDeriv
        · simpa [T, N, B, τ, Function.comp_def, neg_mul, mul_comm] using sinDeriv.fun_neg
        · simpa [B, τ] using hasDerivAt_const s (0 : ℝ)
      · refine ⟨?_, ?_, ?_⟩
        · simpa [T, N, Function.comp_def, mul_comm] using sinDeriv
        · simpa [T, N, B, τ, Function.comp_def, neg_mul, mul_comm] using cosDeriv
        · simpa [B, τ] using hasDerivAt_const s (0 : ℝ)
      · have constantZero := hasDerivAt_const s (0 : ℝ)
        have constantOne := hasDerivAt_const s (1 : ℝ)
        simpa [T, N, B, τ] using And.intro constantZero (And.intro constantZero constantOne)
  have curvatureMono : MonotoneOn κ (Set.Icc 0 1) := by
    intro s _ t _ h
    dsimp [κ]
    linarith
  have torsionMono : MonotoneOn τ (Set.Icc 0 1) := by
    intro s _ t _ _
    exact le_rfl
  have cosinePos (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < Real.cos (phase s) := by
    have squareLe : s ^ 2 ≤ s := by
      nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
    have phaseNonneg : 0 ≤ phase s := by
      dsimp [phase]
      linarith [hs.1, sq_nonneg s]
    have phaseLe : phase s ≤ 3 / 4 := by
      dsimp [phase]
      linarith [hs.2]
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have firstPos : 0 < chord 1 T 0 := by
    change 0 < ∫ s in (0 : ℝ)..1, Real.cos (phase s)
    apply intervalIntegral.integral_pos (by norm_num)
    · dsimp [phase]
      fun_prop
    · intro s hs
      exact (cosinePos s ⟨hs.1.le, hs.2⟩).le
    · exact ⟨0, by norm_num, cosinePos 0 (by norm_num)⟩
  have chordNonzero : chord 1 T ≠ 0 := by
    intro h
    have hzero : chord 1 T 0 = 0 := congrFun h 0
    exact (ne_of_gt firstPos) hzero
  have thirdZero : chord 1 T 2 = 0 := by
    change (∫ s in (0 : ℝ)..1, (0 : ℝ)) = 0
    simp
  have componentZero (s : ℝ) : |dot (B s) (chord 1 T)| = 0 := by
    simp [dot, B, Fin.sum_univ_three, thirdZero]
  have endpointEqual := (componentZero 0).trans (componentZero 1).symm
  have constant := (claim 1 T N B κ τ (by norm_num) frenet curvatureMono torsionMono
    chordNonzero).2 endpointEqual
  have curvatureEqual := (constant 1 (by norm_num)).1
  norm_num [κ] at curvatureEqual
