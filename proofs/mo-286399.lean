import OMAStatements.S_mo_286399

open Filter Matrix Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  dsimp only
  let Rz := fun t : ℝ => !![Real.cos t, -Real.sin t, 0;
    Real.sin t, Real.cos t, 0; 0, 0, 1]
  let Ry := fun t : ℝ => !![Real.cos t, 0, Real.sin t;
    0, 1, 0; -Real.sin t, 0, Real.cos t]
  let E := fun a : ℝ × ℝ × ℝ => Rz a.1 * Ry a.2.1 * Rz a.2.2
  let SO := specialOrthogonalGroup (Fin 3) ℝ
  change (∀ a, E a ∈ SO) ∧ ∃ f : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
    Continuous f ∧ (∀ R ∈ SO, 0 ≤ f R) ∧ IsLocalMin (f ∘ E) 0 ∧
      ¬ IsLocalMinOn f (SO : Set _) 1
  have hRz (t : ℝ) : Rz t ∈ SO := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Rz, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hRy (t : ℝ) : Ry t ∈ SO := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Ry, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Ry, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hE (a : ℝ × ℝ × ℝ) : E a ∈ SO :=
    SO.mul_mem (SO.mul_mem (hRz a.1) (hRy a.2.1)) (hRz a.2.2)
  let f : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
    fun R => Real.exp (R 0 2 ^ 2 - R 1 2 ^ 2)
  have hformula (a : ℝ × ℝ × ℝ) :
      f (E a) = Real.exp ((Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2) * Real.sin a.2.1 ^ 2) := by
    simp [f, E, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_three]
    ring_nf
  have hzero : f (E 0) = 1 := by simp [hformula]
  have hone : f 1 = 1 := by
    norm_num [f, Matrix.one_apply, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]
  refine ⟨hE, f, by unfold f; fun_prop, fun R _ => (Real.exp_pos _).le, ?_, ?_⟩
  · change ∀ᶠ a : ℝ × ℝ × ℝ in 𝓝 0, f (E 0) ≤ f (E a)
    rw [hzero]
    have hcont : Continuous (fun a : ℝ × ℝ × ℝ =>
        Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2) := by fun_prop
    have hn : ∀ᶠ a : ℝ × ℝ × ℝ in 𝓝 0, 0 < Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 :=
      (isOpen_lt continuous_const hcont).mem_nhds (by norm_num)
    filter_upwards [hn] with a ha
    rw [hformula]
    exact Real.one_le_exp_iff.mpr (mul_nonneg ha.le (sq_nonneg _))
  · intro h
    let P : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t => E (Real.pi / 2, t, -(Real.pi / 2))
    have hP0 : P 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [P, E, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
          Real.sin_neg, Real.cos_neg]
    have hPcont : Continuous P := by
      dsimp [P, E]
      apply Continuous.mul
      · exact continuous_const.mul (by fun_prop)
      · exact continuous_const
    have hPlim : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝[(SO : Set _)] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun t => hE _⟩
      rw [← hP0]
      exact hPcont.continuousAt.continuousWithinAt
    have hh : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ f (P t) := by
      rw [← hone]
      exact hPlim.eventually h
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < Real.pi :=
      nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)
    have H : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [hh, hnear, eventually_mem_nhdsWithin] with t ht htπ ht0
      have hpos := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
      simp [P, hformula] at ht
      nlinarith
    exact H.exists.choose_spec
