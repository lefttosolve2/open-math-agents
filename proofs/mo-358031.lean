import OMAStatements.S_mo_358031

open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro hmain
  let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x => -x
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_neg
  have hφ_inv : Function.LeftInverse φ φ := fun x => neg_neg x
  have hφ_rinv : Function.RightInverse φ φ := fun x => neg_neg x
  have hφ0 : φ 0 = 0 := neg_zero
  let x₀ : Fin 1 → ℝ := fun _ => 1
  obtain ⟨f, _, ⟨n, a, b, _, hf_eq⟩, happrox⟩ :=
    hmain 1 φ φ hφ_smooth hφ_smooth hφ_inv hφ_rinv hφ0 {x₀} isCompact_singleton 0 1 zero_lt_one
  have h0 := happrox x₀ (Set.mem_singleton x₀) 0 (le_refl 0)
  -- At j = 0, ‖iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 φ x₀‖ = ‖f x₀ - φ x₀‖
  have hnorm0 : ‖f x₀ - φ x₀‖ < 1 := by
    have hle : ‖(iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 φ x₀) Fin.elim0‖ ≤
        ‖iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 φ x₀‖ * ∏ i : Fin 0, ‖(Fin.elim0 i : Fin 1 → ℝ)‖ :=
      (iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 φ x₀).le_opNorm Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply] at hle
    exact lt_of_le_of_lt hle h0
  -- Compute f x₀ 0 = Real.exp c > 0 where c = (∑ i, b i x₀ • a i) 0 0
  let M : Matrix (Fin 1) (Fin 1) ℝ := ∑ i : Fin n, b i x₀ • a i
  let c : ℝ := M 0 0
  have hM_eq : M = Matrix.of (fun (_ _ : Fin 1) => c) := by
    ext i j
    fin_cases i; fin_cases j; rfl
  have hexp_entry : (NormedSpace.exp M) 0 0 = Real.exp c := by
    have hpow : ∀ k : ℕ, (M ^ k) 0 0 = c ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsum : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (M ^ k)) := by
      have hs : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * c ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
        (Real.summable_pow_div_factorial c).congr (fun k => by ring) |>.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
      refine hs.congr fun k => ?_
      ext i j; fin_cases i; fin_cases j
      simp [hpow k, smul_eq_mul]
    let eval00 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A => A 0 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := (continuous_apply 0).comp (continuous_apply 0) }
    change eval00 (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (M ^ k)) = _
    rw [eval00.map_tsum hsum]
    exact tsum_congr fun k => by
      change (k.factorial : ℝ)⁻¹ * (M ^ k) 0 0 = (k.factorial : ℝ)⁻¹ • c ^ k
      rw [hpow k, smul_eq_mul]
  have hfx₀ : f x₀ 0 = Real.exp c := by
    rw [hf_eq x₀]
    change (NormedSpace.exp M).mulVec x₀ 0 = Real.exp c
    simp [Matrix.mulVec, dotProduct, x₀, hexp_entry]
  have hφx₀ : φ x₀ 0 = -1 := by simp [φ, x₀]
  have hcoord : ‖f x₀ 0 - φ x₀ 0‖ ≤ ‖f x₀ - φ x₀‖ := norm_le_pi_norm (f x₀ - φ x₀) 0
  rw [hfx₀, hφx₀, sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by positivity)] at hcoord
  have hexp_pos : 0 < Real.exp c := Real.exp_pos c
  linarith
