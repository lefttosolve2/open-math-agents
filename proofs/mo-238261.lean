import OMAStatements.S_mo_238261

open OMA.S_mo_238261

theorem OMA.solution : type_of% @OMA.S_mo_238261.main := by
  refine ⟨?_, ?_⟩
  · intro X H _ _ _ ι hRKHS T hT M hM
    rcases hT with ⟨φ, hφ⟩
    rcases hM with ⟨ψ, hψ⟩
    apply ContinuousLinearMap.ext
    intro h
    apply hRKHS.injective
    change ι (M (T h)) = ι (T (M h))
    rw [hψ (T h), hφ h, hφ (M h), hψ h]
    funext x
    change ψ x * (φ x * ι h x) = φ x * (ψ x * ι h x)
    ring
  · intro hall
    let H := EuclideanSpace ℂ (Fin 2)
    let ι : H →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun v => ![v 0, v 1, v 0 + v 1]
        map_add' := fun u v => by
          funext i
          fin_cases i
          · rfl
          · rfl
          · change (u 0 + v 0) + (u 1 + v 1) = (u 0 + u 1) + (v 0 + v 1)
            ring
        map_smul' := fun c v => by
          funext i
          fin_cases i
          · rfl
          · rfl
          · change c * v 0 + c * v 1 = c * (v 0 + v 1)
            ring }
    have hRKHS : IsRKHS (Fin 3) H ι :=
      { injective := by
          intro u v huv
          apply PiLp.ext
          intro i
          fin_cases i
          · exact congr_fun huv 0
          · exact congr_fun huv 1
        eval_continuous := by
          intro i
          fin_cases i
          · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0
          · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).add
              (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1) }
    let e₀ : H := WithLp.toLp 2 ![1, 0]
    let e₁ : H := WithLp.toLp 2 ![0, 1]
    have hscalar : ∀ M ∈ Mult (Fin 3) H ι, ∃ c : ℂ, ∀ v : H, M v = c • v := by
      rintro M ⟨φ, hφ⟩
      have hrel : ∀ v : H, φ 2 * (v 0 + v 1) = φ 0 * v 0 + φ 1 * v 1 := fun v => by
        have h0 : (M v) 0 = φ 0 * v 0 := congr_fun (hφ v) 0
        have h1 : (M v) 1 = φ 1 * v 1 := congr_fun (hφ v) 1
        have h2 : (M v) 0 + (M v) 1 = φ 2 * (v 0 + v 1) := congr_fun (hφ v) 2
        rw [← h2, h0, h1]
      have h02 : φ 0 = φ 2 := by
        have h := hrel e₀
        change φ 2 * (1 + 0) = φ 0 * 1 + φ 1 * 0 at h
        simpa only [add_zero, mul_one, mul_zero] using h.symm
      have h12 : φ 1 = φ 2 := by
        have h := hrel e₁
        change φ 2 * (0 + 1) = φ 0 * 0 + φ 1 * 1 at h
        simpa only [zero_add, mul_zero, mul_one] using h.symm
      refine ⟨φ 2, fun v => ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · have h0 : (M v) 0 = φ 0 * v 0 := congr_fun (hφ v) 0
        change (M v) 0 = (φ 2 • v) 0
        rw [h0, h02, PiLp.smul_apply, smul_eq_mul]
      · have h1 : (M v) 1 = φ 1 * v 1 := congr_fun (hφ v) 1
        change (M v) 1 = (φ 2 • v) 1
        rw [h1, h12, PiLp.smul_apply, smul_eq_mul]
    let S : H →L[ℂ] H :=
      { toFun := fun v => WithLp.toLp 2 ![v 0, 0]
        map_add' := fun u v => by
          apply PiLp.ext
          intro i
          fin_cases i
          · rfl
          · change (0 : ℂ) = 0 + 0
            ring
        map_smul' := fun c v => by
          apply PiLp.ext
          intro i
          fin_cases i
          · rfl
          · change (0 : ℂ) = c * 0
            ring
        cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
          (continuous_pi fun i => by
            fin_cases i
            · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0
            · exact continuous_const) }
    have hScent : S ∈ Set.centralizer (Mult (Fin 3) H ι) := by
      intro M hM
      obtain ⟨c, hc⟩ := hscalar M hM
      apply ContinuousLinearMap.ext
      intro v
      change M (S v) = S (M v)
      rw [hc (S v), hc v, map_smul]
    have hSmult : S ∈ Mult (Fin 3) H ι := by
      rw [← hall (Fin 3) H ι hRKHS]
      exact hScent
    obtain ⟨c, hc⟩ := hscalar S hSmult
    have h0 : (1 : ℂ) = c := by
      have h := congr_arg (fun v : H => v 0) (hc e₀)
      change (1 : ℂ) = c * 1 at h
      simpa only [mul_one] using h
    have h1 : (0 : ℂ) = c := by
      have h := congr_arg (fun v : H => v 1) (hc e₁)
      change (0 : ℂ) = c * 1 at h
      simpa only [mul_one] using h
    exact one_ne_zero (h0.trans h1.symm)
