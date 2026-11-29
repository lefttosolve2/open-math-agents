import OMAStatements.S_mo_408552

open MeasureTheory intervalIntegral OMA.S_mo_408552

theorem OMA.solution : type_of% @OMA.S_mo_408552.main := by
  intro γ T N κ r r' hγ hN hr hκ hor F
  have hJac (s t : ℝ) :
      cross (deriv (fun u => F u t) s) (deriv (F s) t) = (1 - t) * r s := by
    have hd₁ : deriv (fun u => F u t) s =
        T s + ((t * r s) • ((-κ s) • T s) + (t * r' s) • N s) :=
      ((hγ s).add (((hr s).const_mul t).smul (hN s))).deriv
    have hd₂ : deriv (F s) t = r s • N s := by
      have hd : HasDerivAt (F s) (r s • N s) t := by
        simpa only [F, id_eq, one_mul] using
          (((hasDerivAt_id t).mul_const (r s)).smul_const (N s)).const_add (γ s)
      exact hd.deriv
    rw [hd₁, hd₂]
    calc
      _ = (1 - t * (r s * κ s)) * r s * cross (T s) (N s) := by
        simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      _ = _ := by rw [hκ, hor, mul_one, mul_one]
  refine ⟨hJac, fun a b => ?_⟩
  simp_rw [hJac, intervalIntegral.integral_mul_const]
  have hhalf : (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
    have he := intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
      (μ := volume) (a := (0 : ℝ)) (b := 1) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _)
    rw [he, intervalIntegral.integral_const, integral_id]
    norm_num
  simp_rw [hhalf, intervalIntegral.integral_const_mul]
