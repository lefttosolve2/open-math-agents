import OMAStatements.S_mo_379955

open BoundedContinuousFunction
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_379955.main := by
  let G := ℕ →ᵇ ℝ
  let L (n : ℕ) : G →L[ℝ] ℝ :=
    ({ toFun := fun g => g n
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : G →ₗ[ℝ] ℝ).mkContinuous 1
      (fun g => by
        change ‖g n‖ ≤ 1 * ‖g‖
        rw [one_mul]
        exact norm_coe_le_norm g n)
  let a (t : ℝ) (n : ℕ) : ℝ := Real.sin ((n : ℝ) * t)
  refine ⟨G, inferInstance, inferInstance, inferInstance, L, a, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · funext n
    simp [a]
  · intro t
    refine ⟨ofNormedAddCommGroupDiscrete (a t) 1 (fun n => ?_), fun _ => rfl⟩
    simpa only [a, Real.norm_eq_abs] using Real.abs_sin_le_one ((n : ℝ) * t)
  · rintro ⟨v, hv⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
    have hd : HasDerivAt (fun t : ℝ => a t n) (n : ℝ) 0 := by
      simpa [a, Function.comp_def] using
        (Real.hasDerivAt_sin ((n : ℝ) * 0)).comp 0 (hasDerivAt_const_mul (n : ℝ))
    have hnv : (n : ℝ) = v n := hd.deriv.symm.trans (hv n)
    exact (not_le_of_gt hn) (hnv.le.trans (apply_le_norm v n))
