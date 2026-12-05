import OMAStatements.S_mo_368318

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_368318.main := by
  constructor
  · intro X _ μ w hw ⟨C, hC⟩ u v u₀ v₀ hu hv
    let H := Lp ℝ 2 μ
    have hbound (z : H) : ∀ᵐ x ∂μ, ‖w x * z x‖ ≤ C * ‖z x‖ := by
      filter_upwards [hC] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    let mem (z : H) : MemLp (fun x => w x * z x) 2 μ :=
      (Lp.memLp z).of_le_mul (hw.mul (Lp.aestronglyMeasurable z)) (hbound z)
    let T : H →ₗ[ℝ] H :=
      { toFun := fun z => (mem z).toLp _
        map_add' := by
          intro a b
          apply Lp.ext
          filter_upwards [(mem (a+b)).coeFn_toLp, (mem a).coeFn_toLp, (mem b).coeFn_toLp,
            Lp.coeFn_add a b, Lp.coeFn_add ((mem a).toLp _) ((mem b).toLp _)]
          intro x h₁ h₂ h₃ h₄ h₅
          simp only [Pi.add_apply] at h₄ h₅
          rw [h₁, h₅, h₂, h₃, h₄, mul_add]
        map_smul' := by
          intro r a
          apply Lp.ext
          filter_upwards [(mem (r • a)).coeFn_toLp, (mem a).coeFn_toLp,
            Lp.coeFn_smul r a, Lp.coeFn_smul r ((mem a).toLp _)]
          intro x h₁ h₂ h₃ h₄
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h₃ h₄ ⊢
          rw [h₁, h₄, h₂, h₃]
          ring }
    let L : H →L[ℝ] H := T.mkContinuous C fun a =>
      Lp.norm_le_mul_norm_of_ae_le_mul (by
        filter_upwards [(mem a).coeFn_toLp, hbound a] with x hx hle
        change ‖((mem a).toLp _) x‖ ≤ C * ‖a x‖
        rw [hx]
        exact hle)
    have hintegral (a b : H) : ⟪a,L b⟫_ℝ = ∫ x, a x * w x * b x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(mem b).coeFn_toLp] with x hx
      change inner ℝ (a x) (((mem b).toLp _) x) = _
      rw [hx, Real.inner_apply]
      ring
    simpa only [hintegral, Function.comp_def] using hv.inner (𝕜 := ℝ) ((L.continuous.tendsto u₀).comp hu)
  · let g (x : ℝ) := Real.exp (-x^2)
    let g' (x : ℝ) := (-2 * x) * g x
    let u (n : ℕ) (x : ℝ) := Real.exp (-(n : ℝ) / 2) * g (x - n)
    let W (x : ℝ) := Real.exp x * (g x)^2
    have hg (x : ℝ) : HasDerivAt g (g' x) x := by
      dsimp [g, g']
      have h := ((hasDerivAt_id x).pow 2).neg.exp
      simpa only [id_eq, Pi.pow_apply, Pi.neg_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one, one_mul,
        mul_comm, mul_left_comm, mul_assoc, neg_mul, mul_neg] using h
    have hu' (n : ℕ) (x : ℝ) :
        deriv (u n) x = Real.exp (-(n : ℝ) / 2) * g' (x - n) := by
      have h := ((hg (x - n)).comp x ((hasDerivAt_id x).sub_const (n : ℝ))).const_mul
        (Real.exp (-(n : ℝ) / 2))
      simpa [u, Function.comp_def] using h.deriv
    have hscalar (n : ℕ) : (Real.exp (-(n : ℝ) / 2))^2 = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsq (x : ℝ) : (g x)^2 = Real.exp (-2 * x^2) := by
      dsimp [g]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hgs : Integrable (fun x : ℝ => (g x)^2) := by
      simp_rw [hsq]
      exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    have hg's : Integrable (fun x : ℝ => (g' x)^2) := by
      have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num)
        (s := 2) (by norm_num)).const_mul (4 : ℝ)
      refine h.congr (ae_of_all _ fun x => ?_)
      dsimp [g']
      rw [mul_pow, hsq, Real.rpow_two]
      ring
    have hW (x : ℝ) : W x = Real.exp (1 / 8) * Real.exp (-2 * (x - 1/4)^2) := by
      dsimp [W]
      rw [hsq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hWi : Integrable W := by
      change Integrable (fun x => W x)
      simp_rw [hW]
      exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).comp_sub_right
        (1 / 4)).const_mul _
    have hweighted (n : ℕ) (x : ℝ) : Real.exp x * (u n x)^2 = W (x - n) := by
      dsimp [u, W]
      rw [mul_pow, hscalar, ← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    have hWpos : 0 < ∫ x, W x := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (by dsimp [W, g]; fun_prop) hWi
      · intro x
        dsimp [W]
        positivity
      · dsimp [W, g]
        simp
    have hlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    refine ⟨u, fun n => ?_, fun n => ?_, ?_, ?_, ∫ x, W x, hWpos, fun n => ?_⟩
    · dsimp [u, g]
      fun_prop
    · refine ⟨?_, ?_, ?_⟩
      · simpa only [u, mul_pow] using (hgs.comp_sub_right (n : ℝ)).const_mul _
      · simp_rw [hu', mul_pow]
        exact (hg's.comp_sub_right (n : ℝ)).const_mul _
      · simpa only [hweighted] using hWi.comp_sub_right (n : ℝ)
    · have h (n : ℕ) : (∫ x, (u n x)^2) =
          Real.exp (-(n : ℝ)) * ∫ x, (g x)^2 := by
        simp only [u, mul_pow, hscalar, integral_const_mul]
        rw [integral_sub_right_eq_self (fun x : ℝ => (g x)^2)]
      simp_rw [h]
      simpa using hlim.mul_const (∫ x, (g x)^2)
    · have h (n : ℕ) : (∫ x, (deriv (u n) x)^2) =
          Real.exp (-(n : ℝ)) * ∫ x, (g' x)^2 := by
        simp only [hu', mul_pow, hscalar, integral_const_mul]
        rw [integral_sub_right_eq_self (fun x : ℝ => (g' x)^2)]
      simp_rw [h]
      simpa using hlim.mul_const (∫ x, (g' x)^2)
    · simp_rw [hweighted, integral_sub_right_eq_self]
      simp [Real.volume_Icc, MeasureTheory.measureReal_def]
