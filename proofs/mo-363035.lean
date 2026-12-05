import OMAStatements.S_mo_363035

namespace OMA.P_mo_363035

open OMA.S_mo_363035
open scoped ContDiff

theorem disproof : ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (k : ℕ) (α : E → E [⋀^Fin k]→L[ℝ] ℂ), ContDiff ℝ ∞ α →
    (∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) → ∃ C : ℝ, ∀ x, ‖extDeriv α x‖ ≤ C) := by
  intro h
  let f : ℂ → ℂ := fun z => (Real.sin (z.re ^ 2) : ℂ)
  let α : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℂ :=
    fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (f z)
  have hf_smooth : ContDiff ℝ ∞ f := by
    have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have hsq : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2) := hre.pow 2
    have hsin : ContDiff ℝ ∞ (fun z : ℂ => Real.sin (z.re ^ 2)) := Real.contDiff_sin.comp hsq
    exact Complex.ofRealCLM.contDiff.comp hsin
  have hα_smooth : ContDiff ℝ ∞ α :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).toContinuousLinearMap.contDiff.comp
      hf_smooth
  have hα_bdd : ∃ C : ℝ, ∀ z : ℂ, ‖α z‖ ≤ C := by
    refine ⟨1, fun z => ?_⟩
    have hnorm : ‖α z‖ = ‖f z‖ :=
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).norm_map (f z)
    rw [hnorm]
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  rcases h ℂ 0 α hα_smooth hα_bdd with ⟨C, hC⟩
  let n : ℕ := Nat.ceil (max C 0) ^ 2 + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let x : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ))
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = 2 * Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (x ^ 2) = 1 := by
    rw [hx_sq]
    have harg : 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) := by ring
    rw [harg]
    simpa using Real.cos_add_nat_mul_two_pi 0 n
  have hf_deriv : HasFDerivAt f
      (Complex.ofRealCLM.comp ((Real.cos (x ^ 2) * (2 * x)) • Complex.reCLM))
      (x : ℂ) := by
    have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM (x : ℂ) := Complex.reCLM.hasFDerivAt
    have hsq : HasFDerivAt (fun z : ℂ => z.re ^ 2) ((2 * x) • Complex.reCLM) (x : ℂ) := by
      have hpow := (hasDerivAt_pow 2 (x : ℂ).re).comp_hasFDerivAt (x : ℂ) hre
      simpa [pow_one, Function.comp_def] using hpow
    have hsin : HasFDerivAt (fun z : ℂ => Real.sin (z.re ^ 2))
        ((Real.cos (x ^ 2) * (2 * x)) • Complex.reCLM) (x : ℂ) := by
      have hs := (Real.hasDerivAt_sin ((x : ℂ).re ^ 2)).comp_hasFDerivAt (x : ℂ) hsq
      simpa [smul_smul, Function.comp_def] using hs
    exact Complex.ofRealCLM.hasFDerivAt.comp (x : ℂ) hsin
  have hd : extDeriv α (x : ℂ) =
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ f (x : ℂ)) :=
    extDeriv_constOfIsEmpty f (x : ℂ)
  have heval : extDeriv α (x : ℂ) (fun _ => (1 : ℂ)) = ((2 * x : ℝ) : ℂ) := by
    rw [hd]
    change fderiv ℝ f (x : ℂ) 1 = ((2 * x : ℝ) : ℂ)
    rw [hf_deriv.fderiv]
    simp [hcos]
  have hle : ‖extDeriv α (x : ℂ) (fun _ => (1 : ℂ))‖ ≤ ‖extDeriv α (x : ℂ)‖ := by
    have h1 := (extDeriv α (x : ℂ)).le_opNorm (fun _ => (1 : ℂ))
    simpa using h1
  have h2x_le_C : 2 * x ≤ C := by
    have hnorm_val : ‖extDeriv α (x : ℂ) (fun _ => (1 : ℂ))‖ = 2 * x := by
      rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [hC (x : ℂ)]
  have hC_lt : C < 2 * x := by
    have hceil : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h1 : (max C 0) ^ 2 < 4 * (2 * Real.pi * (n : ℝ)) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hn_ge : ((Nat.ceil (max C 0) : ℝ)) ^ 2 + 1 = (n : ℝ) := by
        simp [n]
      have hsq_le : (max C 0) ^ 2 ≤ ((Nat.ceil (max C 0) : ℝ)) ^ 2 := by
        nlinarith [le_max_right C 0]
      nlinarith
    have hsq_gt : (max C 0) ^ 2 < (2 * x) ^ 2 := by
      calc (max C 0) ^ 2 < 4 * (2 * Real.pi * (n : ℝ)) := h1
        _ = 4 * x ^ 2 := by rw [hx_sq]
        _ = (2 * x) ^ 2 := by ring
    have hmax_lt : max C 0 < 2 * x := by nlinarith [le_max_right C 0]
    exact lt_of_le_of_lt (le_max_left C 0) hmax_lt
  linarith

end OMA.P_mo_363035

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := OMA.P_mo_363035.disproof
