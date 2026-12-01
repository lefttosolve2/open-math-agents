import OMAStatements.S_mo_474741

open Filter
open scoped Topology

/-! Counterexample: n = 1 and f (x, y, z) = x^2 + y^2 + z^2. All first derivatives vanish at 0,
so X = 0 solves the linear equation, but f (x, φ x, φ (φ x)) = 0 forces x = 0. -/

namespace OMA.MO474741P
open OMA.S_mo_474741

noncomputable def f : V 1 × V 1 × V 1 → V 1 :=
  fun p _ => (p.1 0) ^ 2 + (p.2.1 0) ^ 2 + (p.2.2 0) ^ 2

theorem sq_deriv : HasFDerivAt (fun x : V 1 => fun _ : Fin 1 => (x 0) ^ 2)
    (0 : V 1 →L[ℝ] V 1) 0 := by
  have hs : HasFDerivAt (fun x : V 1 => x 0 * x 0) (0 : V 1 →L[ℝ] ℝ) 0 := by
    have := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) (0 : V 1)).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) (0 : V 1))
    refine this.congr_fderiv ?_
    ext v
    simp
  have h2 := hs.smul_const (fun _ : Fin 1 => (1 : ℝ))
  have e : (fun x : V 1 => (x 0 * x 0) • (fun _ : Fin 1 => (1 : ℝ))) =
      fun x : V 1 => fun _ : Fin 1 => (x 0) ^ 2 := by
    funext x i; simp [sq]
  rw [e] at h2
  simpa using h2

end OMA.MO474741P

open OMA.S_mo_474741 OMA.MO474741P in
theorem OMA.solution : type_of% @OMA.S_mo_474741.main := by
  intro h
  have hd1 : fderiv ℝ (fun x : V 1 => f (x, 0, 0)) 0 = 0 := by
    have : (fun x : V 1 => f (x, 0, 0)) = fun x _ => (x 0) ^ 2 := by
      funext x i; simp [f]
    rw [this]
    exact sq_deriv.fderiv
  have hana : AnalyticAt ℝ f 0 := by
    rw [analyticAt_pi_iff]
    intro i
    have h0 : AnalyticAt ℝ (fun p : V 1 × V 1 × V 1 => p.1 0) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (V 1) (V 1 × V 1))).analyticAt 0
    have h1 : AnalyticAt ℝ (fun p : V 1 × V 1 × V 1 => p.2.1 0) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        ((ContinuousLinearMap.fst ℝ (V 1) (V 1)).comp
        (ContinuousLinearMap.snd ℝ (V 1) (V 1 × V 1)))).analyticAt 0
    have h2 : AnalyticAt ℝ (fun p : V 1 × V 1 × V 1 => p.2.2 0) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        ((ContinuousLinearMap.snd ℝ (V 1) (V 1)).comp
        (ContinuousLinearMap.snd ℝ (V 1) (V 1 × V 1)))).analyticAt 0
    exact ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)
  obtain ⟨φ, -, -, hφ⟩ := h 1 f hana (by funext i; simp only [f, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]; ring) ⟨0, by
    rw [hd1]
    simp⟩
  have hev : ∀ᶠ x in 𝓝[≠] (0 : V 1), f (x, φ x, φ (φ x)) = 0 ∧ x ≠ 0 :=
    (hφ.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨x, hx, hx0⟩ := hev.exists
  have := congrFun hx 0
  simp only [f, Pi.zero_apply] at this
  have hx00 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (φ x 0), sq_nonneg (φ (φ x) 0)]
  apply hx0
  funext i
  rw [Subsingleton.elim i 0, hx00]
  rfl
