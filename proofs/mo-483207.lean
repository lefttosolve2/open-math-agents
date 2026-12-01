import OMAStatements.S_mo_483207

/-!
`R f (z) = e^{-z} ∫₀¹ z e^{tz} f(tz) dt`. The integral is `P z`, where `P` is the primitive of the
entire function `e^w f(w)` with `P 0 = 0` (fundamental theorem of calculus along `t ↦ t z`), so
`R f = e^{-z} P` is entire and `R f + (R f)' = f`. `R` is linear in `f`, and on `|z| ≤ r` it is
bounded by `r e^{2r}` times the supremum of `|f|` on `|w| ≤ r`, so it is continuous for
uniform convergence on compact sets.
-/

namespace OMA.P483207

open OMA.S_mo_483207 MeasureTheory Filter Topology

noncomputable def I (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z))

theorem I_cont (g : C(ℂ, ℂ)) : Continuous (I g) := by
  unfold I
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

theorem integrable_I (g : C(ℂ, ℂ)) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z)))
      volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem I_eq (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    ∃ P : ℂ → ℂ, (∀ w, HasDerivAt P (Complex.exp w * g w) w) ∧ ∀ z, I g z = P z := by
  have hd : Differentiable ℂ (fun w => Complex.exp w * g w) :=
    Complex.differentiable_exp.mul hg
  obtain ⟨P, hP0, hP⟩ := (hd.isExactOn_univ).with_val_at 0 0
  refine ⟨P, fun w => hP w (Set.mem_univ _), fun z => ?_⟩
  unfold I
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => P ((s : ℂ) * z))
      (z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z))) t := by
    intro t _
    have h1 : HasDerivAt (fun w : ℂ => w * z) z (t : ℂ) := by
      have := (hasDerivAt_id (t : ℂ)).mul_const z
      simpa only [id, one_mul] using this
    have h2 := (hP ((t : ℂ) * z) (Set.mem_univ _)).comp (t : ℂ) h1
    have h3 := h2.comp_ofReal
    exact h3.congr_deriv (by ring)
  have hcont : Continuous fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z)) := by
    have := hg.continuous
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp [hP0]

theorem entire_diff (f : entire) : Differentiable ℂ (fun z => f.1 z) := f.2

theorem R_diff (f : entire) : Differentiable ℂ (fun z => Complex.exp (-z) * I f.1 z) := by
  obtain ⟨P, hP, hI⟩ := I_eq f.1 (entire_diff f)
  have : (fun z => Complex.exp (-z) * I f.1 z) = fun z => Complex.exp (-z) * P z := by
    funext z; rw [hI]
  rw [this]
  exact (Complex.differentiable_exp.comp differentiable_neg).mul
    (fun w => (hP w).differentiableAt)

noncomputable def Rmap (f : entire) : entire :=
  ⟨⟨fun z => Complex.exp (-z) * I f.1 z, (R_diff f).continuous⟩, R_diff f⟩

theorem I_add (f g : C(ℂ, ℂ)) (z : ℂ) : I (f + g) z = I f z + I g z := by
  unfold I
  rw [← intervalIntegral.integral_add (integrable_I f z) (integrable_I g z)]
  congr 1
  funext t
  show z * (Complex.exp ((t : ℂ) * z) * (f ((t : ℂ) * z) + g ((t : ℂ) * z))) =
    z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z)) + z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z))
  ring

theorem I_smul (c : ℂ) (f : C(ℂ, ℂ)) (z : ℂ) : I (c • f) z = c * I f z := by
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  show z * (Complex.exp ((t : ℂ) * z) * (c * f ((t : ℂ) * z))) =
    c * (z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z)))
  ring

noncomputable def Rlin : entire →ₗ[ℂ] entire where
  toFun := Rmap
  map_add' f g := by
    apply Subtype.ext
    ext z
    change Complex.exp (-z) * I (f.1 + g.1) z =
      Complex.exp (-z) * I f.1 z + Complex.exp (-z) * I g.1 z
    rw [I_add]
    ring
  map_smul' c f := by
    apply Subtype.ext
    ext z
    change Complex.exp (-z) * I (c • f.1) z = c * (Complex.exp (-z) * I f.1 z)
    rw [I_smul]
    ring

/-- The underlying operator on all continuous functions. -/
noncomputable def Psi (g : C(ℂ, ℂ)) : C(ℂ, ℂ) :=
  ⟨fun z => Complex.exp (-z) * I g z, by have := I_cont g; fun_prop⟩

theorem norm_exp_le {w : ℂ} {r : ℝ} (h : ‖w‖ ≤ r) : ‖Complex.exp w‖ ≤ Real.exp r := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm w).trans h)

theorem Psi_cont : Continuous Psi := by
  rw [continuous_iff_continuousAt]
  intro g₀
  unfold ContinuousAt
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hconv := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto (fun g : C(ℂ, ℂ) => g) (𝓝 g₀) (𝓝 g₀)))
    (Metric.closedBall 0 r) (isCompact_closedBall 0 r)
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  set r' := max r 0
  set C : ℝ := Real.exp r' * (r' * Real.exp r') + 1 with hC
  have hCpos : 0 < C := by positivity
  filter_upwards [hconv (ε / C / 2) (by positivity)] with g hg z hz
  have hzr : ‖z‖ ≤ r' := by
    have := hr hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  change dist (Complex.exp (-z) * I g₀ z) (Complex.exp (-z) * I g z) < ε
  rw [dist_eq_norm, ← mul_sub]
  unfold I
  rw [← intervalIntegral.integral_sub (integrable_I g₀ z) (integrable_I g z)]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖z * (Complex.exp ((t : ℂ) * z) * g₀ ((t : ℂ) * z)) -
        z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z))‖ ≤ r' * (Real.exp r' * (ε / C / 2)) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htz : ‖(t : ℂ) * z‖ ≤ r' := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ ≤ r' := by rw [one_mul]; exact hzr
    have hmem : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have := hr hz
      rw [Metric.mem_closedBall, dist_zero_right] at this
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ ≤ r := by rw [one_mul]; exact this
    have hd := hg _ hmem
    rw [dist_eq_norm] at hd
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul]
    gcongr
    · exact norm_exp_le htz
    · exact hd.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [norm_mul]
  calc ‖Complex.exp (-z)‖ * ‖∫ t in (0 : ℝ)..1, _‖
      ≤ Real.exp r' * (r' * (Real.exp r' * (ε / C / 2)) * |1 - 0|) := by
        gcongr
        · exact norm_exp_le (by rw [norm_neg]; exact hzr)
    _ = (Real.exp r' * (r' * Real.exp r')) * (ε / C / 2) := by simp; ring
    _ ≤ C * (ε / C / 2) := by gcongr; rw [hC]; linarith
    _ < ε := by
        have e : C * (ε / C / 2) = ε / 2 := by
          have := hCpos.ne'
          field_simp
        rw [e]
        linarith

theorem Rlin_cont : Continuous Rlin := by
  apply continuous_induced_rng.2
  have : (fun f : entire => ((Rlin f : entire) : C(ℂ, ℂ))) = Psi ∘ (fun f : entire => f.1) := rfl
  change Continuous (fun f : entire => ((Rlin f : entire) : C(ℂ, ℂ)))
  rw [this]
  exact Psi_cont.comp continuous_subtype_val

end OMA.P483207

open OMA.S_mo_483207 OMA.P483207 in
theorem OMA.solution : type_of% @OMA.S_mo_483207.main := by
  refine ⟨⟨Rlin, Rlin_cont⟩, fun f z => ⟨rfl, ?_⟩⟩
  obtain ⟨P, hP, hI⟩ := I_eq f.1 (entire_diff f)
  have hfun : (fun w => ((⟨Rlin, Rlin_cont⟩ : entire →L[ℂ] entire) f).1 w) =
      fun w => Complex.exp (-w) * P w := by
    funext w
    change Complex.exp (-w) * I f.1 w = _
    rw [hI]
  rw [hfun]
  have hD : HasDerivAt (fun w => Complex.exp (-w) * P w)
      (Complex.exp (-z) * -1 * P z + Complex.exp (-z) * (Complex.exp z * f.1 z)) z :=
    ((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).mul (hP z)
  rw [hD.deriv]
  change Complex.exp (-z) * I f.1 z + _ = _
  rw [hI, show Complex.exp (-z) * (Complex.exp z * f.1 z) = f.1 z by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]]
  ring
