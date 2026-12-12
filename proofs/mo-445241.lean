import OMAStatements.S_mo_445241

open Filter Function
open scoped Topology
open OMA.S_mo_445241

private theorem apply_coords (P : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    P v = P (1, 0) * v.1 + P (0, 1) * v.2 := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

private theorem choose_coeffs (p q x y : ℝ) (hP : p ≠ 0 ∨ q ≠ 0) (hv : x ≠ 0 ∨ y ≠ 0) :
    ∃ a b : ℝ, a*q - b*p ≠ 0 ∧ a*x + b*y ≠ 0 := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := hv.resolve_left (not_ne_iff.mpr hx)
    by_cases hp : p = 0
    · exact ⟨1,1, by simpa [hp] using hP.resolve_left (not_ne_iff.mpr hp), by simpa [hx] using hy⟩
    · exact ⟨0,1, by simpa using hp, by simpa using hy⟩
  · by_cases hq : q = 0
    · have hp := hP.resolve_right (not_ne_iff.mpr hq)
      by_cases hy : y = 0
      · exact ⟨1,1, by simpa [hq] using hp, by simpa [hy] using hx⟩
      · exact ⟨0,1, by simpa using hp, by simpa using hy⟩
    · exact ⟨1,0, by simpa using hq, by simpa using hx⟩

private theorem choose_chart (P : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ)
    (hP : P ≠ 0) (hv : v ≠ 0) :
    ∃ u : (ℝ × ℝ) →L[ℝ] ℝ, Injective (fun w => (u w, P w)) ∧ u v ≠ 0 := by
  let p := P (1,0)
  let q := P (0,1)
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    apply hP
    apply ContinuousLinearMap.ext
    intro z
    rw [apply_coords]
    change p*z.1 + q*z.2 = 0
    simp [h.1, h.2]
  have hxy : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! h
    apply hv
    exact Prod.ext h.1 h.2
  obtain ⟨a,b,hab,hvs⟩ := choose_coeffs p q v.1 v.2 hpq hxy
  let u := a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu (z : ℝ × ℝ) : u z = a*z.1 + b*z.2 := by simp [u]
  refine ⟨u, ?_, by rwa [hu]⟩
  intro x y he
  have hs := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  change u x = u y at hs
  change P x = P y at ht
  rw [hu, hu] at hs
  rw [apply_coords P x, apply_coords P y] at ht
  change p*x.1 + q*x.2 = p*y.1 + q*y.2 at ht
  apply Prod.ext
  · apply (mul_eq_zero.mp (show (a*q - b*p)*(x.1-y.1) = 0 by linear_combination q*hs-b*ht)
      ).resolve_left hab |> sub_eq_zero.mp
  · apply (mul_eq_zero.mp (show (a*q - b*p)*(x.2-y.2) = 0 by linear_combination a*ht-p*hs)
      ).resolve_left hab |> sub_eq_zero.mp

private theorem analytic_resolution : AnalyticResolution := by
  intro γ F t k hk hγ hF hγ' hF' horder
  obtain ⟨u, hu, hu'⟩ := choose_chart (fderiv ℝ F (γ t)) (deriv γ t) hF' hγ'
  have hder : deriv (fun s => u (γ s)) t = u (deriv γ t) := by
    exact (u.hasFDerivAt.comp_hasDerivAt t hγ.differentiableAt.hasDerivAt).deriv
  let X : ℝ → ℝ := fun s => u (γ s) - u (γ t)
  have huA : AnalyticAt ℝ (fun z => u z) (γ t) := u.analyticAt (γ t)
  have hU : AnalyticAt ℝ (fun s => u (γ s)) t := huA.comp hγ
  have hX : AnalyticAt ℝ X t := hU.sub analyticAt_const
  have hXord : analyticOrderAt X t = 1 :=
    hU.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by rwa [hder])
  obtain ⟨J, hJ, hJt, hXX⟩ := (hX.analyticOrderAt_eq_natCast (n := 1)).1 (by simpa using hXord)
  have hgF : AnalyticAt ℝ (F ∘ γ) t := hF.comp hγ
  obtain ⟨H, hH, hHt, hFF⟩ :=
    (hgF.analyticOrderAt_eq_natCast (n := k)).1
      ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hgF).2 horder)
  let g : ℕ → ℝ → ℝ := fun m s => (s-t)^(k-m) * (H s / (J s)^m)
  have unit_analytic (m : ℕ) : AnalyticAt ℝ (fun s => H s / (J s)^m) t :=
    hH.div (hJ.pow m) (pow_ne_zero m hJt)
  have unit_nonzero (m : ℕ) : H t / (J t)^m ≠ 0 :=
    div_ne_zero hHt (pow_ne_zero m hJt)
  have g_analytic (m : ℕ) : AnalyticAt ℝ (g m) t :=
    ((analyticAt_id.sub analyticAt_const).pow (k-m)).mul (unit_analytic m)
  have g_order (m : ℕ) : ExactOrder (g m) t (k-m) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (g_analytic m)).1
    exact ((g_analytic m).analyticOrderAt_eq_natCast (n := k-m)).2
      ⟨_, unit_analytic m, unit_nonzero m, Filter.Eventually.of_forall (by intro s; rfl)⟩
  refine ⟨u, g, hu, by rwa [hder], ?_, fun m _ => ⟨g_analytic m, g_order m⟩, ?_, ?_⟩
  · filter_upwards [hFF] with s hs
    simpa [g, smul_eq_mul] using hs.symm
  · intro m hm
    filter_upwards [hXX, hJ.continuousAt.eventually_ne hJt] with s hs hJs hst
    have hst' := sub_ne_zero.mpr hst
    have hn : k-m = (k-(m+1))+1 := by omega
    change g (m+1) s = g m s / X s
    simp only [g, pow_one, smul_eq_mul] at hs ⊢
    rw [hs]
    conv_rhs => rw [hn]
    rw [pow_succ (J s) m, pow_succ (s-t)]
    field_simp
  · have he : k - (k-1) = 1 := by omega
    have hLast : ExactOrder (g (k-1)) t 1 := by simpa only [he] using g_order (k-1)
    have hSep : ExactOrder (g k) t 0 := by simpa only [Nat.sub_self] using g_order k
    exact ⟨by simpa using hLast.1 0 Nat.zero_lt_one, by simpa using hLast.2, by simpa using hSep.2⟩

private theorem factor_continuously (f : ℝ → ℝ) (t : ℝ) (k : ℕ) (hk : 0 < k)
    (hf : ContDiffAt ℝ k f t) (ho : ExactOrder f t k) :
    ∃ H : ℝ → ℝ, ContinuousAt H t ∧ H t ≠ 0 ∧
      f =ᶠ[𝓝 t] (fun s => (s-t)^k * H s) := by
  classical
  obtain ⟨s, hs, hsmooth⟩ := hf.contDiffOn (m := (k : WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hs
  let ball := Metric.ball t r
  have hbt : t ∈ ball := Metric.mem_ball_self hr
  have hbo : IsOpen ball := Metric.isOpen_ball
  have hbN : ball ∈ 𝓝 t := hbo.mem_nhds hbt
  have hbconv : Convex ℝ ball := convex_ball _ _
  have hcoef (i : ℕ) (hi : i ≤ k) : iteratedDerivWithin i f ball t = iteratedDeriv i f t :=
    iteratedDerivWithin_eq_iteratedDeriv hbo.uniqueDiffOn (hf.of_le (by exact_mod_cast hi)) hbt
  let c : ℝ := iteratedDeriv k f t / (k.factorial : ℝ)
  have hct : c ≠ 0 := div_ne_zero ho.2 (by exact_mod_cast Nat.factorial_ne_zero k)
  have htaylor (x : ℝ) : taylorWithinEval f k ball t x = c*(x-t)^k := by
    simp only [taylorWithinEval, taylorWithin, map_sum,
      PolynomialModule.comp_eval, PolynomialModule.eval_single, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, taylorCoeffWithin, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [hcoef k le_rfl]
      dsimp [c]
      ring
    · intro i hi hne
      have hil : i < k := lt_of_le_of_ne
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
      rw [hcoef i hil.le, ho.1 i hil]
      ring
    · simp
  have htend := Real.taylor_tendsto hbconv hbt (hsmooth.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr hbN] at htend
  simp only [htaylor] at htend
  let H : ℝ → ℝ := Function.update (fun x => f x / (x-t)^k) t c
  have hh : ContinuousAt H t := by
    apply continuousAt_update_same.mpr
    have hl := (htend.mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds)).add_const c
    apply (by simpa using hl :
      Tendsto (fun x => (f x - c*(x-t)^k)/(x-t)^k + c) (𝓝[≠] t) (𝓝 c)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have he : x ≠ t := hx
    field_simp [sub_ne_zero.mpr he]
    ring
  refine ⟨H, hh, by simpa [H] using hct, ?_⟩
  apply Filter.Eventually.of_forall
  intro x
  by_cases he : x = t
  · subst x
    simp only [sub_self, zero_pow hk.ne', zero_mul]
    simpa only [iteratedDeriv_zero] using ho.1 0 hk
  · simp only [H, Function.update_of_ne he]
    field_simp [sub_ne_zero.mpr he]

private theorem smooth_resolution : SmoothResolution := by
  classical
  intro γ F t k hk hγ _ hFγ hγ' hF' hOrder
  obtain ⟨u, hu, hu'⟩ := choose_chart (fderiv ℝ F (γ t)) (deriv γ t) hF' hγ'
  have hU := u.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  let X : ℝ → ℝ := fun s => u (γ s) - u (γ t)
  let J : ℝ → ℝ := Function.update (fun s => X s / (s-t)) t (u (deriv γ t))
  have hJ : ContinuousAt J t := hU.continuousAt_div
  have hJt : J t ≠ 0 := by simpa [J] using hu'
  have hXX (s : ℝ) : X s = (s-t) * J s := by
    by_cases he : s = t
    · subst s
      simp [X]
    · simp only [J, Function.update_of_ne he]
      field_simp [sub_ne_zero.mpr he]
  obtain ⟨H, hH, hHt, hFF⟩ := factor_continuously (F ∘ γ) t k hk hFγ hOrder
  let U : ℕ → ℝ → ℝ := fun m s => H s / (J s)^m
  let g : ℕ → ℝ → ℝ := fun m s => (s-t)^(k-m) * U m s
  have hU_cont (m : ℕ) : ContinuousAt (U m) t := hH.div (hJ.pow m) (pow_ne_zero m hJt)
  have hU_ne (m : ℕ) : U m t ≠ 0 := div_ne_zero hHt (pow_ne_zero m hJt)
  have hmeet (m : ℕ) (hm : m < k) : g m t = 0 := by
    simp [g, zero_pow (Nat.sub_pos_of_lt hm).ne']
  refine ⟨u, g, hu, hU.deriv ▸ hu', ?_, ?_, ?_, hmeet, ?_, ?_⟩
  · filter_upwards [hFF] with s hs
    simpa only [g, U, pow_zero, Nat.sub_zero, div_one] using hs.symm
  · intro m _
    exact ⟨U m, hU_cont m, hU_ne m, Filter.EventuallyEq.rfl⟩
  · intro m hm
    filter_upwards [hJ.eventually_ne hJt] with s hs hst
    change g (m+1) s = g m s / X s
    have hn : k-m = (k-(m+1))+1 := by omega
    simp only [g, U, hXX]
    conv_rhs => rw [hn]
    rw [pow_succ (J s) m, pow_succ (s-t)]
    field_simp [hs, sub_ne_zero.mpr hst]
  · have hkm : k - (k-1) = 1 := by omega
    have hdt : HasDerivAt (g (k-1)) (U (k-1) t) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      apply ((hU_cont (k-1)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have he : s ≠ t := hs
      rw [slope_fun_def_field, hmeet _ (by omega)]
      simp only [g, hkm, pow_one, sub_zero]
      field_simp [sub_ne_zero.mpr he]
    rw [hdt.deriv]
    exact hU_ne _
  · simpa only [g, Nat.sub_self, pow_zero, one_mul] using hU_ne k

theorem OMA.solution : type_of% @OMA.S_mo_445241.main :=
  ⟨analytic_resolution, smooth_resolution⟩
