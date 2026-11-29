import OMAStatements.S_mo_267533

open Filter Set OMA.S_mo_267533
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_267533.main := by
  classical
  constructor
  · let F : Parameter → ℝ × ℝ → ℝ := fun r xy => xy.2 - xy.2 ^ 2 - xy.1 * (r : ℝ)⁻¹
    refine ⟨F, ?_, ?_⟩
    · intro r
      refine ⟨by dsimp [F]; fun_prop, by simp [F], ?_⟩
      unfold partialY
      have h : HasDerivAt (fun z : ℝ => z - z ^ 2 - (0 : ℝ) * (r : ℝ)⁻¹) 1 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).sub_const
          ((0 : ℝ) * (r : ℝ)⁻¹))
      exact h.deriv
    · rintro ⟨U, V, hU, hV, h0, hV0, hall⟩
      obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
      let x := min (d / 2) (1 / 2)
      have hpos : 0 < x := lt_min (by linarith) (by norm_num)
      have hxd : x < d := (min_le_left ..).trans_lt (by linarith)
      have hxU : x ∈ U := hball (by simpa [Real.dist_eq, abs_of_pos hpos] using hxd)
      let r : Parameter := ⟨x, hpos.le, (min_le_right ..).trans (by norm_num)⟩
      obtain ⟨f, _, _, _, hf⟩ := hall r
      have e := hf x hxU
      change f x - f x ^ 2 - x * x⁻¹ = 0 at e
      rw [mul_inv_cancel₀ hpos.ne'] at e
      nlinarith [sq_nonneg (f x - 1 / 2)]
  · intro F ε δ m hε hδ hm hF hsmall hvertical
    refine ⟨Ioo (-ε) ε, Ioo (-δ) δ, isOpen_Ioo, isOpen_Ioo,
      ⟨by linarith, hε⟩, ⟨by linarith, hδ⟩, ?_⟩
    intro r
    have hline (x : ℝ) : ContDiff ℝ 1 (fun y => F r (x, y)) := (hF r).1.comp (by fun_prop)
    have slope (x u v : ℝ) (hx : x ∈ Ioo (-ε) ε)
        (hu : -δ ≤ u) (huv : u < v) (hv : v ≤ δ) :
        m * (v - u) ≤ F r (x, v) - F r (x, u) := by
      obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (fun y => F r (x, y)) huv
        (hline x).continuous.continuousOn ((hline x).differentiable (by norm_num)).differentiableOn
      have bound := hvertical r x y (abs_lt.mpr hx) (abs_le.mpr ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩)
      unfold partialY at bound
      rw [he] at bound
      exact (le_div_iff₀ (sub_pos.mpr huv)).mp bound
    have root (x : ℝ) (hx : x ∈ Ioo (-ε) ε) : ∃! y, y ∈ Ioo (-δ) δ ∧ F r (x, y) = 0 := by
      have hval := abs_lt.mp (hsmall r x (abs_lt.mpr hx))
      have hleft : F r (x, -δ) < 0 := by
        have e := slope x (-δ) 0 hx le_rfl (neg_lt_zero.mpr hδ) hδ.le
        linarith
      have hright : 0 < F r (x, δ) := by
        have e := slope x 0 δ hx (by linarith) hδ le_rfl
        linarith
      obtain ⟨y, hy, hzero⟩ := intermediate_value_Icc (show -δ ≤ δ by linarith)
        (hline x).continuous.continuousOn (show 0 ∈ Icc (F r (x, -δ)) (F r (x, δ)) from
          ⟨hleft.le, hright.le⟩)
      change F r (x, y) = 0 at hzero
      have hinner : y ∈ Ioo (-δ) δ := by
        constructor
        · exact lt_of_le_of_ne hy.1 (fun e => hleft.ne (by simpa [← e] using hzero))
        · exact lt_of_le_of_ne hy.2 (fun e => hright.ne' (by simpa [← e] using hzero))
      refine ⟨y, ⟨hinner, hzero⟩, fun z hz => ?_⟩
      rcases lt_trichotomy z y with h | h | h
      · have e := slope x z y hx hz.1.1.le h hinner.2.le
        rw [hzero, hz.2, sub_self] at e
        exact False.elim ((mul_pos hm (sub_pos.mpr h)).not_ge e)
      · exact h
      · have e := slope x y z hx hinner.1.le h hz.1.2.le
        rw [hzero, hz.2, sub_self] at e
        exact False.elim ((mul_pos hm (sub_pos.mpr h)).not_ge e)
    let f : ℝ → ℝ := fun x => if hx : x ∈ Ioo (-ε) ε then (root x hx).choose else 0
    have f_spec (x : ℝ) (hx : x ∈ Ioo (-ε) ε) :
        (f x ∈ Ioo (-δ) δ ∧ F r (x, f x) = 0) ∧
        ∀ z, z ∈ Ioo (-δ) δ ∧ F r (x, z) = 0 → z = f x := by
      simpa only [f, dif_pos hx] using (root x hx).choose_spec
    have hf0 := (f_spec 0 ⟨by linarith, hε⟩).2 0 ⟨⟨by linarith, hδ⟩, (hF r).2⟩
    refine ⟨f, ?_, fun x hx => (f_spec x hx).1.1, hf0.symm, fun x hx => (f_spec x hx).1.2⟩
    intro x hx
    let u := (x, f x)
    have hfd : ContDiffAt ℝ 1 (F r) u := (hF r).1.contDiffAt
    have hvpos : 0 < partialY (F r) x (f x) := hm.trans_le (hvertical r x (f x)
      (abs_lt.mpr hx) (abs_lt.mpr (f_spec x hx).1.1).le)
    have hder : HasDerivAt (fun z => F r (x, z)) (partialY (F r) x (f x)) (f x) :=
      ((hline x).differentiable (by norm_num) _).hasDerivAt
    have hcomp : HasFDerivAt (fun z => F r (x, z))
        (fderiv ℝ (F r) u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) (f x) :=
      ((hF r).1.differentiable (by norm_num) u).hasFDerivAt.comp (f x)
        ((hasFDerivAt_const x (f x)).prodMk (hasFDerivAt_id (f x)))
    have hinv : (fderiv ℝ (F r) u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      rw [hcomp.unique (hder.hasFDerivAt_equiv hvpos.ne')]
      exact ContinuousLinearMap.isInvertible_equiv
    let ψ := hfd.implicitFunction one_ne_zero hinv

    have hψ := (hfd.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
    have hmem : ∀ᶠ z in 𝓝 x, ψ z ∈ Ioo (-δ) δ :=
      hψ.eventually (isOpen_Ioo.eventually_mem (f_spec x hx).1.1)
    have hsol := hfd.eventually_apply_implicitFunction one_ne_zero hinv
    have heq : f =ᶠ[𝓝 x] ψ := by
      filter_upwards [isOpen_Ioo.eventually_mem hx, hmem, hsol] with z hz hzψ he
      exact ((f_spec z hz).2 (ψ z) ⟨hzψ, he.trans (f_spec x hx).1.2⟩).symm
    exact ((hfd.contDiffAt_implicitFunction one_ne_zero hinv).congr_of_eventuallyEq heq).contDiffWithinAt
