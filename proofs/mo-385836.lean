import OMAStatements.S_mo_385836

-- Problem: mo-385836 (statement written in this run, statements/mo-385836.lean)
-- Credit: @julianibarz

open Set Filter OMA.S_mo_385836
open scoped Topology

lemma mo385836_exp_compare {f f' : ℝ → ℝ} {k : ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ u ≥ 0, HasDerivWithinAt f (f' u) (Ici u) u)
    (hbound : ∀ u ≥ 0, f' u ≤ k * f u) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ Real.exp (k * t) * f 0 := by
  have hfactor : Continuous (fun u : ℝ => Real.exp (-k * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont' : ContinuousOn (fun u => Real.exp (-k * u) * f u) (Icc 0 t) :=
    hfactor.continuousOn.mul (hcont.mono Icc_subset_Ici_self)
  have hderiv' (u : ℝ) (hu : u ∈ Ico 0 t) :
      HasDerivWithinAt (fun v => Real.exp (-k * v) * f v)
        (Real.exp (-k * u) * (-k) * f u + Real.exp (-k * u) * f' u) (Ici u) u :=
    (hasDerivAt_const_mul (-k)).exp.hasDerivWithinAt.mul (hderiv u hu.1)
  have hz : Real.exp (-k * t) * f t ≤ f 0 :=
    image_le_of_deriv_right_le_deriv_boundary hcont' hderiv'
      (B := fun _ => f 0) (B' := fun _ => 0) (by simp) continuousOn_const
      (fun u _ => hasDerivWithinAt_const u _ _) (fun u hu => by
        calc
          _ = Real.exp (-k * u) * (f' u - k * f u) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (hbound u hu.1))) (right_mem_Icc.mpr ht)
  have h := mul_le_mul_of_nonneg_left hz (Real.exp_pos (k * t)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h

lemma mo385836_orbit_deriv (T : PositiveSemigroup) (x g : Seq)
    (hg : HasDerivWithinAt (fun u => T.op u x) g (Ici 0) 0)
    (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    HasDerivWithinAt (fun u => T.op u x i) (T.op t g i) (Ici t) t := by
  have hshift : HasDerivWithinAt (fun u : ℝ => u - t) 1 (Ici t) t :=
    ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
  have hmap : MapsTo (fun u : ℝ => u - t) (Ici t) (Ici 0) :=
    fun _ hu => mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hu))
  let L : Seq →L[ℝ] ℝ := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).comp (T.op t)
  have hlinear : HasDerivWithinAt (fun u => L (T.op u x)) (L g) (Ici 0) 0 :=
    L.hasFDerivAt.comp_hasDerivWithinAt 0 hg
  have htranslated : HasDerivWithinAt (fun u => L (T.op (u - t) x)) (L g) (Ici t) t := by
    simpa only [mul_one] using! hlinear.comp_of_eq t hshift hmap (sub_self t).symm
  have heq (u : ℝ) (hu : u ∈ Ici t) : T.op u x i = L (T.op (u - t) x) := by
    change T.op u x i = T.op t (T.op (u - t) x) i
    rw [← T.add_op ht (sub_nonneg.mpr hu), add_sub_cancel]
  exact htranslated.congr_of_mem heq (mem_Ici.mpr le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_385836.main := by
  intro T x g C hx _hC hg hgC
  have hbounds (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
      Real.exp (-C * t) * x i ≤ T.op t x i ∧ T.op t x i ≤ Real.exp (C * t) * x i := by
    have hcont : ContinuousOn (fun u => T.op u x i) (Ici 0) :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).continuous.comp_continuousOn (T.continuous_orbit x)
    have hderiv (u : ℝ) (hu : 0 ≤ u) := mo385836_orbit_deriv T x g hg u hu i
    have hupper (u : ℝ) (hu : 0 ≤ u) : T.op u g i ≤ C * T.op u x i := by
      have h := T.positive hu (u := g) (v := C • x) (fun j => (abs_le.mp (hgC j)).2) i
      rw [map_smul] at h
      exact h
    have hlower (u : ℝ) (hu : 0 ≤ u) : -T.op u g i ≤ -C * (-T.op u x i) := by
      have h := T.positive hu (u := (-C) • x) (v := g) (fun j => by
        change -C * x j ≤ g j
        simpa only [neg_mul] using (abs_le.mp (hgC j)).1) i
      rw [map_smul] at h
      change -C * T.op u x i ≤ T.op u g i at h
      simpa only [mul_neg, neg_mul, neg_neg] using neg_le_neg h
    have hi := mo385836_exp_compare hcont hderiv hupper ht
    have lo := mo385836_exp_compare (f := fun u => -T.op u x i)
      hcont.neg (fun u hu => (hderiv u hu).neg) hlower ht
    rw [T.zero_op] at hi lo
    exact ⟨by simpa only [mul_neg, neg_le_neg_iff] using lo, hi⟩
  have herror (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
      |T.op t x i / x i - 1| ≤ Real.exp (C * t) - 1 := by
    have hlo := (le_div_iff₀ (hx i)).mpr (hbounds t ht i).1
    have hhi := (div_le_iff₀ (hx i)).mpr (hbounds t ht i).2
    have hexp : 2 - Real.exp (C * t) ≤ Real.exp (-C * t) := by
      rw [neg_mul, Real.exp_neg, ← one_div]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      nlinarith only [sq_nonneg (Real.exp (C * t) - 1)]
    exact abs_le.mpr ⟨by linarith only [hexp.trans hlo], by linarith only [hhi]⟩
  have hmem (t : ℝ) (i : ℕ) : |T.op t x i / x i - 1| ∈ OMA.S_mo_385836.errors T x t :=
    ⟨i, rfl⟩
  have hsup (t : ℝ) (ht : 0 ≤ t) : BddAbove (OMA.S_mo_385836.errors T x t) ∧
      sSup (OMA.S_mo_385836.errors T x t) ≤ Real.exp (C * t) - 1 := by
    have h (y : ℝ) (hy : y ∈ OMA.S_mo_385836.errors T x t) : y ≤ Real.exp (C * t) - 1 := by
      obtain ⟨i, rfl⟩ := hy
      exact herror t ht i
    exact ⟨⟨_, h⟩, csSup_le ⟨_, hmem t 0⟩ h⟩
  refine ⟨hbounds, hsup, ?_⟩
  have hcont : Continuous (fun t : ℝ => Real.exp (C * t) - 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
  have hlim : Tendsto (fun t : ℝ => Real.exp (C * t) - 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact (abs_nonneg _).trans (le_csSup (hsup t ht.le).1 (hmem t 0))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact (hsup t ht.le).2
