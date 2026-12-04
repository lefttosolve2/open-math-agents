import OMAStatements.S_mo_310887

open Set

private theorem radial_power_bounds (g d : ℝ → ℝ) (L U : ℝ)
    (hL : 0 < L) (hU : 0 < U) (hg₀ : g 0 = 0)
    (hg : ∀ t, HasDerivAt g (d t) t)
    (hd : ∀ t > 0, L * g t ≤ t * d t ∧ t * d t ≤ U * g t)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    g 1 * t ^ U ≤ g t ∧ g t ≤ g 1 * t ^ L := by
  rcases eq_or_lt_of_le ht.1 with hz | hp
  · subst t
    simp [hg₀, Real.zero_rpow hL.ne', Real.zero_rpow hU.ne']
  have hdiff (e u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun z => g z * z ^ (-e))
        (u ^ (-e - 1) * (u * d u - e * g u)) u := by
    have hd' := (hg u).mul (Real.hasDerivAt_rpow_const (p := -e) (.inl hu.ne'))
    have he : u ^ (-e) = u ^ (-e - 1) * u := by
      calc
        _ = u ^ ((-e - 1) + (1 : ℝ)) := by congr 1 <;> ring
        _ = _ := by rw [Real.rpow_add hu, Real.rpow_one]
    have h : d u * u ^ (-e) + g u * (-e * u ^ (-e - 1)) =
        u ^ (-e - 1) * (u * d u - e * g u) := by
      rw [he]
      ring
    rw [← h]
    exact hd'
  have hmono : MonotoneOn (fun z => g z * z ^ (-L)) (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => z ^ (-L - 1) * (z * d z - L * g z))
      (convex_Ioi 0)
    · exact fun u hu => (hdiff L u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (hdiff L u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (sub_nonneg.mpr (hd u hu).1)
  have hanti : AntitoneOn (fun z => g z * z ^ (-U)) (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z => z ^ (-U - 1) * (z * d z - U * g z))
      (convex_Ioi 0)
    · exact fun u hu => (hdiff U u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (hdiff U u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.le _) (sub_nonpos.mpr (hd u hu).2)
  have ht' : t ∈ Ioi (0 : ℝ) := hp
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by simp
  have hl := hmono ht' h1 ht.2
  have hu := hanti ht' h1 ht.2
  simp only [Real.one_rpow, mul_one, Real.rpow_neg hp.le, ← div_eq_mul_inv] at hl hu
  exact ⟨(le_div_iff₀ (Real.rpow_pos_of_pos hp U)).mp hu,
    (div_le_iff₀ (Real.rpow_pos_of_pos hp L)).mp hl⟩

theorem OMA.solution : type_of% @OMA.S_mo_310887.main := by
  intro E _ _ f p α β hα hab hmin hdf hb y₁ y₂ r₁ r₂ hy₁ hy₂ hr₁ hr₂ hinner houter
  have hβ : 0 < β := hα.trans_le hab
  have hopt : IsLocalMin f 0 := Filter.Eventually.of_forall hmin
  have hp₀ : p 0 = 0 := hopt.hasFDerivAt_eq_zero (hdf 0)
  have hquad (u : E) :
      α / 2 * ‖u‖ ^ 2 ≤ f u - f 0 ∧ f u - f 0 ≤ β / 2 * ‖u‖ ^ 2 := by
    have h := hb 0 u
    simp only [hp₀, sub_zero, zero_apply, add_zero] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let L := 1 + α / β
  let U := 1 + β / α
  have hL : 0 < L := by positivity
  have hU : 0 < U := by positivity
  have hAB : (β / α) * L = U := by dsimp [L, U]; field_simp; ring
  have hpow (y : E) (t : ℝ) (ht : t ∈ Icc 0 1) :
      (f y - f 0) * t ^ U ≤ f (t • y) - f 0 ∧
        f (t • y) - f 0 ≤ (f y - f 0) * t ^ L := by
    let g := fun v : ℝ => f (v • y) - f 0
    let d := fun v : ℝ => p (v • y) y
    have hd (v : ℝ) : HasDerivAt g (d v) v := by
      simpa [g, d, Function.comp_def] using
        ((HasFDerivAt.comp_hasDerivAt v (hdf (v • y)) ((hasDerivAt_id v).smul_const y)).sub_const (f 0))
    have hlog (v : ℝ) (_ : 0 < v) : L * g v ≤ v * d v ∧ v * d v ≤ U * g v := by
      have h1 := hb (v • y) 0
      simp only [zero_sub, ContinuousLinearMap.map_neg, map_smul, norm_neg,
        smul_eq_mul] at h1
      have h2 := hquad (v • y)
      have h3 := mul_le_mul_of_nonneg_left h2.2 (div_nonneg hα.le hβ.le)
      have h4 := mul_le_mul_of_nonneg_left h2.1 (div_nonneg hβ.le hα.le)
      rw [show (α / β) * (β / 2 * ‖v • y‖ ^ 2) = α / 2 * ‖v • y‖ ^ 2 by
        field_simp] at h3
      rw [show (β / α) * (α / 2 * ‖v • y‖ ^ 2) = β / 2 * ‖v • y‖ ^ 2 by
        field_simp] at h4
      dsimp only [L, U, g, d]
      simp only [add_mul, one_mul]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    simpa [g] using radial_power_bounds g d L U hL hU (by simp [g]) hd hlog t ht
  have H : 0 < f y₁ - f 0 :=
    lt_of_lt_of_le (by positivity) (hquad y₁).1
  have hfirst := hpow y₁ r₁ hr₁
  have hsecond := hpow y₂ r₂ hr₂
  rw [← hinner, ← houter] at hsecond
  have compare (r s : ℝ) (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (h : s ^ U ≤ r ^ L) :
      1 - r ≤ (β / α) * (1 - s) := by
    have hpow' : (s ^ (β / α)) ^ L ≤ r ^ L := by
      rwa [← Real.rpow_mul hs.1, hAB]
    have hle := (Real.rpow_le_rpow_iff (Real.rpow_nonneg hs.1 _) hr.1 hL).mp hpow'
    have hbern := one_add_mul_self_le_rpow_one_add (s := s - 1) (by linarith [hs.1])
      (show 1 ≤ β / α from (le_div_iff₀ hα).2 (by simpa using hab))
    rw [show 1 + (s - 1) = s by ring] at hbern
    rw [mul_sub, mul_one]
    linarith
  have h12 := compare r₁ r₂ hr₁ hr₂
    ((mul_le_mul_iff_of_pos_left H).mp (hsecond.1.trans hfirst.2))
  have h21 := compare r₂ r₁ hr₂ hr₁
    ((mul_le_mul_iff_of_pos_left H).mp (hfirst.1.trans hsecond.2))
  have radial (y : E) (hy : y ≠ 0) (r : ℝ) (hr : r ≤ 1) :
      ‖y - r • y‖ / ‖y‖ = 1 - r := by
    rw [show y - r • y = (1 - r) • y by simp [sub_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hr), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hy)]
  dsimp
  rw [radial y₁ hy₁ r₁ hr₁.2, radial y₂ hy₂ r₂ hr₂.2]
  exact ⟨h12, h21⟩
