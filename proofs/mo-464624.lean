import OMAStatements.S_mo_464624

open MeasureTheory Set Filter OMA.S_mo_464624
open scoped Interval Topology

private theorem kernel_cont : Continuous kernel := by
  unfold kernel
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))))

private theorem mixed_swap (p q : ℕ) : mixed p q = mixed q p := by
  let f (x y : ℝ) := x^p * y^q * kernel (x*y)
  have hc : Continuous f.uncurry := by
    dsimp [f, Function.uncurry]
    exact ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul
      (kernel_cont.comp (continuous_fst.mul continuous_snd))
  let s := Ioc (0 : ℝ) 1
  have hi : Integrable f.uncurry ((volume.restrict s).prod (volume.restrict s)) := by
    rw [Measure.prod_restrict]
    apply (hc.continuousOn.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  unfold mixed
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ y in s, ∫ x in s, f x y := integral_integral_swap hi
    _ = _ := by simp [f, s, mul_comm]

private theorem mixed_higher (q d : ℕ) : mixed (q+d+1) q = divided (q+d+1) q := by
  let g (x : ℝ) := x^q * kernel x
  let G (x : ℝ) := ∫ t in (0:ℝ)..x, g t
  have hg : Continuous g := (continuous_id.pow _).mul kernel_cont
  have hG (x : ℝ) : HasDerivAt G (g x) x := (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hsub (x : ℝ) : (∫ y in (0:ℝ)..1, x^(q+d+1) * y^q * kernel (x*y)) =
      x^d * G x := by
    calc
      _ = ∫ y in (0:ℝ)..1, (x^d*x) * g (x*y) := by
        apply intervalIntegral.integral_congr
        intro y _
        dsimp [g]
        rw [mul_pow, pow_succ, pow_add]
        ring
      _ = x^d * (x * ∫ y in (0:ℝ)..1, g (x*y)) := by
        rw [intervalIntegral.integral_const_mul, mul_assoc]
      _ = _ := by simp [intervalIntegral.mul_integral_comp_mul_left, G]
  have hpow (x : ℝ) : HasDerivAt (fun z : ℝ => z^(d+1)) (((d:ℝ)+1)*x^d) x := by
    simpa using (hasDerivAt_pow (d+1) x)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (u := fun x => x^(d+1)) (v := G)
    (u' := fun x => ((d:ℝ)+1)*x^d) (v' := g)
    (continuous_id.pow _).continuousOn (continuous_iff_continuousAt.mpr
      (fun x => (hG x).continuousAt)).continuousOn
    (fun x _ => hpow x) (fun x _ => hG x)
    ((continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hm : (∫ x in (0:ℝ)..1, x^(d+1) * g x) = moment (q+d+1) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [g]
    rw [pow_succ, pow_succ, pow_add]
    ring
  rw [hm] at hparts
  simp only [one_pow, one_mul, zero_pow (Nat.succ_ne_zero d), zero_mul, sub_zero,
    mul_assoc, intervalIntegral.integral_const_mul] at hparts
  change moment (q+d+1) = moment q - _ at hparts
  unfold mixed divided
  simp_rw [hsub]
  push_cast
  apply (eq_div_iff (by have := Nat.cast_nonneg (α := ℝ) d; linarith : (q:ℝ)+d+1-q ≠ 0)).2
  linarith only [hparts, show (∫ x in (0:ℝ)..1, x^d * G x) * ((q:ℝ)+d+1-q) =
      ((d:ℝ)+1) * (∫ x in (0:ℝ)..1, x^d * G x) by ring]

private theorem mixed_distinct (p q : ℕ) (hpq : p ≠ q) : mixed p q = divided p q := by
  have ordered (a b : ℕ) (hab : a < b) : mixed b a = divided b a := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    simpa [hd, Nat.add_right_comm] using mixed_higher a d
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [mixed_swap, ordered _ _ h]
    unfold divided
    rw [← neg_sub (moment q) (moment p), ← neg_sub (p:ℝ) (q:ℝ), neg_div_neg_eq]
  · exact ordered _ _ h

private noncomputable def weight (p : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, x^p * y^p * kernel (x*y)

private theorem weight_cont (p : ℕ) : Continuous (weight p) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x y : ℝ) => x^p * y^p * kernel (x*y))
  exact ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul
      (kernel_cont.comp (continuous_fst.mul continuous_snd))

private theorem mixed_shift (p k : ℕ) : mixed (p+k) p =
    ∫ x in (0:ℝ)..1, x^k * weight p x := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [weight]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  rw [pow_add]
  ring

private theorem diff_integral (p j i : ℕ) :
    difference (fun n => divided (p+1+n) p) j i =
    ∫ x in (0:ℝ)..1, (1-x)^j * x^(1+i) * weight p x := by
  induction j generalizing i with
  | zero =>
    simp only [difference, pow_zero, one_mul]
    rw [← mixed_distinct _ _ (by omega), Nat.add_assoc, mixed_shift]
  | succ j ih =>
    rw [difference, ih, ih, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [show 1+(i+1) = (1+i)+1 by omega, pow_succ x (1+i), pow_succ (1-x) j]
      ring
    all_goals
      apply Continuous.intervalIntegrable
      have hw := weight_cont p
      fun_prop

private theorem geometric_weight (x b : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    HasSum (fun j : ℕ => (1-x)^j * (x*b)) b := by
  obtain ⟨hx, hx'⟩ := hx
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hx') (by linarith : 1-x < 1)).mul_right (x*b)
  simpa [show 1-(1-x) = x by ring, ← mul_assoc, hx.ne'] using h

private theorem diagonal (p : ℕ) :
    HasSum (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p) := by
  let F (j : ℕ) (x : ℝ) := (1-x)^j * (x * weight p x)
  let B (j : ℕ) (x : ℝ) := (1-x)^j * (x * |weight p x|)
  have hB (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : HasSum (fun j => B j x) |weight p x| :=
    geometric_weight x _ hx
  have hi : IntervalIntegrable (fun x => ∑' j, B j x) volume 0 1 := by
    apply ((weight_cont p).abs.intervalIntegrable 0 1).congr_uIoo
    intro x hx
    rw [uIoo_of_le zero_le_one] at hx
    exact (hB x ⟨hx.1, hx.2.le⟩).tsum_eq.symm
  have hs : HasSum (fun j => ∫ x in (0:ℝ)..1, F j x) (∫ x in (0:ℝ)..1, weight p x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence B
    · intro j
      apply Continuous.aestronglyMeasurable
      dsimp [F]
      have hw := weight_cont p
      fun_prop
    · intro j
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      simp [F, B, Real.norm_eq_abs, abs_of_nonneg hx.1.le,
        abs_of_nonneg (sub_nonneg.mpr hx.2)]
    · filter_upwards with x hx
      exact (hB x (by simpa using hx)).summable
    · exact hi
    · filter_upwards with x hx
      exact geometric_weight x _ (by simpa using hx)
  simpa only [diff_integral, Nat.add_zero, pow_one, mul_assoc, F, mixed, weight] using hs

theorem OMA.solution : type_of% @OMA.S_mo_464624.main := by
  exact ⟨fun p q _ _ h => mixed_distinct p q h, fun p _ => diagonal p⟩
