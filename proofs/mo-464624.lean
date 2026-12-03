import OMAStatements.S_mo_464624

namespace OMA.X_mo_464624
open OMA.S_mo_464624 intervalIntegral Set

theorem kcont : Continuous kernel := by
  unfold kernel
  have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have h2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (h1.add h2))

theorem knonneg (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ kernel x := by
  unfold kernel
  apply mul_nonneg _ (Real.exp_pos _).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · nlinarith [Real.pi_pos]

noncomputable def H (q : ℕ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, y ^ q * kernel (x * y)

noncomputable def G (q : ℕ) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, u ^ q * kernel u

theorem Hcont (q : ℕ) : Continuous (H q) := by
  unfold H
  have : Continuous (Function.uncurry fun (x y : ℝ) => y ^ q * kernel (x * y)) := by
    exact (continuous_snd.pow q).mul (kcont.comp (continuous_fst.mul continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1

theorem fcont (q : ℕ) : Continuous fun u : ℝ => u ^ q * kernel u := (continuous_pow q).mul kcont

theorem GH (q : ℕ) (x : ℝ) (hx : 0 ≤ x) : G q x = x ^ (q + 1) * H q x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp [G]
  · have hx0 : x ≠ 0 := h.ne'
    have := intervalIntegral.integral_comp_mul_left (fun u : ℝ => u ^ q * kernel u) (a := 0) (b := 1) hx0
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    have e : (∫ y in (0:ℝ)..1, (x * y) ^ q * kernel (x * y)) = x ^ q * H q x := by
      unfold H
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext y; ring
    rw [e] at this
    unfold G
    rw [← mul_inv_cancel_left₀ hx0 (∫ u in (0:ℝ)..x, u ^ q * kernel u), ← this]
    ring

theorem inner (p q : ℕ) (x : ℝ) :
    (∫ y in (0:ℝ)..1, x ^ p * y ^ q * kernel (x * y)) = x ^ p * H q x := by
  unfold H
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; ring

theorem mixed_eq (p q : ℕ) : mixed p q = ∫ x in (0:ℝ)..1, x ^ p * H q x := by
  unfold mixed
  congr 1; ext x; exact inner p q x

theorem part1 (p q : ℕ) (hpq : p ≠ q) : mixed p q = divided p q := by
  rw [mixed_eq]
  have hd : ((p : ℝ) - q) ≠ 0 := by
    intro h; apply hpq; exact_mod_cast sub_eq_zero.mp h
  -- Ψ x = x^(p+1) * H q x, Ψ' = (p - q) x^p H q x + x^p kernel x on (0,1)
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => t ^ (p + 1) * H q t)
      (((p : ℝ) - q) * (x ^ p * H q x) + x ^ p * kernel x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hG : HasDerivAt (G q) (x ^ q * kernel x) x :=
      ((fcont q).integral_hasStrictDerivAt 0 x).hasDerivAt
    have hz : HasDerivAt (fun t : ℝ => t ^ ((p : ℤ) - q)) (((p : ℤ) - q : ℤ) * x ^ ((p : ℤ) - q - 1)) x :=
      hasDerivAt_zpow _ x (Or.inl hx0.ne')
    have hprod := hz.mul hG
    have hev : (fun t => t ^ (p + 1) * H q t) =ᶠ[nhds x] fun t => t ^ ((p : ℤ) - q) * G q t := by
      filter_upwards [lt_mem_nhds hx0] with t ht
      rw [GH q t ht.le]
      rw [← mul_assoc]; congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ht.ne']
      congr 1; push_cast; ring
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [GH q x hx0.le]
    have hx' : x ≠ 0 := hx0.ne'
    push_cast
    have e1 : x ^ ((p : ℤ) - q - 1) * x ^ (q + 1) = x ^ p := by
      rw [← zpow_natCast x (q+1), ← zpow_add₀ hx', ← zpow_natCast]; congr 1; push_cast; ring
    have e2 : x ^ ((p : ℤ) - q) * (x ^ q * kernel x) = x ^ p * kernel x := by
      rw [← mul_assoc, ← zpow_natCast x q, ← zpow_add₀ hx', ← zpow_natCast]; congr 2; push_cast; ring
    rw [e2]
    calc ((p : ℝ) - q) * x ^ ((p : ℤ) - q - 1) * (x ^ (q + 1) * H q x) + x ^ p * kernel x
        = ((p : ℝ) - q) * (x ^ ((p : ℤ) - q - 1) * x ^ (q + 1)) * H q x + x ^ p * kernel x := by ring
      _ = _ := by rw [e1]; ring
  have hcont : ContinuousOn (fun t => t ^ (p + 1) * H q t) (Icc 0 1) :=
    ((continuous_pow _).mul (Hcont q)).continuousOn
  have hint : IntervalIntegrable (fun x => ((p : ℝ) - q) * (x ^ p * H q x) + x ^ p * kernel x)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_pow p).mul (Hcont q)) |>.add (fcont p)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  have hA : IntervalIntegrable (fun x : ℝ => ((p : ℝ) - q) * (x ^ p * H q x))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_pow p).mul (Hcont q))).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x : ℝ => x ^ p * kernel x) MeasureTheory.volume 0 1 :=
    (fcont p).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul] at hftc
  have hH1 : H q 1 = moment q := by
    unfold H moment; congr 1; ext y; rw [one_mul]
  simp only [one_pow, one_mul, hH1, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_mul, sub_zero] at hftc
  unfold divided
  have hm : (∫ x in (0:ℝ)..1, x ^ p * kernel x) = moment p := rfl
  rw [hm] at hftc
  field_simp
  linarith

noncomputable def E (j i : ℕ) (t : ℝ) : ℝ := ∫ s in t..1, s ^ i * (1 - s) ^ j

theorem phicont (j i : ℕ) : Continuous fun s : ℝ => s ^ i * (1 - s) ^ j :=
  (continuous_pow i).mul ((continuous_const.sub continuous_id).pow j)

theorem Econt (j i : ℕ) : Continuous (E j i) := by
  have : E j i = fun t => -∫ s in (1:ℝ)..t, s ^ i * (1 - s) ^ j := by
    ext t; unfold E; rw [intervalIntegral.integral_symm]
  rw [this]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (_ : ℝ) (s : ℝ) => s ^ i * (1 - s) ^ j) (a₀ := 1)
    ((phicont j i).comp continuous_snd) continuous_id).neg

theorem E_base (i : ℕ) (t : ℝ) : E 0 i t = (1 - t ^ (i + 1)) / ((i : ℝ) + 1) := by
  unfold E
  simp only [pow_zero, mul_one, integral_pow, one_pow]

theorem E_step (j i : ℕ) (t : ℝ) : E (j + 1) i t = E j i t - E j (i + 1) t := by
  unfold E
  rw [← intervalIntegral.integral_sub ((phicont j i).intervalIntegrable _ _)
    ((phicont j (i + 1)).intervalIntegrable _ _)]
  congr 1; ext s; ring

theorem E_j0 (j : ℕ) (t : ℝ) : E j 0 t = (1 - t) ^ (j + 1) / ((j : ℝ) + 1) := by
  unfold E
  simp only [pow_zero, one_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ j) 1]
  simp only [sub_self, integral_pow]
  push_cast; ring

theorem gcont (p : ℕ) (j i : ℕ) : Continuous fun t : ℝ => t ^ p * kernel t * E j i t :=
  (fcont p).mul (Econt j i)

theorem diff_eq (p j : ℕ) : ∀ i, difference (fun i => divided (p + 1 + i) p) j i =
    ∫ t in (0:ℝ)..1, t ^ p * kernel t * E j i t := by
  induction j with
  | zero =>
    intro i
    show divided (p + 1 + i) p = _
    have e : (fun t : ℝ => t ^ p * kernel t * E 0 i t) =
        fun t => (t ^ p * kernel t - t ^ (p + 1 + i) * kernel t) / ((i : ℝ) + 1) := by
      ext t; rw [E_base]; ring
    rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((fcont p).intervalIntegrable _ _) ((fcont (p + 1 + i)).intervalIntegrable _ _)]
    unfold divided moment
    push_cast
    congr 1; ring
  | succ j ih =>
    intro i
    show difference (fun i => divided (p + 1 + i) p) j i -
      difference (fun i => divided (p + 1 + i) p) j (i + 1) = _
    rw [ih i, ih (i + 1), ← intervalIntegral.integral_sub ((gcont p j i).intervalIntegrable _ _)
      ((gcont p j (i + 1)).intervalIntegrable _ _)]
    congr 1; ext t; rw [E_step]; ring

theorem Hnonneg (p : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ H p x := by
  unfold H
  apply intervalIntegral.integral_nonneg zero_le_one
  intro y hy
  exact mul_nonneg (pow_nonneg hy.1 _) (knonneg _ (mul_nonneg h0 hy.1)
    (mul_le_one₀ h1 hy.1 hy.2))

theorem byparts (p j : ℕ) : (∫ t in (0:ℝ)..1, t ^ p * kernel t * E j 0 t) =
    ∫ x in (0:ℝ)..1, (1 - x) ^ j * (x ^ (p + 1) * H p x) := by
  have hR : (∫ x in (0:ℝ)..1, (1 - x) ^ j * (x ^ (p + 1) * H p x)) =
      ∫ x in (0:ℝ)..1, (1 - x) ^ j * G p x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only
    rw [GH p x hx.1]
  rw [hR]
  have hderiv : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => -((1 - x) ^ (j + 1) / ((j : ℝ) + 1)) * G p x)
      ((1 - x) ^ j * G p x - (1 - x) ^ (j + 1) / ((j : ℝ) + 1) * (x ^ p * kernel x)) x := by
    intro x _
    have hG : HasDerivAt (G p) (x ^ p * kernel x) x :=
      ((fcont p).integral_hasStrictDerivAt 0 x).hasDerivAt
    have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hp := (hasDerivAt_pow (j + 1) (1 - x)).comp x h0
    have h1 : HasDerivAt (fun x : ℝ => -((1 - x) ^ (j + 1) / ((j : ℝ) + 1))) ((1 - x) ^ j) x := by
      have := (hp.div_const ((j : ℝ) + 1)).neg
      have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
      refine (this.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y => by simp [Function.comp]))
      simp only [Nat.add_sub_cancel]
      push_cast; field_simp
    have h2 := h1.mul hG
    refine h2.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (1 - x) ^ j * G p x -
      (1 - x) ^ (j + 1) / ((j : ℝ) + 1) * (x ^ p * kernel x)) MeasureTheory.volume 0 1 := by
    have hGc : Continuous (G p) := by
      unfold G
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (_ : ℝ) (u : ℝ) => u ^ p * kernel u) (a₀ := 0)
        ((fcont p).comp continuous_snd) continuous_id
    exact ((((continuous_const.sub continuous_id).pow j).mul hGc).sub
      ((((continuous_const.sub continuous_id).pow (j + 1)).div_const _).mul (fcont p))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hG0 : G p 0 = 0 := by simp [G]
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_div, neg_zero, zero_mul, sub_zero, hG0, mul_zero] at hftc
  have hA : IntervalIntegrable (fun x : ℝ => (1 - x) ^ j * G p x) MeasureTheory.volume 0 1 := by
    have hGc : Continuous (G p) := by
      unfold G
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (_ : ℝ) (u : ℝ) => u ^ p * kernel u) (a₀ := 0)
        ((fcont p).comp continuous_snd) continuous_id
    exact (((continuous_const.sub continuous_id).pow j).mul hGc).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (j + 1) / ((j : ℝ) + 1) * (x ^ p * kernel x))
      MeasureTheory.volume 0 1 :=
    ((((continuous_const.sub continuous_id).pow (j + 1)).div_const _).mul (fcont p)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hA hB, sub_eq_zero] at hftc
  rw [hftc]
  congr 1; ext t; rw [E_j0]; ring

theorem tail (g : ℝ → ℝ) (hg : Continuous g) :
    Filter.Tendsto (fun N : ℕ => ∫ x in (0:ℝ)..1, (1 - x) ^ N * g x) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  apply squeeze_zero_norm (a := fun N : ℕ => C / ((N : ℝ) + 1))
  · intro N
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun x => (1 - x) ^ N * g x)
      (g := fun x => C * (1 - x) ^ N) (μ := MeasureTheory.volume) zero_le_one
      (Filter.Eventually.of_forall fun x hx => by
        have h1 := hC x ⟨hx.1.le, hx.2⟩
        have h2 : 0 ≤ (1 - x) ^ N := pow_nonneg (by linarith [hx.2]) _
        rw [norm_mul, norm_pow, Real.norm_of_nonneg (by linarith [hx.2] : 0 ≤ 1 - x)]
        nlinarith)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow N)).intervalIntegrable _ _)
    refine hb.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ N) 1]
    simp only [sub_self, integral_pow]
    have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    simp
  · have := (tendsto_const_div_atTop_nhds_zero_nat C).comp (Filter.tendsto_add_atTop_nat 1)
    convert this using 2 with N
    simp

theorem part2 (p : ℕ) :
    HasSum (fun j => difference (fun i => divided (p + 1 + i) p) j 0) (mixed p p) := by
  have hterm : (fun j => difference (fun i => divided (p + 1 + i) p) j 0) =
      fun j => ∫ x in (0:ℝ)..1, (1 - x) ^ j * (x ^ (p + 1) * H p x) := by
    funext j; rw [diff_eq, byparts]
  rw [hterm, mixed_eq]
  have hc : ∀ j : ℕ, Continuous fun x : ℝ => (1 - x) ^ j * (x ^ (p + 1) * H p x) := fun j =>
    ((continuous_const.sub continuous_id).pow j).mul ((continuous_pow _).mul (Hcont p))
  have hg : Continuous fun x : ℝ => x ^ p * H p x := (continuous_pow _).mul (Hcont p)
  apply (hasSum_iff_tendsto_nat_of_nonneg _ _).2
  · have hps : ∀ N : ℕ, ∑ j ∈ Finset.range N, ∫ x in (0:ℝ)..1, (1 - x) ^ j * (x ^ (p + 1) * H p x) =
        (∫ x in (0:ℝ)..1, x ^ p * H p x) - ∫ x in (0:ℝ)..1, (1 - x) ^ N * (x ^ p * H p x) := by
      intro N
      have hB : IntervalIntegrable (fun x : ℝ => (1 - x) ^ N * (x ^ p * H p x))
          MeasureTheory.volume 0 1 :=
        (((continuous_const.sub continuous_id).pow N).mul hg).intervalIntegrable _ _
      have hA : IntervalIntegrable (fun x : ℝ => x ^ p * H p x) MeasureTheory.volume 0 1 :=
        hg.intervalIntegrable _ _
      rw [← intervalIntegral.integral_finset_sum (fun j _ => (hc j).intervalIntegrable _ _),
        ← intervalIntegral.integral_sub hA hB]
      congr 1; ext x
      rw [← Finset.sum_mul]
      have := geom_sum_mul (1 - x) N
      linear_combination (-(x ^ p * H p x)) * this
    simp_rw [hps]
    simpa using (tendsto_const_nhds (x := ∫ x in (0:ℝ)..1, x ^ p * H p x)).sub (tail _ hg)
  · intro j
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact mul_nonneg (pow_nonneg (by linarith [hx.2]) _)
      (mul_nonneg (pow_nonneg hx.1 _) (Hnonneg p x hx.1 hx.2))

end OMA.X_mo_464624

theorem OMA.solution : type_of% @OMA.S_mo_464624.main :=
  ⟨fun p q _ _ h => OMA.X_mo_464624.part1 p q h, fun p _ => OMA.X_mo_464624.part2 p⟩
