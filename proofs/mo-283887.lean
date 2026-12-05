import OMAStatements.S_mo_283887

open Set OMA.S_mo_283887

namespace OMA.P_mo_283887

noncomputable section

private def mask (samples : Finset ℝ) (x : ℝ) : ℝ :=
  ∏ y ∈ samples, (x - y) ^ 2

private lemma mask_analytic (samples : Finset ℝ) (x : ℝ) :
    AnalyticAt ℝ (mask samples) x := by
  classical
  induction samples using Finset.induction_on with
  | empty =>
    have h : mask ∅ = fun _ : ℝ => (1 : ℝ) := by
      funext t
      simp [mask]
    rw [h]
    exact analyticAt_const
  | @insert y rest hy ih =>
    have h : mask (insert y rest) = fun t : ℝ => (t - y)^2 * mask rest t := by
      funext t
      simp [mask, Finset.prod_insert, hy]
    rw [h]
    exact ((analyticAt_id.sub analyticAt_const).pow 2).mul ih

private lemma mask_nonneg (samples : Finset ℝ) (x : ℝ) : 0 ≤ mask samples x :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

private lemma mask_le_one {samples : Finset ℝ} (hs : (↑samples : Set ℝ) ⊆ interval)
    {x : ℝ} (hx : x ∈ interval) : mask samples x ≤ 1 := by
  apply Finset.prod_le_one (fun _ _ => sq_nonneg _)
  intro y hy
  have hy' : y ∈ interval := hs hy
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hy0 : 0 ≤ y := hy'.1
  have hy1 : y ≤ 1 := hy'.2
  have h : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [sq_abs (x - y), abs_nonneg (x - y)]

private lemma mask_positive {samples : Finset ℝ} {x : ℝ} (hx : x ∉ samples) :
    0 < mask samples x := by
  apply Finset.prod_pos
  intro y hy
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hx (h ▸ hy)))

private lemma mask_at_sample {samples : Finset ℝ} {y : ℝ} (hy : y ∈ samples) :
    mask samples y = 0 ∧ HasDerivAt (mask samples) 0 y := by
  classical
  have h : mask samples = fun t : ℝ => mask (samples.erase y) t * (t - y)^2 := by
    funext t
    exact (Finset.prod_erase_mul samples (fun u => (t - u)^2) hy).symm
  rw [h]
  refine ⟨by simp, ?_⟩
  have hp : HasDerivAt (mask (samples.erase y)) (deriv (mask (samples.erase y)) y) y :=
    (mask_analytic _ _).differentiableAt.hasDerivAt
  have hsq : HasDerivAt (fun t : ℝ => (t - y)^2) 0 y := by
    simpa using ((hasDerivAt_id y).sub_const y).fun_pow 2
  simpa using hp.fun_mul hsq

private def baseline (slope : ℝ) (x : ℝ) : ℝ := 1 / 2 + slope * x

private def perturb (samples : Finset ℝ) (level frequency center : ℝ) (x : ℝ) : ℝ :=
  level * (mask samples x * Real.sin (frequency * (x - center)))

private lemma baseline_analytic (slope x : ℝ) : AnalyticAt ℝ (baseline slope) x :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

private lemma baseline_deriv (slope x : ℝ) : HasDerivAt (baseline slope) slope x := by
  exact (hasDerivAt_const_mul slope).const_add (1/2 : ℝ)

private lemma sine_analytic (frequency center x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => Real.sin (frequency * (t - center))) x :=
  Real.analyticAt_sin.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

private lemma sine_deriv (frequency center x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (frequency * (t - center)))
      (Real.cos (frequency * (x - center)) * frequency) x := by
  simpa [mul_comm] using (((hasDerivAt_id x).sub_const center).const_mul frequency).sin

private lemma perturb_analytic (samples : Finset ℝ) (level frequency center x : ℝ) :
    AnalyticAt ℝ (perturb samples level frequency center) x :=
  analyticAt_const.mul ((mask_analytic _ _).mul (sine_analytic _ _ _))

private lemma perturb_bounded {samples : Finset ℝ} (hs : (↑samples : Set ℝ) ⊆ interval)
    {level frequency center x : ℝ} (hl : 0 ≤ level) (hx : x ∈ interval) :
    |perturb samples level frequency center x| ≤ level := by
  rw [perturb, abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (mask_nonneg _ _)]
  calc
    level * (mask samples x * |Real.sin (frequency * (x - center))|) ≤
        level * mask samples x := by
      apply mul_le_mul_of_nonneg_left _ hl
      exact mul_le_of_le_one_right (mask_nonneg _ _) (Real.abs_sin_le_one _)
    _ ≤ level := mul_le_of_le_one_right hl (mask_le_one hs hx)

private lemma perturb_at_sample {samples : Finset ℝ} (level frequency center : ℝ)
    {y : ℝ} (hy : y ∈ samples) :
    perturb samples level frequency center y = 0 ∧
    HasDerivAt (perturb samples level frequency center) 0 y := by
  have ⟨hp, hd⟩ := mask_at_sample hy
  refine ⟨by simp [perturb, hp], ?_⟩
  change HasDerivAt (fun t => level * (mask samples t * Real.sin (frequency * (t - center)))) 0 y
  simpa only [hp, zero_mul, add_zero, mul_zero] using
    (hd.fun_mul (sine_deriv frequency center y)).const_mul level

private lemma perturb_at_center (samples : Finset ℝ) (level frequency center : ℝ) :
    HasDerivAt (perturb samples level frequency center)
      (level * mask samples center * frequency) center := by
  have hp : HasDerivAt (mask samples) (deriv (mask samples) center) center :=
    (mask_analytic _ _).differentiableAt.hasDerivAt
  change HasDerivAt (fun t => level * (mask samples t * Real.sin (frequency * (t - center))))
    (level * mask samples center * frequency) center
  simpa only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, one_mul, zero_add, mul_assoc] using
    (hp.fun_mul (sine_deriv frequency center center)).const_mul level

end

end OMA.P_mo_283887

open OMA.P_mo_283887 in
theorem OMA.solution : type_of% @OMA.S_mo_283887.main := by
  constructor
  · intro samples hs C height radius hC hh hr
    obtain ⟨center, hc, hcs⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset samples
    let slope : ℝ := min (C / 2) (1 / 8)
    let level : ℝ := min radius (1 / 8)
    have hsl : 0 ≤ slope := le_min (by linarith) (by norm_num)
    have hslC : slope ≤ C / 2 := min_le_left ..
    have hslMax : slope ≤ 1 / 8 := min_le_right ..
    have hl : 0 < level := lt_min hr (by norm_num)
    have hlr : level ≤ radius := min_le_left ..
    have hlMax : level ≤ 1 / 8 := min_le_right ..
    have hm : 0 < level * mask samples center := mul_pos hl (mask_positive hcs)
    let frequency : ℝ := (height + 1) / (level * mask samples center)
    let f := baseline slope
    let g := fun x => f x + perturb samples level frequency center x
    have f_bounds (x : ℝ) (hx : x ∈ interval) : 1 / 2 ≤ f x ∧ f x ≤ 5 / 8 := by
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hprod : slope * x ≤ slope := mul_le_of_le_one_right hsl hx1
      have hn : 0 ≤ slope * x := mul_nonneg hsl hx0
      constructor <;> dsimp [f, baseline] <;> linarith
    refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      exact ⟨baseline_analytic slope x,
        (baseline_analytic slope x).add (perturb_analytic samples level frequency center x)⟩
    · intro x hx
      obtain ⟨h₀, h₁⟩ := f_bounds x hx
      constructor <;> linarith
    · intro x hx
      obtain ⟨h₀, h₁⟩ := f_bounds x hx
      obtain ⟨hp₀, hp₁⟩ := abs_le.mp (perturb_bounded hs hl.le hx
        (frequency := frequency) (center := center))
      constructor <;> dsimp [g] <;> linarith
    · intro x hx
      have hg : f x - g x = -(perturb samples level frequency center x) := by
        dsimp [g]
        ring
      rw [hg, abs_neg]
      exact (perturb_bounded hs hl.le hx).trans hlr
    · intro x hx
      have ⟨hval, hderiv⟩ := perturb_at_sample level frequency center hx
      have hg : HasDerivAt g slope x := by
        simpa only [add_zero] using (baseline_deriv slope x).fun_add hderiv
      exact ⟨by simp [g, hval], (baseline_deriv slope x).deriv.trans hg.deriv.symm⟩
    · intro x _
      change |deriv (baseline slope) x| ≤ C
      rw [(baseline_deriv slope x).deriv, abs_of_nonneg hsl]
      linarith
    · refine ⟨center, hc, hcs, ?_⟩
      have hd : HasDerivAt g (slope + level * mask samples center * frequency) center :=
        (baseline_deriv slope center).fun_add (perturb_at_center samples level frequency center)
      have hmul : level * mask samples center * frequency = height + 1 := by
        change (level * mask samples center) * ((height + 1) / (level * mask samples center)) = _
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne']
      rw [hd.deriv, hmul]
      linarith
  · intro X _ domain samples hs d L radius C hL hLip hCover hSample x hx
    obtain ⟨s, hsm, hnear⟩ := hCover x hx
    have hdist := (le_abs_self (d x - d s)).trans (hLip x hx s (hs hsm))
    have hmul := mul_le_mul_of_nonneg_left hnear hL
    linarith [hSample s hsm]
