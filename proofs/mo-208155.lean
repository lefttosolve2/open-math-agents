import OMAStatements.S_mo_208155
open OMA.S_mo_208155
open MeasureTheory Set Filter
open scoped ContDiff Convolution Topology BigOperators

namespace OMA.Mo208155

noncomputable def directional {n : ℕ} (v : Space n) (g : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ g x v

noncomputable def smooth {n : ℕ} (f g : Space n → ℝ) : Space n → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g

lemma smooth_apply {n : ℕ} (f g : Space n → ℝ) (x : Space n) :
    smooth f g x = ∫ y, f y * g (x - y) := rfl

lemma directional_cd {n : ℕ} (v : Space n) {g : Space n → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (directional v g) :=
  (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

lemma directional_cs {n : ℕ} (v : Space n) {g : Space n → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (directional v g) :=
  (hg.fderiv ℝ).comp_left (g := fun D : Space n →L[ℝ] ℝ => D v) rfl

lemma smooth_cd {n : ℕ} {f g : Space n → ℝ} (hf : Continuous f)
    (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) : ContDiff ℝ 2 (smooth f g) :=
  hs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (n := 2) hf.locallyIntegrable hg

set_option maxHeartbeats 1500000 in
lemma directional_smooth {n : ℕ} (v : Space n) {f g : Space n → ℝ}
    (hf : Continuous f) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    directional v (smooth f g) = smooth f (directional v g) := by
  funext x
  have hd := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf.locallyIntegrable hg x (μ := volume)
  unfold directional smooth
  rw [hd.fderiv, convolution_def, convolution_def]
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have hi : Integrable (fun y : Space n => f y • fderiv ℝ g (x - y)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hf.smul ((hg.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id))
    · have hcs : HasCompactSupport (fun y : Space n => fderiv ℝ g (x-y)) :=
        (hs.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)
      exact hcs.smul_left (f := f)
  exact (L.integral_comp_comm hi).symm

lemma directional_reflect {n : ℕ} (v x : Space n) (c : ℝ) {g : Space n → ℝ}
    (hg : Differentiable ℝ g) :
    directional v (fun y => c * g (x - y)) = fun y => (-c) * directional v g (x - y) := by
  funext y
  have h := ((hg (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)).const_mul c
  change HasFDerivAt (fun z => c * g (x-z)) _ y at h
  rw [directional, h.fderiv]
  simp [directional]

lemma basis_sum {n : ℕ} (v : Space n) :
    (∑ i, v.ofLp i • (PiLp.single 2 i 1 : Space n)) = v := by
  apply PiLp.ext
  intro j
  change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) j) (∑ i, v.ofLp i • (PiLp.single 2 i 1 : Space n)) = _
  simp [map_sum, PiLp.proj_apply, PiLp.single_apply, mul_ite]

lemma directional_bilinear {n : ℕ} (v w : Space n) {g : Space n → ℝ}
    (hg : ContDiff ℝ 2 g) (x : Space n) :
    directional v (directional w g) x = fderiv ℝ (fderiv ℝ g) x v w := by
  have hd := (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable
    (by norm_num) x
  have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L v) h.fderiv

lemma directional_double_expand {n : ℕ} (v : Space n) {g : Space n → ℝ}
    (hg : ContDiff ℝ 2 g) (x : Space n) :
    directional v (directional v g) x =
      ∑ i, ∑ j, (v.ofLp i * v.ofLp j) * coordinateDeriv i (coordinateDeriv j g) x := by
  change directional v (directional v g) x =
    ∑ i, ∑ j, (v.ofLp i * v.ofLp j) *
      directional (PiLp.single 2 i 1) (directional (PiLp.single 2 j 1) g) x
  simp_rw [directional_bilinear _ _ hg]
  let A := fderiv ℝ (fderiv ℝ g) x
  have he (L : Space n →L[ℝ] ℝ) : L v = ∑ i, v.ofLp i * L (PiLp.single 2 i 1) := by
    conv_lhs => rw [← basis_sum v]
    simp
  calc
    A v v = (∑ i, v.ofLp i • A (PiLp.single 2 i 1)) v := by
      congr 1
      simp only [← map_smul, ← map_sum, basis_sum]
    _ = _ := by
      simp only [sum_apply, smul_apply, smul_eq_mul]
      simp_rw [he (A (PiLp.single 2 _ 1)), Finset.mul_sum, mul_assoc]
      rfl

lemma test_eq {n : ℕ} {b : Space n → ℝ} (hb : ContDiff ℝ 2 b)
    (v x : Space n) (i j : Fin n) :
    coordinateDeriv i (coordinateDeriv j
      (fun y => (v.ofLp i * b (x-y)) * (v.ofLp j * b (x-y)))) =
    fun y => (v.ofLp i * v.ofLp j) *
      coordinateDeriv i (coordinateDeriv j (fun z => b z ^ 2)) (x-y) := by
  have he : (fun y => (v.ofLp i * b (x-y)) * (v.ofLp j * b (x-y))) =
      fun y => (v.ofLp i * v.ofLp j) * b (x-y) ^ 2 := by funext y; ring
  rw [he]
  change directional (PiLp.single 2 i 1) (directional (PiLp.single 2 j 1) _) = _
  rw [directional_reflect _ _ _ ((hb.pow 2).differentiable (by norm_num)),
    directional_reflect _ _ _ ((directional_cd _ (hb.pow 2)).differentiable (by norm_num))]
  simp only [neg_neg]
  rfl

lemma weighted_integrable {n : ℕ} {f g : Space n → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hs : HasCompactSupport g) (x : Space n) :
    Integrable (fun y => f y * g (x-y)) :=
  (hf.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    ((hs.comp_homeomorph (Homeomorph.subLeft x)).mul_left)

set_option maxHeartbeats 1500000 in
lemma smooth_bound {n : ℕ} {f b : Space n → ℝ} {lam : ℝ} (hf : Continuous f)
    (hb : ContDiff ℝ 2 b) (hs : HasCompactSupport b)
    (ht : ∀ ψ : Fin n → Space n → ℝ, (∀ i, ContDiff ℝ 2 (ψ i)) →
      (∀ i, HasCompactSupport (ψ i)) →
      (∑ i, ∑ j, ∫ y, f y * coordinateDeriv i (coordinateDeriv j
        (fun z => ψ i z * ψ j z)) y) ≤ lam * ∑ i, ∫ y, (ψ i y) ^ 2)
    (v x : Space n) :
    directional v (directional v (smooth f (fun y => b y ^ 2))) x ≤
      (lam * ∫ y, b y ^ 2) * ‖v‖ ^ 2 := by
  let g : Space n → ℝ := fun y => b y ^ 2
  have hg : ContDiff ℝ 2 g := hb.pow 2
  have hgs : HasCompactSupport g := hs.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have ht' := ht (fun i y => v.ofLp i * b (x-y))
    (fun i => contDiff_const.mul (hb.comp (contDiff_const.sub contDiff_id)))
    (fun i => (hs.comp_homeomorph (Homeomorph.subLeft x)).mul_left)
  change directional v (directional v (smooth f g)) x ≤ (lam * ∫ y, g y) * ‖v‖ ^ 2
  rw [directional_smooth v hf (hg.of_le (by norm_num)) hgs,
    directional_smooth v hf (directional_cd v hg) (directional_cs v hgs), smooth_apply]
  have hi (i j : Fin n) : Integrable (fun y => f y *
      ((v.ofLp i * v.ofLp j) * coordinateDeriv i (coordinateDeriv j g) (x-y))) := by
    refine weighted_integrable hf (g := fun z => (v.ofLp i * v.ofLp j) *
      coordinateDeriv i (coordinateDeriv j g) z) ?_ ?_ x
    · exact continuous_const.mul
        (((directional_cd (PiLp.single 2 j 1) hg).continuous_fderiv (by norm_num)).clm_apply
          continuous_const)
    · exact (directional_cs (PiLp.single 2 i 1) (directional_cs (PiLp.single 2 j 1) hgs)).mul_left
  have hprod (y : Space n) : f y * directional v (directional v g) (x-y) =
      ∑ i, ∑ j, f y * ((v.ofLp i * v.ofLp j) * coordinateDeriv i (coordinateDeriv j g) (x-y)) := by
    rw [directional_double_expand v hg]
    simp_rw [Finset.mul_sum]
  simp_rw [hprod]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  have he (i : Fin n) : (∫ y : Space n, (v.ofLp i * b (x-y)) ^ 2) =
      (v.ofLp i)^2 * ∫ y, g y := by
    simp_rw [mul_pow, integral_const_mul]
    rw [integral_sub_left_eq_self g volume x]
  simp only [test_eq hb, he] at ht'
  rw [← Finset.sum_mul] at ht'
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  convert ht' using 1
  ring

lemma concave_of_directional {n : ℕ} {r : Space n → ℝ} (hr : ContDiff ℝ 2 r)
    (C : ℝ) (hh : ∀ v x, directional v (directional v r) x ≤ C * ‖v‖ ^ 2) :
    ConcaveOn ℝ univ (fun x => r x - (C/2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  let v := y-x
  let line := fun t : ℝ => x + t • v
  let k := fun t => r (line t) - (C/2) *
    (‖x‖ ^ 2 + 2 * t * inner ℝ x v + t ^ 2 * ‖v‖ ^ 2)
  let k' := fun t => directional v r (line t) -
    (C/2) * (2 * inner ℝ x v + 2 * t * ‖v‖ ^ 2)
  have hl (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id t).smul_const v).const_add x
  have h₁ (t : ℝ) : HasDerivAt k (k' t) t := by
    have h := ((hr.differentiable (by norm_num) (line t)).hasFDerivAt).comp_hasDerivAt t (hl t)
    have hlin := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (inner ℝ x v)
    have hsq := ((hasDerivAt_id t).pow 2).mul_const (‖v‖ ^ 2)
    have hq : HasDerivAt (fun u : ℝ => (C/2) *
        (‖x‖ ^ 2 + 2 * u * inner ℝ x v + u ^ 2 * ‖v‖ ^ 2))
        ((C/2) * (2 * 1 * inner ℝ x v + 2 * t ^ (2 - 1 : ℕ) * 1 * ‖v‖ ^ 2)) t :=
      ((hlin.const_add (‖x‖ ^ 2)).add hsq).const_mul (C/2)
    have he : (C/2) * (2 * 1 * inner ℝ x v + 2 * t ^ (2 - 1 : ℕ) * 1 * ‖v‖ ^ 2) =
        (C/2) * (2 * inner ℝ x v + 2 * t * ‖v‖ ^ 2) := by norm_num
    rw [he] at hq
    exact h.sub hq
  have h₂ (t : ℝ) : HasDerivAt k'
      (directional v (directional v r) (line t) - C * ‖v‖ ^ 2) t := by
    have h := (((directional_cd v hr).differentiable (by norm_num) (line t)).hasFDerivAt
      ).comp_hasDerivAt t (hl t)
    have hlin := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (‖v‖ ^ 2)
    have hq : HasDerivAt (fun u : ℝ => (C/2) * (2 * inner ℝ x v + 2 * u * ‖v‖ ^ 2))
        ((C/2) * (2 * 1 * ‖v‖ ^ 2)) t :=
      (hlin.const_add (2 * inner ℝ x v)).const_mul (C/2)
    have he : (C/2) * (2 * 1 * ‖v‖ ^ 2) = C * ‖v‖ ^ 2 := by ring
    rw [he] at hq
    exact h.sub hq
  have hder : deriv k = k' := funext fun t => (h₁ t).deriv
  have hc : ConcaveOn ℝ univ k := by
    apply concaveOn_univ_of_deriv2_nonpos (fun t => (h₁ t).differentiableAt)
    · rw [hder]
      exact fun t => (h₂ t).differentiableAt
    · intro t
      change deriv (deriv k) t ≤ 0
      rw [hder, (h₂ t).deriv]
      exact sub_nonpos.mpr (hh v (line t))
  have hk (t : ℝ) : k t = r (line t) - (C/2) * ‖line t‖ ^ 2 := by
    dsimp [k, line]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h0 : line 0 = x := by simp [line]
  have h1 : line 1 = y := by simp [line, v]
  have hm : line b = a • x + b • y := by
    have he : 1-b = a := by linarith
    calc
      line b = (1-b) • x + b • y := by
        dsimp [line, v]
        rw [smul_sub, sub_smul, one_smul]
        abel
      _ = _ := by rw [he]
  have h := hc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, hk, h0, h1, hm] using h

lemma smooth_swapped {n : ℕ} (f g : Space n → ℝ) (x : Space n) :
    smooth f g x = ∫ y, g y * f (x-y) := by
  rw [smooth_apply, ← integral_sub_left_eq_self (fun y => g y * f (x-y)) volume x]
  congr 1
  funext y
  simp [mul_comm]

end OMA.Mo208155

open OMA.Mo208155

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_208155.main := by
  intro n f lam hconv hlam ht
  have hf : Continuous f := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  let q := fun u : Space n => (lam/2) * ‖u‖ ^ 2
  let K := a * q x + b * q y - q z
  let J := fun w : Space n => a * f (x-w) + b * f (y-w) - f (z-w) - K
  by_contra! h
  have hJ : Continuous J := by unfold J; fun_prop
  have hJ0 : 0 < J 0 := by
    dsimp [J, K, q, z]
    simp only [sub_zero]
    change f (a • x + b • y) - lam / 2 * ‖a • x + b • y‖ ^ 2 <
      a * (f x - lam / 2 * ‖x‖ ^ 2) + b * (f y - lam / 2 * ‖y‖ ^ 2) at h
    linarith
  obtain ⟨ε, hε, hpos⟩ := Metric.eventually_nhds_iff.mp
    (hJ.continuousAt.eventually (lt_mem_nhds hJ0))
  let p : ContDiffBump (0 : Space n) :=
    ⟨ε/2, ε, by linarith, by linarith⟩
  let g : Space n → ℝ := fun w => p w ^ 2
  let m : ℝ := ∫ w, g w
  have hpc : ContDiff ℝ 2 (p : Space n → ℝ) := p.contDiff (n := 2)
  have hgc : ContDiff ℝ 2 g := hpc.pow 2
  have hgs : HasCompactSupport g := p.hasCompactSupport.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hp0 : p (0 : Space n) = 1 :=
    p.one_of_mem_closedBall (by simpa using p.rIn_pos.le)
  have hpJ : 0 < ∫ w, g w * J w := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space n))
    · exact hgc.continuous.mul hJ
    · exact (hgc.continuous.mul hJ).integrable_of_hasCompactSupport hgs.mul_right
    · intro w
      by_cases hw : p w = 0
      · simp [g, hw]
      · have hw' : w ∈ Function.support (p : Space n → ℝ) := hw
        rw [p.support_eq] at hw'
        exact mul_nonneg (sq_nonneg _) (hpos hw').le
    · simpa [g, hp0] using hJ0.ne'
  have hcc := concave_of_directional (smooth_cd hf hgc hgs) (lam*m)
    (smooth_bound hf hpc p.hasCompactSupport ht)
  have hle := hcc.2 (mem_univ x) (mem_univ y) ha hb hab
  change a * (smooth f g x - (lam*m/2) * ‖x‖ ^ 2) +
      b * (smooth f g y - (lam*m/2) * ‖y‖ ^ 2) ≤
      smooth f g z - (lam*m/2) * ‖z‖ ^ 2 at hle
  have hi (u : Space n) : Integrable (fun w => g w * f (u-w)) :=
    (hgc.continuous.mul (hf.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hgs.mul_right
  have hgi := hgc.continuous.integrable_of_hasCompactSupport hgs (μ := volume)
  have he (w : Space n) : g w * J w =
      (a * (g w * f (x-w)) + b * (g w * f (y-w)) - g w * f (z-w)) - K * g w := by
    dsimp [J]
    ring
  simp_rw [he] at hpJ
  have hiA : Integrable (fun w => a * (g w * f (x-w))) := (hi x).const_mul a
  have hiB : Integrable (fun w => b * (g w * f (y-w))) := (hi y).const_mul b
  have hiAB : Integrable (fun w => a * (g w * f (x-w)) + b * (g w * f (y-w))) :=
    hiA.add hiB
  have hiABZ : Integrable (fun w => a * (g w * f (x-w)) + b * (g w * f (y-w)) -
      g w * f (z-w)) := hiAB.sub (hi z)
  have hiK : Integrable (fun w => K * g w) := hgi.const_mul K
  rw [integral_sub hiABZ hiK, integral_sub hiAB (hi z), integral_add hiA hiB] at hpJ
  simp_rw [integral_const_mul, ← smooth_swapped] at hpJ
  change 0 < a * smooth f g x + b * smooth f g y - smooth f g z - K*m at hpJ
  dsimp [K, q] at hpJ
  linarith
