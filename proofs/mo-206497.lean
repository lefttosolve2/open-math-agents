import OMAStatements.S_mo_206497

/-!
Lozio. Construct the continuous square-summable force and the isometric
oscillations. Conjugate the integral equation by exponential weights to
make the Volterra operator a strict contraction on any finite interval.
-/

open OMA.S_mo_206497 Set Filter Topology MeasureTheory
open scoped NNReal

namespace Lozio

lemma mem {f : Mode → ℂ} : Memℓp f 2 ↔ Summable (fun j => ‖f j‖ ^ 2) := by
  simpa using (memℓp_gen_iff (E := fun _ : Mode => ℂ) (f := f)
    (by norm_num : 0 < (2:ENNReal).toReal))

lemma sums (x : H) : Summable (fun j => ‖x j‖ ^ 2) :=
  mem.mp (lp.memℓp x)

lemma normid (x : H) : ‖x‖^2 = ∑' j, ‖x j‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) x

lemma cont {F : ℝ → H} {a : Mode → ℝ} (hf : ∀ j, Continuous fun s => F s j)
    (hs : Summable (fun j => a j ^ 2)) (hb : ∀ t j, ‖F t j‖ ≤ a j) :
    Continuous F := by
  rw [continuous_iff_continuous_dist]
  have h : Continuous (fun t : ℝ × ℝ => ∑' j, ‖F t.1 j - F t.2 j‖ ^ 2) := by
    refine continuous_tsum (f := fun j (t : ℝ × ℝ) => ‖F t.1 j - F t.2 j‖ ^ 2)
      (fun j => (((hf j).comp continuous_fst).sub ((hf j).comp continuous_snd)).norm.pow 2)
      (hs.mul_left 4) ?_
    intro j t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have he := (norm_sub_le (F t.1 j) (F t.2 j)).trans (add_le_add (hb t.1 j) (hb t.2 j))
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
  apply h.sqrt.congr
  intro t
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (F t.1 - F t.2)),normid]
  rfl

lemma force (f : ℝ → Mode → ℂ) (M : ℝ) (hf : ∀ j, Continuous fun t => f t j)
    (hb : ∀ t j, ‖f t j‖ ≤ M / (((j.1:ℝ)+1)*((j.2:ℝ)+1))) :
    ∃ g : C(ℝ,H), ∀ t j, g t j = f t j := by
  let a := fun j : Mode => M / (((j.1:ℝ)+1)*((j.2:ℝ)+1))
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    simpa [Real.rpow_two, sq_abs] using h
  have ha : Summable (fun j => a j ^ 2) := by
    have h0 : 0 ≤ (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := fun _ => by positivity
    apply ((hs.mul_of_nonneg hs h0 h0).mul_left (M^2)).congr
    intro j
    simp [a, mul_pow, div_eq_mul_inv, mul_comm]
  have hm (t : ℝ) : Memℓp (f t) 2 := mem.mpr <| Summable.of_nonneg_of_le
    (fun j => sq_nonneg _) (fun j => pow_le_pow_left₀ (norm_nonneg _) (hb t j) 2) ha
  let g : ℝ → H := fun t => ⟨f t,hm t⟩
  exact ⟨⟨g,cont (F := g) hf ha hb⟩,fun _ _ => rfl⟩

lemma phase_norm (ω : Mode → ℝ) (s : ℝ) (j : Mode) : ‖phase ω s j‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

noncomputable def S (ω : Mode → ℝ) (t : ℝ) (x : H) : H :=
  ⟨fun j => phase ω t j * x j, mem.mpr (by simpa only [norm_mul,phase_norm,one_mul] using sums x)⟩

lemma iso (ω : Mode → ℝ) (t : ℝ) (x y : H) :
    dist (S ω t x) (S ω t y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),normid,normid]
  apply tsum_congr
  intro j
  change ‖phase ω t j * x j - phase ω t j * y j‖ ^ 2 = ‖x j - y j‖ ^ 2
  rw [← mul_sub,norm_mul,phase_norm,one_mul]

lemma strong (ω : Mode → ℝ) : Continuous (Function.uncurry (S ω)) := by
  have h (x : H) : Continuous (fun t => S ω t x) := by
    apply cont (a := fun j => ‖x j‖) _ (sums x)
    · intro t j
      change ‖phase ω t j * x j‖ ≤ _
      rw [norm_mul,phase_norm,one_mul]
    · intro j
      change Continuous (fun t : ℝ => phase ω t j * x j)
      unfold phase
      fun_prop
  rw [Metric.continuous_iff]
  rintro ⟨t,x⟩ ε hp
  obtain ⟨δ,hd,hδ⟩ := Metric.continuous_iff.mp (h x) t (ε/2) (half_pos hp)
  refine ⟨min δ (ε/2),lt_min hd (half_pos hp),?_⟩
  rintro ⟨s,y⟩ hsy
  rw [Prod.dist_eq] at hsy
  have h1 : dist s t < δ := (le_max_left _ _).trans_lt (lt_min_iff.mp hsy).1
  have h2 : dist y x < ε/2 := (le_max_right _ _).trans_lt (lt_min_iff.mp hsy).2
  apply lt_of_le_of_lt (dist_triangle (S ω s y) (S ω s x) (S ω t x))
  rw [iso]
  linarith [hδ s h1]

variable {T : ℝ} (hT : 0 ≤ T) (τ : ℝ) (ω : Mode → ℝ)
  (B : H →L[ℝ] H) (a : H) (g : C(ℝ,H))

lemma prim {f : ℝ → H} (hc : Continuous f) :
    Continuous (fun t => ∫ s in (0:ℝ)..t, f s) :=
  continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

noncomputable def drive (t : ℝ) := S ω (-t) (g t)

lemma drive_cont : Continuous (drive ω g) :=
  (strong ω).comp (continuous_id.neg.prodMk g.continuous)

noncomputable def response (z : Path T) (s : ℝ) :=
  S ω (-s) (B (S ω s (z (projIcc 0 T hT s))))

lemma resp_cont (z : Path T) : Continuous (response hT ω B z) :=
  (strong ω).comp (continuous_id.neg.prodMk (B.continuous.comp
    ((strong ω).comp (continuous_id.prodMk (z.continuous.comp continuous_projIcc)))))

noncomputable def step (z : Path T) : Path T :=
  ⟨fun t => a + (∫ s in (0:ℝ)..min (t:ℝ) τ, drive ω g s) +
    (∫ s in (0:ℝ)..(t:ℝ), response hT ω B z s),
    (continuous_const.add ((prim (drive_cont ω g)).comp
      (continuous_subtype_val.min continuous_const))).add
      ((prim (resp_cont hT ω B z)).comp continuous_subtype_val)⟩

noncomputable def scale (k : ℝ) (z : Path T) : Path T :=
  ⟨fun t => Real.exp (k*(t:ℝ)) • z t,by fun_prop⟩

lemma cancel (k : ℝ) (z : Path T) : scale (-k) (scale k z) = z := by
  ext t : 1
  change Real.exp (-k*(t:ℝ)) • Real.exp (k*(t:ℝ)) • z t = z t
  rw [smul_smul,← Real.exp_add,show -k*(t:ℝ) + k*t = 0 by ring,Real.exp_zero,one_smul]

lemma scdist (k : ℝ) (z w : Path T) (t : Icc (0:ℝ) T) :
    dist (scale k z t) (scale k w t) = Real.exp (k*t) * dist (z t) (w t) := by
  change dist (Real.exp (k*(t:ℝ)) • z t) (Real.exp (k*(t:ℝ)) • w t) = _
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),dist_eq_norm]

noncomputable def rate (B : H →L[ℝ] H) := 2*‖B‖ + 1

lemma rate_pos : 0 < rate B := by unfold rate; positivity

noncomputable def pic (z : Path T) : Path T :=
  scale (-(rate B)) (step hT τ ω B a g (scale (rate B) z))

lemma int_bound (k t d : ℝ) (hk : 0 < k) (_ht : 0 ≤ t) (hd : 0 ≤ d)
    (hB : 2*‖B‖ ≤ k) :
    Real.exp (-k*t) * (∫ s in (0:ℝ)..t, ‖B‖ * (Real.exp (k*s) * d)) ≤ 1/2 * d := by
  have he (s : ℝ) : HasDerivAt (fun x => Real.exp (k*x) / k) (Real.exp (k*s)) s := by
    convert (((hasDerivAt_id' s).const_mul k).exp.div_const k) using 1 <;> try rfl
    field_simp
  have h : (∫ s in (0:ℝ)..t, Real.exp (k*s)) = Real.exp (k*t)/k - 1/k := by
    rw [intervalIntegral.integral_deriv_eq_sub' (fun x => Real.exp (k*x) / k)
      (funext fun s => (he s).deriv) (fun s _ => (he s).differentiableAt)
      (by fun_prop),mul_zero,Real.exp_zero]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,h]
  apply le_trans (b := Real.exp (-k*t) * (‖B‖ * (Real.exp (k*t) / k * d)))
  · gcongr
    exact sub_le_self _ (by positivity)
  rw [neg_mul,Real.exp_neg]
  field_simp
  nlinarith

lemma improve (z w : Path T) :
    dist (pic hT τ ω B a g z) (pic hT τ ω B a g w) ≤ 1/2 * dist z w := by
  let k := rate B
  have hk : 0 < k := rate_pos B
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  unfold pic
  rw [scdist, dist_eq_norm]
  let Z := scale k z
  let W := scale k w
  change Real.exp (-k*(t:ℝ)) * ‖(_ + ∫ s in (0:ℝ)..(t:ℝ), response hT ω B Z s) -
    (_ + ∫ s in (0:ℝ)..(t:ℝ), response hT ω B W s)‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    ((resp_cont hT ω B Z).intervalIntegrable _ _)
    ((resp_cont hT ω B W).intervalIntegrable _ _)]
  apply le_trans _ (int_bound B k t (dist z w) hk t.property.1 dist_nonneg
    (by unfold k rate; linarith))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply intervalIntegral.norm_integral_le_of_norm_le t.property.1 _
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  apply Filter.Eventually.of_forall
  intro s hs
  let i := projIcc 0 T hT s
  have hh : (i:ℝ) = s := by
    unfold i
    rw [coe_projIcc, min_eq_right (hs.2.trans t.property.2), max_eq_right hs.1.le]
  change ‖S ω (-s) (B (S ω s (Z i))) - S ω (-s) (B (S ω s (W i)))‖ ≤ _
  rw [← dist_eq_norm,iso,dist_eq_norm,← map_sub]
  apply (B.le_opNorm _).trans
  rw [← dist_eq_norm, iso]
  unfold Z W
  rw [scdist,hh]
  gcongr
  exact ContinuousMap.dist_apply_le_dist i

lemma contracts : ContractingWith (1/2 : ℝ≥0) (pic hT τ ω B a g) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro z w
  simpa using improve hT τ ω B a g z w

lemma to_fixed (z : Path T) (hz : Mild hT τ (S ω) B a g z) :
    Function.IsFixedPt (pic hT τ ω B a g) (scale (-(rate B)) z) := by
  have e : scale (rate B) (scale (-(rate B)) z) = z := by
    simpa using cancel (-(rate B)) z
  unfold Function.IsFixedPt pic
  rw [e, show step hT τ ω B a g z = z from ContinuousMap.ext fun t => (hz t).symm]

lemma solves : ∃! z : Path T, Mild hT τ (S ω) B a g z := by
  let Hc := contracts hT τ ω B a g
  let y := ContractingWith.fixedPoint _ Hc
  have h : pic hT τ ω B a g y = y := Hc.fixedPoint_isFixedPt
  have he (z : Path T) : scale (rate B) (scale (-(rate B)) z) = z := by
    simpa using cancel (-(rate B)) z
  refine ⟨scale (rate B) y,?_,?_⟩
  · have hstep : step hT τ ω B a g (scale (rate B) y) = scale (rate B) y := by
      conv_rhs => rw [← h]
      exact (he _).symm
    exact fun t => DFunLike.congr_fun hstep.symm t
  · intro z hz
    have hu : scale (-(rate B)) z = y := Hc.fixedPoint_unique (to_fixed hT τ ω B a g z hz)
    rw [← hu, he]

lemma data_bound (b : H) (h : C(ℝ,H)) (C : ℝ) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hgh : ∀ s ∈ Icc 0 τ, dist (g s) (h s) ≤ C) (z : Path T) :
    dist (pic hT τ ω B a g z) (pic hT τ ω B b h z) ≤ dist a b + C * τ := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  unfold pic
  rw [scdist]
  have hx : Real.exp (-rate B * (t:ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos B).le)
      t.property.1)
  apply (mul_le_of_le_one_left dist_nonneg hx).trans
  let r := min (t:ℝ) τ
  let Y := scale (rate B) z
  change dist (a + (∫ s in (0:ℝ)..r, drive ω g s) + (∫ s in (0:ℝ)..(t:ℝ), response hT ω B Y s))
    (b + (∫ s in (0:ℝ)..r, drive ω h s) + (∫ s in (0:ℝ)..(t:ℝ), response hT ω B Y s)) ≤ _
  rw [dist_add_right]
  apply (dist_add_add_le _ _ _ _).trans
  apply add_le_add le_rfl
  rw [dist_eq_norm,← intervalIntegral.integral_sub
    ((drive_cont ω g).intervalIntegrable _ _) ((drive_cont ω h).intervalIntegrable _ _)]
  have hr : 0 ≤ r := le_min t.property.1 hτ
  have hr' : r ≤ τ := min_le_right _ _
  apply le_trans (b := C * |r-(0:ℝ)|)
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hr] at hs
    rw [← dist_eq_norm,drive,drive,iso]
    exact hgh s ⟨hs.1.le,hs.2.trans hr'⟩
  · rw [sub_zero, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hr' hC

lemma stable (b : H) (h : C(ℝ,H)) (z w : Path T) (C : ℝ) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hgh : ∀ s ∈ Icc 0 τ, dist (g s) (h s) ≤ C)
    (hz : Mild hT τ (S ω) B a g z) (hw : Mild hT τ (S ω) B b h w) :
    dist z w ≤ 2 * Real.exp ((2*‖B‖ + 1)*T) * (dist a b + C * τ) := by
  let k := rate B
  let Z := scale (-k) z
  let W := scale (-k) w
  have bound : dist Z W ≤ 2 * (dist a b + C * τ) := by
    have e : pic hT τ ω B a g Z = Z := to_fixed hT τ ω B a g z hz
    have f : pic hT τ ω B b h W = W := to_fixed hT τ ω B b h w hw
    have d := dist_triangle (pic hT τ ω B a g Z) (pic hT τ ω B a g W) (pic hT τ ω B b h W)
    rw [e,f] at d
    have v := improve hT τ ω B a g Z W
    rw [e] at v
    have hdata := data_bound hT τ ω B a g b h C hC hτ hgh W
    rw [f] at hdata
    linarith
  have he (v : Path T) : scale k (scale (-k) v) = v := by simpa using cancel (-k) v
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  calc
    _ = dist (scale k Z t) (scale k W t) := by unfold Z W; rw [he,he]
    _ = _ := scdist _ _ _ _
    _ ≤ Real.exp (k*T) * (2 * (dist a b + C * τ)) := by
      have hk : 0 < k := rate_pos B
      gcongr
      · exact t.property.2
      · exact (ContinuousMap.dist_apply_le_dist t).trans bound
    _ = _ := by unfold k rate; ring

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_206497.main := by
  refine ⟨force,fun ω => ⟨S ω,fun _ _ _ => rfl,strong ω,iso ω,?_⟩⟩
  intro T τ hT hτ _ B
  exact ⟨solves hT τ ω B, fun a b g h z w C hC hgh hz hw =>
    stable hT τ ω B a g b h z w C hC hτ hgh hz hw⟩
