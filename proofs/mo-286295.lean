import OMAStatements.S_mo_286295
namespace OMAProof_mo_286295
open OMA.S_mo_286295 MeasureTheory Filter Set Topology
noncomputable section

lemma powZero {q : ℝ} (h : 0 < q) : Tendsto (fun x : ℝ => x^q) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow h.ne'] using
    (Real.continuous_rpow_const h.le).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto

lemma decays (H d : ℝ) (hu : H < 1) (hd : 0 < d) :
    Tendsto (rho H d) (𝓝[>] 0) (𝓝 0) := by
  let p := 2*H
  let f := fun x : ℝ => (d+x)^p + (d-x)^p - 2*d^p
  let g := fun x : ℝ => (1*p*(d+x)^(p-1)) + (-1*p*(d-x)^(p-1))
  have der : ∀ x, 0 ≤ x → x < d → HasDerivAt f (g x) x := by
    intro x hx hx'
    exact ((((hasDerivAt_id' x).const_add d).rpow_const (p := p)
      (Or.inl (by dsimp; linarith))).add (((hasDerivAt_id' x).const_sub d).rpow_const (p := p)
      (Or.inl (by dsimp; linarith)))).sub_const _
  have dg : DifferentiableAt ℝ g 0 := by
    unfold g
    have hp : d + 0 ≠ 0 := by linarith
    have hm : d - 0 ≠ 0 := by linarith
    fun_prop (disch := first | left; assumption | linarith)
  have g0 : g 0 = 0 := by simp [g]
  have f0 : f 0 = 0 := by simp [f]; ring
  let C := |deriv g 0| + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have ev : ∀ᶠ x in 𝓝[>] (0:ℝ), |g x| ≤ C*x := by
    filter_upwards [dg.hasDerivAt.tendsto_slope_zero_right.abs.eventually_le_const
      (show |deriv g 0| < C by unfold C; linarith),self_mem_nhdsWithin]
      with x hx hx0
    change 0 < x at hx0
    simpa [g0,abs_mul,abs_inv,abs_of_pos hx0,inv_mul_le_iff₀ hx0,mul_comm] using hx
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  have upper := (powZero (show 0 < 2 - 2*H by linarith)).const_mul (C/2)
  rw [mul_zero] at upper
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (lt_min hε hd))] with x hx hx'
  change 0 < x at hx
  have hxd := (lt_min_iff.mp hx').2
  have b := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := g) (C := C*x)
    (a := 0) (b := x)
    (fun y hy => (der y hy.1 (hy.2.trans_lt hxd)).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      obtain he|he := hy.1.eq_or_lt
      · simp [← he,g0,mul_nonneg hc hx.le]
      · have hb := hball (y := y) (by rw [Real.dist_eq,sub_zero,abs_of_pos he];exact hy.2.trans (lt_min_iff.mp hx').1) (show y ∈ Ioi (0:ℝ) from he)
        exact hb.trans (mul_le_mul_of_nonneg_left hy.2.le hc)) x ⟨hx.le,le_rfl⟩
  rw [sub_zero, Real.norm_eq_abs]
  change |f x / (2*x^(2*H))| ≤ _
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*x^(2*H)),Real.rpow_sub hx,
    Real.rpow_two,div_le_iff₀ (by positivity)]
  rw [f0,sub_zero,sub_zero,Real.norm_eq_abs] at b
  refine b.trans (le_of_eq ?_)
  have hpos := Real.rpow_pos_of_pos hx (2*H)
  field_simp


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B D : Path Ω} {H : ℝ}

lemma measInc {Y : Path Ω} (hy : Measurable (Function.uncurry Y)) (h : ℝ) :
    Measurable (Function.uncurry (inc Y h)) :=
  (hy.comp (show Measurable (fun z : ℝ × Ω => (z.1+h,z.2)) by fun_prop)).sub hy

lemma measSg {Y : Path Ω} (hy : Measurable (Function.uncurry Y)) (h : ℝ) :
    Measurable (Function.uncurry (sg Y h)) :=
  (show Measurable sign from Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const)).comp (measInc hy h)

omit [MeasurableSpace Ω] in
lemma unit (Y : Path Ω) (h s : ℝ) (ω : Ω) : |sg Y h s ω| ≤ 1 := by
  unfold sg sign
  split_ifs <;> norm_num

lemma signChange (a b t : ℝ) (ha : t < |a|) (hb : |b| ≤ t) : sign (a+b) = sign a := by
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  rcases lt_abs.mp ha with h|h
  · rw [sign, if_pos (by linarith), sign, if_pos (by linarith)]
  · rw [sign, if_neg (by linarith), if_pos (by linarith), sign, if_neg (by linarith),
      if_pos (by linarith)]

lemma perturb (hB : IncrementLaws μ B H) (hu : H < 1) (hD : Measurable (Function.uncurry D))
    (s : ℝ) (hs : 0 ≤ s) (hd : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun t => D t ω) s) :
    Tendsto (fun h => ∫ ω, |sg (B+D) h s ω - sg B h s ω| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hY : Measurable (Function.uncurry (B+D)) := hB.measurable.add hD
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 5
  have hδ : 0 < δ := by unfold δ; positivity
  let bad := fun h : ℝ => {ω | δ * h^H ≤ |inc D h s ω|}
  have mb : ∀ h, MeasurableSet (bad h) := fun h =>
    measurableSet_le measurable_const ((measInc hD h).comp measurable_prodMk_left).norm
  have vanish : Tendsto (fun h => μ.real (bad h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have v := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0:ℝ))
      (F := fun h => (bad h).indicator (1 : Ω → ℝ)) (f := fun _ => 0) (fun _ => 1)
      (Eventually.of_forall fun h => (measurable_const.indicator (mb h)).aestronglyMeasurable)
      (Eventually.of_forall fun h => Eventually.of_forall fun ω => by
        by_cases hb : ω ∈ bad h <;> simp [hb]) (integrable_const _) (by
        filter_upwards [hd] with ω hω
        have lim : Tendsto (fun h => inc D h s ω / h^H) (𝓝[>] 0) (𝓝 0) := by
          have l := hω.hasDerivAt.tendsto_slope_zero_right.mul (powZero (show 0 < 1-H by linarith))
          rw [mul_zero] at l
          apply l.congr'
          filter_upwards [self_mem_nhdsWithin] with h hh
          change 0 < h at hh
          rw [Real.rpow_sub hh,Real.rpow_one,smul_eq_mul]
          unfold inc
          field_simp
        apply tendsto_const_nhds.congr'
        filter_upwards [lim.abs.eventually (gt_mem_nhds (by simpa using hδ : |(0:ℝ)| < δ)),
          self_mem_nhdsWithin] with h he hh
        change 0 < h at hh
        rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos hh H),
          div_lt_iff₀ (Real.rpow_pos_of_pos hh H)] at he
        exact (indicator_of_notMem (show ω ∉ bad h from not_le.mpr he) _).symm)
    simpa only [integral_indicator_one (mb _),integral_zero] using v
  filter_upwards [vanish.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin] with h hv hh
  change 0 < h at hh
  let small := {ω | |inc B h s ω| ≤ δ * h^H}
  have ms : MeasurableSet small :=
    measurableSet_le ((measInc hB.measurable h).comp measurable_prodMk_left).norm measurable_const
  have hs' : μ.real small ≤ δ := hB.small s hs h δ hh hδ
  let err := fun ω => |sg (B+D) h s ω - sg B h s ω|
  have eb : ∀ ω, err ω ≤ 2 := fun ω => (abs_sub _ _).trans
    (by linarith [unit (B+D) h s ω,unit B h s ω])
  have em : Measurable err := ((measSg hY h).comp measurable_prodMk_left |>.sub
    ((measSg hB.measurable h).comp measurable_prodMk_left)).norm
  have ei : Integrable err μ := Integrable.of_bound em.aestronglyMeasurable 2
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs, err] using eb ω)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hi := (integrable_const (μ := μ) (2:ℝ)).indicator (ms.union (mb h))
  have hb : err ≤ (small ∪ bad h).indicator (fun _ => (2:ℝ)) := by
    intro ω
    by_cases he : ω ∈ small ∪ bad h
    · rw [indicator_of_mem he]; exact eb ω
    rw [indicator_of_notMem he]
    have hn := not_or.mp he
    have hinc : inc (B+D) h s ω = inc B h s ω + inc D h s ω := by
      simp only [inc,Pi.add_apply];ring
    simp only [err,sg,hinc,signChange _ _ (δ*h^H) (lt_of_not_ge hn.1)
      (le_of_not_ge hn.2),sub_self,abs_zero,le_refl]
  apply lt_of_le_of_lt (integral_mono ei hi hb)
  rw [integral_indicator_const _ (ms.union (mb h)),smul_eq_mul]
  have u := measureReal_union_le (μ := μ) small (bad h)
  change μ.real (bad h) < δ at hv
  unfold δ at *
  linarith


lemma bdint {f : Ω → ℝ} {C : ℝ} (hf : Measurable f)
    (hb : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)

lemma pairLimit (hB : IncrementLaws μ B H) (hu : H < 1)
    (hD : Measurable (Function.uncurry D))
    (hd : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun t => D t ω) s)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hne : s ≠ t) :
    Tendsto (fun h => ∫ ω, sg (B+D) h s ω * sg (B+D) h t ω ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hY : Measurable (Function.uncurry (B+D)) := hB.measurable.add hD
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have bound := ((decays H _ hu hp).abs.add (perturb hB hu hD s hs (hd s hs))).add
    (perturb hB hu hD t ht (hd t ht))
  rw [abs_zero,zero_add,add_zero] at bound
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ bound
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hp)] with h hh hl
  let a := sg (B+D) h
  let b := sg B h
  have ia : Integrable (fun ω => a s ω * a t ω) μ :=
    bdint (((measSg hY h).comp measurable_prodMk_left).mul
      ((measSg hY h).comp measurable_prodMk_left)) (C := 1*1) (fun ω => by
        rw [abs_mul];exact mul_le_mul (unit _ _ _ _) (unit _ _ _ _) (abs_nonneg _) zero_le_one)
  have ib : Integrable (fun ω => b s ω * b t ω) μ :=
    bdint (((measSg hB.measurable h).comp measurable_prodMk_left).mul
      ((measSg hB.measurable h).comp measurable_prodMk_left)) (C := 1*1) (fun ω => by
        rw [abs_mul];exact mul_le_mul (unit _ _ _ _) (unit _ _ _ _) (abs_nonneg _) zero_le_one)
  have ie (u : ℝ) : Integrable (fun ω => |a u ω - b u ω|) μ :=
    bdint (((measSg hY h).comp measurable_prodMk_left).sub
      ((measSg hB.measurable h).comp measurable_prodMk_left)).norm (C := 2) (fun ω => by
        rw [abs_abs];exact (abs_sub _ _).trans (by
          unfold a b
          linarith [unit (B+D) h u ω,unit B h u ω]))
  have tri : |(∫ ω, a s ω * a t ω ∂μ) - (∫ ω, b s ω * b t ω ∂μ)| ≤
      (∫ ω, |a s ω-b s ω| ∂μ) + ∫ ω, |a t ω-b t ω| ∂μ := by
    rw [← integral_sub ia ib, ← Real.norm_eq_abs, ← integral_add (ie s) (ie t)]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (ia.sub ib).norm ((ie s).add (ie t)) ?_)
    intro ω
    simp only [Real.norm_eq_abs]
    rw [show a s ω * a t ω - b s ω * b t ω =
      (a s ω - b s ω)*a t ω + b s ω*(a t ω - b t ω) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (unit _ _ _ _))
      (mul_le_of_le_one_left (abs_nonneg _) (unit _ _ _ _))
  have hb := hB.pair s t hs ht h hh hl
  unfold a b at tri
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp tri).1,(abs_le.mp tri).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]

end
end OMAProof_mo_286295

open OMAProof_mo_286295 OMA.S_mo_286295 MeasureTheory Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_286295.main := by
  intro Ω _ μ _ B D H _ hu hB hD hd T _
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hY : Measurable (Function.uncurry (B+D)) := hB.measurable.add hD
  let f := fun (h : ℝ) (z : ℝ × ℝ) (ω : Ω) => sg (B+D) h z.1 ω * sg (B+D) h z.2 ω
  have hm (h : ℝ) : Measurable (Function.uncurry (f h)) := by
    exact ((measSg hY h).comp ((measurable_fst.fst).prodMk measurable_snd)).mul
      ((measSg hY h).comp ((measurable_fst.snd).prodMk measurable_snd))
  have hb (h : ℝ) (z : ℝ × ℝ) (ω : Ω) : ‖f h z ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,show f h z ω = _ * _ from rfl,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (unit _ _ _ _) |>.trans (unit _ _ _ _)
  have eq (h : ℝ) : (∫ ω, (X (B+D) h T ω)^2 ∂μ) =
      ∫ z, ∫ ω, f h z ω ∂μ ∂(ν.prod ν) := by
    rw [integral_integral_swap (Integrable.of_bound (μ := (ν.prod ν).prod μ)
      (hm h).aestronglyMeasurable 1 (Eventually.of_forall fun p => hb h p.1 p.2))]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    change X (B+D) h T ω ^ 2 = ∫ z, f h z ω ∂(ν.prod ν)
    rw [sq]
    exact (integral_prod_mul (μ := ν) (ν := ν) (fun s => sg (B+D) h s ω)
      (fun s => sg (B+D) h s ω)).symm
  simp_rw [eq]
  have apos : ∀ᵐ s ∂ν, 0 ≤ s :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs => hs.1
  have lim : ∀ᵐ z ∂(ν.prod ν), Tendsto (fun h => ∫ ω, f h z ω ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    have off : ∀ᵐ z ∂(ν.prod ν), 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ≠ z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (by
        exact (measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_eq_fun measurable_fst measurable_snd).compl))).mpr
      filter_upwards [apos] with s hs
      have hn : ∀ᵐ t ∂ν, s ≠ t := by
        rw [ae_iff]
        simp
      filter_upwards [apos,hn] with t ht he
      exact ⟨hs,ht,he⟩
    filter_upwards [off] with z hz
    exact pairLimit hB hu hD hd _ _ hz.1 hz.2.1 hz.2.2
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (μ := ν.prod ν)
      (F := fun h z => ∫ ω, f h z ω ∂μ) (f := fun _ => (0:ℝ)) (fun _ => 1)
      (Eventually.of_forall fun h => (hm h).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (Eventually.of_forall fun h => Eventually.of_forall fun z => by
        simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f h z)
          (Eventually.of_forall (hb h z))) (integrable_const _) lim

