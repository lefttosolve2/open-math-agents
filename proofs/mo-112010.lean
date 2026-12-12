import OMAStatements.S_mo_112010
import Mathlib
open OMA.S_mo_112010

/-! The radial bridge area is strictly convex in one independent Gaussian midpoint. Invert its interval sublevels and differentiate the resulting normal masses. Credit: @seionwon. -/
open Set MeasureTheory ProbabilityTheory Filter OMA.S_mo_112010
open scoped ENNReal NNReal Topology Interval unitInterval
noncomputable section
namespace OMA.P_mo_112010

private theorem continuousBB : Continuous (fun p : Paths × ℝ => brownBridge p.1 p.2) := by
  unfold brownBridge
  fun_prop

private theorem complex_pair (a b : ℝ) : (⟨a,b⟩ : ℂ) = (a:ℂ)+(b:ℂ)*Complex.I := by
  apply Complex.ext <;> simp

private theorem point_cont (x y : ℝ) (D : Data) (z : ℝ) :
    Continuous (fun t => point x y D z t) := by
  have hw (i : Fin 3) : Continuous (brownBridge (D.2.1 i)) := continuousBB.comp (continuous_const.prodMk continuous_id)
  unfold point horizontal transverse OMA.S_mo_112010.residual tent
  simp only [complex_pair]
  fun_prop

private theorem area_meas (x y : ℝ) : Measurable (fun p : Data×ℝ => area x y p.1 p.2) := by
  have hpr (i : Fin 3) : Measurable (fun p : (Data×ℝ)×ℝ => p.1.1.2.1 i) := by fun_prop
  have hm (i : Fin 3) : Measurable (fun p : (Data×ℝ)×ℝ => brownBridge (p.1.1.2.1 i) p.2) :=
    continuousBB.measurable.comp ((hpr i).prodMk measurable_snd)
  have hmid : Measurable nonzeroMid := by exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have ang : Measurable (cosine x y) := by unfold cosine; split <;> fun_prop
  have allm : Measurable (fun p : (Data×ℝ)×ℝ => ‖point x y p.1.1 p.1.2 p.2‖) := by
    have hfixed (i : Fin 3) : Measurable (fun p : (Data×ℝ)×ℝ => brownBridge (p.1.1.2.1 i) (1/2)) :=
      continuousBB.measurable.comp ((hpr i).prodMk measurable_const)
    unfold point horizontal transverse OMA.S_mo_112010.residual tent
    simp only [complex_pair]
    fun_prop
  simp only [area,intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  exact allm.stronglyMeasurable.integral_prod_right'.measurable

private theorem mix_point (x y : ℝ) (D : Data) (u v a b t : ℝ) (hab : a+b=1) :
    point x y D (a*u+b*v) t = a • point x y D u t + b • point x y D v t := by
  apply Complex.ext <;> simp only [point,Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  · linear_combination -(horizontal x y D t)*hab
  · linear_combination -(transverse x y D t)*hab

private theorem transverse_mid (x y : ℝ) (D : Data) : 0 < transverse x y D (1/2) := by
  have h : nonzeroMid D.2.2 ≠ 0 := by unfold nonzeroMid; split <;> simp_all
  have ht : tent (1/2)=1 := by norm_num [tent]
  unfold transverse OMA.S_mo_112010.residual
  simp only [ht,one_mul,sub_self,zero_add]
  apply Real.sqrt_pos.mpr
  positivity

private theorem strict_mix {u v : ℂ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (him : u.im=v.im) (hn : 0<u.im) (hne : u.re ≠ v.re) :
    ‖a • u+b • v‖ < a*‖u‖+b*‖v‖ := by
  have hnot : ¬ SameRay ℝ (a • u) (b • v) := by
    rintro (h | h | ⟨c,d,hc,hd,he⟩)
    · have hi := congrArg Complex.im h
      simp [Complex.real_smul] at hi
      rcases hi with h | h <;> linarith
    · have hi := congrArg Complex.im h
      simp [Complex.real_smul] at hi
      rcases hi with h | h <;> linarith
    · have hi := congrArg Complex.im he
      have hr := congrArg Complex.re he
      simp only [Complex.real_smul,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero,sub_zero] at hi hr
      rw [← him] at hi
      simp only [← mul_assoc] at hi hr
      have eq := mul_right_cancel₀ hn.ne' hi
      rw [← eq] at hr
      exact hne (mul_left_cancel₀ (mul_pos hc ha).ne' hr)
  simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] using norm_add_lt_of_not_sameRay hnot

private theorem area_strict (x y : ℝ) (D : Data) : StrictConvexOn ℝ univ (area x y D) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ hne a b ha hb hab
  let P := point x y D
  have hc (z : ℝ) : Continuous (fun t => ‖P z t‖) := (point_cont _ _ _ _).norm
  change (∫ t in (0:ℝ)..1, ‖P (a*u+b*v) t‖) < a * (∫ t in (0:ℝ)..1, ‖P u t‖) + b*(∫ t in (0:ℝ)..1, ‖P v t‖)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (f:=fun t => a*‖P u t‖) (g:=fun t => b*‖P v t‖)
    ((continuous_const.mul (hc u)).intervalIntegrable _ _) ((continuous_const.mul (hc v)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one (hc _).continuousOn
    (((continuous_const.mul (hc u)).add (continuous_const.mul (hc v))).continuousOn)
  · intro t _
    rw [show P (a*u+b*v) t = _ from mix_point x y D u v a b t hab]
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] using norm_add_le (a • P u t) (b • P v t)
  · refine ⟨1/2,by norm_num,?_⟩
    rw [show P (a*u+b*v) (1/2) = _ from mix_point x y D u v a b _ hab]
    apply strict_mix (u:=point x y D u (1/2)) (v:=point x y D v (1/2)) ha hb rfl (transverse_mid _ _ _)
    simpa [P,point,tent] using hne

private theorem sublevel_compact (x y a : ℝ) (D : Data) : IsCompact {z | area x y D z ≤ a} := by
  let P := point x y D
  have hc (z : ℝ) : Continuous (fun t => ‖P z t‖) := (point_cont _ _ _ _).norm
  have htent : Continuous tent := by unfold tent; fun_prop
  let K := ∫ t in (0:ℝ)..1, tent t
  have hnon (t : ℝ) (ht : t∈Icc 0 1) : 0≤tent t := by
    unfold tent; rw [sub_nonneg, abs_le]; constructor <;> linarith [ht.1,ht.2]
  have hk : 0 < K := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f:=fun _ => (0:ℝ))
      (g:=tent) zero_lt_one continuous_const.continuousOn htent.continuousOn
      (fun t ht => hnon t ⟨ht.1.le,ht.2⟩) ⟨1/2,by norm_num,by norm_num [tent]⟩
    simpa [K] using h
  have bound (z : ℝ) : K*|z| ≤ area x y D z+area x y D 0 := by
    change (∫ t in (0:ℝ)..1, tent t)*|z| ≤ (∫ t in (0:ℝ)..1, ‖P z t‖)+(∫ t in (0:ℝ)..1, ‖P 0 t‖)
    rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono_on zero_le_one ((htent.mul continuous_const).intervalIntegrable _ _)
      (((hc _).add (hc _)).intervalIntegrable _ _)
    intro t ht
    have id : P z t - P 0 t = ((tent t*z : ℝ):ℂ) := by apply Complex.ext <;> simp [P,point]
    have ineq := norm_sub_le (P z t) (P 0 t)
    simpa [id,abs_mul,abs_of_nonneg (hnon t ht)] using ineq
  let M := (a+area x y D 0)/K
  have hsub : {z | area x y D z ≤ a} ⊆ Icc (-M) M := by
    intro z hz
    apply abs_le.mp
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    exact (bound z).trans (by change area x y D z ≤ a at hz; linarith)
  have hac : Continuous (area x y D) := continuousOn_univ.mp ((area_strict x y D).convexOn.continuousOn isOpen_univ)
  exact isCompact_Icc.of_isClosed_subset (isClosed_le hac continuous_const) hsub

private theorem inverse_null {f : ℝ→ℝ} {S B : Set ℝ} {k : ℝ} (hk : 0<k)
    (h : ∀ x∈S, ∀ y∈S, k*|x-y| ≤ |f x-f y|) (hB : volume B=0) :
    volume (S ∩ f ⁻¹' B)=0 := by
  let T := S ∩ f ⁻¹' B
  have hi : InjOn f S := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he,sub_self,abs_zero] at hh
    have : |x-y|≤0 := nonpos_of_mul_nonpos_right hh hk
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  let inv := Function.invFunOn f S
  have hl : LipschitzOnWith (⟨1/k,(one_div_pos.mpr hk).le⟩ : ℝ≥0) inv (f '' T) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [show inv (f x)=x from hi.leftInvOn_invFunOn hx.1,show inv (f y)=y from hi.leftInvOn_invFunOn hy.1]
    simp only [Real.dist_eq,one_div]
    exact (le_inv_mul_iff₀ hk).mpr (h x hx.1 y hy.1)
  have him : volume (f '' T)=0 := measure_mono_null (by rintro _ ⟨x,hx,rfl⟩; exact hx.2) hB
  have hh := hl.hausdorffMeasure_image_le (d:=1) (by norm_num)
  simp only [MeasureTheory.hausdorffMeasure_real,him,mul_zero,nonpos_iff_eq_zero] at hh
  exact measure_mono_null (s:=T) (t:=inv '' (f '' T)) (fun x hx => ⟨f x,⟨x,hx,rfl⟩,hi.leftInvOn_invFunOn hx.1⟩) hh

private theorem right_null {f : ℝ→ℝ} (hc : ConvexOn ℝ univ f) {m : ℝ}
    (hm : ∀ x, m<x → f m<f x) {B : Set ℝ} (hB : volume B=0) :
    volume (Ioi m ∩ f ⁻¹' B)=0 := by
  let b (n : ℕ) := m+1/(n+1:ℝ)
  have hb (n : ℕ) : m<b n := by dsimp [b]; exact lt_add_of_pos_right m (by positivity)
  have part (n : ℕ) : volume (Ici (b n) ∩ f ⁻¹' B)=0 := by
    let k := (f (b n)-f m)/(b n-m)
    have hk : 0<k := div_pos (sub_pos.mpr (hm _ (hb n))) (sub_pos.mpr (hb n))
    apply inverse_null hk _ hB
    have step (x y : ℝ) (hx : b n≤x) (hy : x<y) : k*(y-x) ≤ f y-f x := by
      have h0 := hc.slope_mono_adjacent (Set.mem_univ m) (Set.mem_univ y) ((hb n).trans_le hx) hy
      have h1 : k ≤ (f x-f m)/(x-m) := by
        rcases hx.eq_or_lt with rfl|hlt
        · rfl
        · exact hc.secant_mono_aux2 (Set.mem_univ _) (Set.mem_univ _) (hb n) hlt
      exact (le_div_iff₀ (sub_pos.mpr hy)).mp (h1.trans h0)
    intro x hx y hy
    rcases lt_trichotomy x y with h | rfl | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h.le),abs_sub_comm (f x),← neg_sub]
      simpa only [neg_neg] using (step x y hx h).trans (le_abs_self _)
    · simp
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact (step y x hy h).trans (le_abs_self _)
  apply measure_mono_null (t:=⋃ n, Ici (b n) ∩ f ⁻¹' B) _ (measure_iUnion_null part)
  rintro x ⟨hx,hB⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show m<x from hx))
  exact mem_iUnion.mpr ⟨n,⟨by change m+1/(n+1:ℝ) ≤ x; linarith,hB⟩⟩

private theorem convex_section_null {f : ℝ→ℝ} (hs : StrictConvexOn ℝ univ f)
    (hc : ∀ a, IsCompact {z | f z≤a}) {B : Set ℝ} (hB : volume B=0) : volume (f ⁻¹' B)=0 := by
  have hf : Continuous f := continuousOn_univ.mp (hs.convexOn.continuousOn isOpen_univ)
  obtain ⟨m,hm,hmin⟩ := (hc (f 0)).exists_isMinOn ⟨0,show f 0≤f 0 from le_rfl⟩ hf.continuousOn
  have hall : IsMinOn f univ m := by
    intro z _
    by_cases hz : f z≤f 0
    · exact hmin hz
    · exact (show f m≤f 0 from hm).trans (le_of_not_ge hz)
  have strict (z : ℝ) (hz : z≠m) : f m<f z := by
    refine (hall (Set.mem_univ z)).lt_of_ne ?_
    intro he
    have hmz : IsMinOn f univ z := by intro w hw; rw [←he]; exact hall hw
    exact hz (hs.eq_of_isMinOn hmz hall (Set.mem_univ _) (Set.mem_univ _))
  have hr := right_null hs.convexOn (fun z hz => strict z hz.ne') hB
  have hneg : ConvexOn ℝ univ (fun z : ℝ => f (-z)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simpa only [smul_eq_mul,mul_neg,neg_add] using hs.convexOn.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have hleft := right_null hneg (m:=-m) (fun z hz => by rw [neg_neg]; exact strict _ (by linarith)) hB
  have hL := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.preimage_null hleft
  apply measure_mono_null (t:={m} ∪ (Ioi m ∩ f ⁻¹' B) ∪ ((fun z : ℝ => -z) ⁻¹' (Ioi (-m) ∩ (fun z => f (-z)) ⁻¹' B))) _ (measure_union_null (measure_union_null (measure_singleton m) hr) hL)
  intro z hz
  rcases lt_trichotomy m z with h | rfl | h
  · exact Or.inl (Or.inr ⟨h,hz⟩)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr ⟨neg_lt_neg h,by simpa using hz⟩

private instance : IsProbabilityMeasure normal := by unfold normal; infer_instance
private instance {W : Measure Paths} [IsProbabilityMeasure W] : IsProbabilityMeasure (environment W) := by
  unfold environment
  infer_instance

private theorem section_eq (x y a : ℝ) (D : Data) :
    sectionCDF (area x y D) a = normal {z | area x y D z ≤ a} := by
  classical
  let f := area x y D
  let S := {z | f z≤a}
  have hc : IsCompact S := sublevel_compact x y a D
  have hv : Convex ℝ S := by simpa [S,f] using (area_strict x y D).convexOn.convex_le a
  unfold sectionCDF
  change (if S.Nonempty then normal (Icc (sInf S) (sSup S)) else 0) = normal S
  split_ifs with h
  · apply congrArg normal
    apply Set.Subset.antisymm
    · exact hv.ordConnected.out (hc.sInf_mem h) (hc.sSup_mem h)
    · intro z hz
      exact ⟨(hc.isGLB_sInf h).1 hz,(hc.isLUB_sSup h).1 hz⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]

private theorem area_ac (x y : ℝ) (W : Measure Paths) [IsProbabilityMeasure W] :
    areaLaw x y W ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun B hm hB => ?_
  unfold areaLaw
  rw [Measure.map_apply (area_meas _ _) hm,Measure.prod_apply ((area_meas x y) hm)]
  have hn : normal ≪ volume := gaussianReal_absolutelyContinuous 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)
  have hz (D : Data) : normal ((area x y D) ⁻¹' B)=0 :=
    hn (convex_section_null (area_strict x y D) (fun a => sublevel_compact x y a D) hB)
  change (∫⁻ D, normal ((area x y D) ⁻¹' B) ∂environment W)=0
  simp [hz]

private theorem window_mass (x y l u : ℝ) (W : Measure Paths) [IsProbabilityMeasure W] (h : l≤u) :
    (∫⁻ D, sectionCDF (area x y D) u - sectionCDF (area x y D) l ∂environment W) =
      areaLaw x y W (Ioc l u) := by
  unfold areaLaw
  rw [Measure.map_apply (area_meas x y) measurableSet_Ioc,Measure.prod_apply ((area_meas x y) measurableSet_Ioc)]
  apply lintegral_congr
  intro D
  rw [section_eq,section_eq]
  let f := area x y D
  have hc : Continuous f := continuousOn_univ.mp ((area_strict x y D).convexOn.continuousOn isOpen_univ)
  have incl : {z | f z≤l} ⊆ {z | f z≤u} := fun _ hz => hz.trans h
  have hset : f ⁻¹' Ioc l u = {z | f z≤u} \ {z | f z≤l} := by ext z; simp [and_comm]
  change normal {z | f z≤u} - normal {z | f z≤l} = normal (f ⁻¹' Ioc l u)
  rw [hset,measure_sdiff incl (hc.measurable measurableSet_Iic).nullMeasurableSet (measure_ne_top _ _)]

theorem formula : ∀ (x y : ℝ) (W : Measure Paths), 0≤x → 0≤y → wiener W →
    volume.withDensity (density x y W) = areaLaw x y W ∧ IsProbabilityMeasure (areaLaw x y W) := by
  intro x y W _ _ hW
  have := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let μ := areaLaw x y W
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (area_meas x y).aemeasurable
  have hac : μ ≪ volume := area_ac x y W
  have : NullSingletonClass μ := ⟨fun z => hac (measure_singleton z)⟩
  have hh : density x y W =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume] with a ha
    have hr (n : ℕ) : 0<radius n := by dsimp [radius]; positivity
    have ht : Tendsto radius atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hr⟩
    have ht' := ha.comp ht
    apply Tendsto.limsup_eq
    apply ht'.congr (fun n => ?_)
    change μ (Metric.closedBall a (radius n)) / volume (Metric.closedBall a (radius n)) = _
    rw [Real.volume_closedBall,Real.closedBall_eq_Icc,window_mass _ _ _ _ _ (by linarith [hr n])]
    rw [measure_congr (Ioc_ae_eq_Icc (μ:=μ)).symm]
  exact ⟨(withDensity_congr_ae hh).trans (Measure.withDensity_rnDeriv_eq μ volume hac),inferInstance⟩

end OMA.P_mo_112010

theorem OMA.solution : type_of% @OMA.S_mo_112010.main := OMA.P_mo_112010.formula
