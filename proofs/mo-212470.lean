import OMAStatements.S_mo_212470

open MeasureTheory Set Filter OMA.S_mo_212470
open scoped Topology Convolution NNReal

namespace Obstruction

abbrev Qs := Set.range ((↑) : ℚ → ℝ)
abbrev Thick (A : Set ℝ) := ∀ a b : ℝ, a < b → 0 < volume (Ioo a b ∩ A) ∧ 0 < volume (Ioo a b \ A)
structure Layers where
  left : Set ℝ
  right : Set ℝ
  hl : IsCompact left
  hr : IsCompact right
  hd : Disjoint left right
  hq : Disjoint (left ∪ right) Qs

lemma layer_step (S : Layers) (a b : ℝ) (hab : a < b) : ∃ T : Layers,
    S.left ⊆ T.left ∧ S.right ⊆ T.right ∧
    0 < volume (Ioo a b ∩ T.left) ∧ 0 < volume (Ioo a b ∩ T.right) := by
  have fat (c d : ℝ) (hcd : c < d) : ∃ K : Set ℝ, K ⊆ ((Ioo c d \ (S.left ∪ S.right)) \ Qs) ∧ IsCompact K ∧ 0 < volume K := by
    let U := Ioo c d \ (S.left ∪ S.right)
    have ho : IsOpen U := isOpen_Ioo.sdiff (S.hl.union S.hr).isClosed
    obtain ⟨q, hc, hd⟩ := exists_rat_btwn hcd
    have hn : U.Nonempty := ⟨q, ⟨hc, hd⟩, fun hx => Set.disjoint_left.mp S.hq hx ⟨q, rfl⟩⟩
    have hcnt : Qs.Countable := Set.countable_range _
    apply (ho.measurableSet.diff hcnt.measurableSet).exists_lt_isCompact
    rw [measure_sdiff_null (hcnt.measure_zero _)]
    exact ho.measure_pos _ hn
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨K,hK,cK,pK⟩ := fat a c hac
  obtain ⟨L,hL,cL,pL⟩ := fat c b hcb
  refine ⟨⟨S.left ∪ K, S.right ∪ L, S.hl.union cK, S.hr.union cL, ?_, ?_⟩, subset_union_left, subset_union_left, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x (hx|hx) (hy|hy)
    · exact Set.disjoint_left.mp S.hd hx hy
    · exact (hL hy).1.2 (Or.inl hx)
    · exact (hK hx).1.2 (Or.inr hy)
    · exact (hK hx).1.1.2.asymm (hL hy).1.1.1
  · rw [Set.disjoint_left]
    rintro x ((hx|hx)|(hx|hx)) hy
    · exact Set.disjoint_left.mp S.hq (Or.inl hx) hy
    · exact (hK hx).2 hy
    · exact Set.disjoint_left.mp S.hq (Or.inr hx) hy
    · exact (hL hx).2 hy
  · exact pK.trans_le (measure_mono (fun x hx => ⟨⟨(hK hx).1.1.1, (hK hx).1.1.2.trans hcb⟩, Or.inr hx⟩))
  · exact pL.trans_le (measure_mono (fun x hx => ⟨⟨hac.trans (hL hx).1.1.1, (hL hx).1.1.2⟩, Or.inr hx⟩))

lemma two_phases : ∃ A : Set ℝ, MeasurableSet A ∧ Thick A := by
  classical
  let P := {p : ℚ × ℚ // p.1 < p.2}
  have : Nonempty P := ⟨⟨(0,1), by norm_num⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat P
  let f (S : Layers) (n : ℕ) := layer_step S (e n).1.1 (e n).1.2 (by exact_mod_cast (e n).2)
  let S : ℕ → Layers := Nat.rec ⟨∅,∅,isCompact_empty,isCompact_empty,by simp,by simp⟩ (fun n T => (f T n).choose)
  have spec n := (f (S n) n).choose_spec
  have ml : Monotone (fun n => (S n).left) := monotone_nat_of_le_succ fun n => (spec n).1
  have mr : Monotone (fun n => (S n).right) := monotone_nat_of_le_succ fun n => (spec n).2.1
  let A := ⋃ n, (S n).left
  refine ⟨A, MeasurableSet.iUnion fun n => (S n).hl.measurableSet, ?_⟩
  intro a b hab
  obtain ⟨q,ha,hb⟩ := exists_rat_btwn hab
  obtain ⟨r,hq,hr⟩ := exists_rat_btwn hb
  obtain ⟨n,hn⟩ := he ⟨(q,r), by exact_mod_cast hq⟩
  have H : 0 < volume (Ioo (q:ℝ) r ∩ (S (n+1)).left) ∧ 0 < volume (Ioo (q:ℝ) r ∩ (S (n+1)).right) := by
    have M : 0 < volume (Ioo ((e n).1.1:ℝ) (e n).1.2 ∩ (S (n+1)).left) ∧ 0 < volume (Ioo ((e n).1.1:ℝ) (e n).1.2 ∩ (S (n+1)).right) := (spec n).2.2
    simpa [hn] using M
  have sub : Ioo (q:ℝ) r ⊆ Ioo a b := Ioo_subset_Ioo ha.le hr.le
  refine ⟨H.1.trans_le (measure_mono (inter_subset_inter sub (subset_iUnion (fun n => (S n).left) (n+1)))), H.2.trans_le (measure_mono ?_)⟩
  rintro x ⟨hx,hy⟩
  refine ⟨sub hx, ?_⟩
  intro h
  obtain ⟨m,hm⟩ := mem_iUnion.mp h
  exact Set.disjoint_left.mp (S (max m (n+1))).hd (ml (le_max_left ..) hm) (mr (le_max_right ..) hy)

lemma finite_thick : ∃ B : Set ℝ, MeasurableSet B ∧ volume B < ⊤ ∧ Thick B := by
  obtain ⟨A,hA,h⟩ := two_phases
  have hQ : volume Qs = 0 := (countable_range _).measure_zero _
  obtain ⟨U,hQU,hUo,hU⟩ := Set.exists_isOpen_lt_of_lt (μ := (volume : Measure ℝ)) Qs 1 (by simp [hQ])
  refine ⟨A ∩ U,hA.inter hUo.measurableSet,(measure_mono inter_subset_right).trans_lt (hU.trans ENNReal.one_lt_top), ?_⟩
  intro a b hab
  obtain ⟨q,ha,hb⟩ := exists_rat_btwn hab
  have hm : Ioo a b ∩ U ∈ 𝓝 (q:ℝ) := (isOpen_Ioo.inter hUo).mem_nhds ⟨⟨ha,hb⟩,hQU ⟨q,rfl⟩⟩
  obtain ⟨c,d,⟨hc,hd⟩,hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  refine ⟨(h c d (hc.trans hd)).1.trans_le (measure_mono ?_), (h a b hab).2.trans_le (measure_mono (sdiff_subset_sdiff_right inter_subset_left))⟩
  rintro x ⟨hx,hx'⟩
  exact ⟨(hcd hx).1, hx', (hcd hx).2⟩

lemma primitive (A : Set ℝ) (hA : MeasurableSet A) (hf : volume A < ⊤) :
    ∃ F : ℝ → ℝ, LipschitzWith 1 F ∧ (∃ B : ℝ, ∀ t, ‖F t‖ ≤ B) ∧
      ∀ᵐ t, HasDerivAt F (A.indicator (fun _ => (1 : ℝ)) t) t := by
  classical
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f := integrable_indicator_iff hA |>.mpr (integrableOn_const hf.ne)
  let F (t : ℝ) := ∫ z in 0..t, f z
  refine ⟨F,LipschitzWith.of_dist_le_mul ?_,⟨∫ x, ‖f x‖, ?_⟩, ?_⟩
  · intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    dsimp [F]
    rw [intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable]
    have hn (z : ℝ) : ‖f z‖ ≤ 1 := by by_cases h : z ∈ A <;> simp [f,h]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (fun z (_ : z ∈ uIoc y x) => hn z)
  · intro t
    exact (intervalIntegral.norm_integral_le_integral_norm_uIoc ..).trans (setIntegral_le_integral hi.norm (by filter_upwards with z; positivity))
  · exact (LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable).mono fun t ht => ht 0

section
open ContinuousLinearMap

lemma weak_conv (v : Plane → ℝ) (dv : Fin 2 → Plane → ℝ) (hv : SobolevData ⊤ v dv)
    (k : Plane → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k) (x : Plane) (i : Fin 2) :
    fderiv ℝ (v ⋆[lsmul ℝ ℝ] k) x (EuclideanSpace.single i (1:ℝ)) = (dv i ⋆[lsmul ℝ ℝ] k) x := by
  simp only [SobolevData, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hv
  have hl : LocallyIntegrable v volume := hv.1.locallyIntegrable (by simp)
  have H := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hl (hk.of_le (by simp)) x
  rw [H.fderiv, convolution_precompR_apply (lsmul ℝ ℝ) hl (hc.fderiv _) (hk.continuous_fderiv (by simp))]
  let φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨fun z => k (x-z), hk.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph ((Homeomorph.neg Plane).trans (Homeomorph.addLeft x)), Set.subset_univ _⟩
  have hφ (z : Plane) : fderiv ℝ (φ : Plane → ℝ) z (EuclideanSpace.single i (1:ℝ)) = -fderiv ℝ k (x-z) (EuclideanSpace.single i (1:ℝ)) := by
    change fderiv ℝ (k ∘ fun t : Plane => x-t) z _ = _
    have hz : HasFDerivAt (fun t : Plane => x-t) (0 - ContinuousLinearMap.id ℝ Plane) z := (hasFDerivAt_const x z).sub (hasFDerivAt_id z)
    rw [fderiv_comp z ((hk.differentiable (by simp)).differentiableAt) hz.differentiableAt, hz.fderiv]
    simp
  have h := (hv.2 i).2 φ
  simp_rw [hφ, mul_neg, integral_neg, neg_inj] at h
  exact h

lemma convolution_bound (k : ContDiffBump (0 : Plane)) (v : Plane → ℝ) (C : ℝ)
    (hv : ∀ᵐ x, ‖v x‖ ≤ C) (x : Plane) : ‖(v ⋆[lsmul ℝ ℝ] k.normed volume) x‖ ≤ C := by
  change ‖∫ t, v t * k.normed volume (x-t)‖ ≤ C
  calc
    _ ≤ ∫ t, k.normed volume (x-t) * C := norm_integral_le_of_norm_le
      (by apply Integrable.mul_const; exact (k.integrable_normed).comp_sub_left x)
      (by filter_upwards [hv] with t ht; rw [norm_mul, Real.norm_of_nonneg (k.nonneg_normed _)];
          simpa [mul_comm] using mul_le_mul_of_nonneg_right ht (k.nonneg_normed (x-t)))
    _ = C := by simp [integral_mul_const, integral_sub_left_eq_self,k.integral_normed]

lemma axis_bound (K : ℝ) (L : Plane →L[ℝ] ℝ) (h : ∀ i, ‖L (EuclideanSpace.single i (1:ℝ))‖ ≤ K) : ‖L‖ ≤ 2*K := by
  have hK := (norm_nonneg _).trans (h 0)
  apply L.opNorm_le_bound (by positivity)
  intro w
  have e : w = (w 0) • EuclideanSpace.single 0 (1:ℝ) + (w 1) • EuclideanSpace.single 1 (1:ℝ) := by ext i; fin_cases i <;> simp
  conv_lhs => rw [e, map_add, map_smul, map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul]
  have hw (i : Fin 2) : ‖w i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
  linarith [mul_le_mul (hw 0) (h 0) (norm_nonneg _) (norm_nonneg w), mul_le_mul (hw 1) (h 1) (norm_nonneg _) (norm_nonneg w)]

lemma approx_ae (v : Plane → ℝ) (hl : LocallyIntegrable v volume) (k : ℕ → ContDiffBump (0 : Plane))
    (hk : Tendsto (fun i => (k i).rOut) atTop (𝓝 0)) (hk' : ∀ i, (k i).rOut ≤ 2*(k i).rIn) :
    ∀ᵐ x, Tendsto (fun i => (v ⋆[lsmul ℝ ℝ] (k i).normed volume) x) atTop (𝓝 (v x)) := by
  have H := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hk (Eventually.of_forall hk') hl
  have he (i : ℕ) (x : Plane) : (v ⋆[lsmul ℝ ℝ] (k i).normed volume) x = ((k i).normed volume ⋆[lsmul ℝ ℝ] v) x := by
    rw [convolution_lsmul_swap]
    apply integral_congr_ae
    filter_upwards with t
    apply mul_comm
  simpa only [he] using H

lemma rep (v : Plane → ℝ) (dv : Fin 2 → Plane → ℝ) (hv : SobolevData ⊤ v dv) :
    ∃ K : ℝ≥0, ∃ g, LipschitzWith K g ∧ v =ᵐ[volume] g := by
  let k (n : ℕ) : ContDiffBump (0 : Plane) := ⟨(1/2:ℝ)^(n+1), (1/2:ℝ)^n, by positivity, by rw [pow_succ]; nlinarith [show 0 < (1/2:ℝ)^n by positivity]⟩
  have wc n := weak_conv v dv hv ((k n).normed volume) (k n).contDiff_normed (k n).hasCompactSupport_normed
  simp only [SobolevData, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hv
  have bnd (i : Fin 2) : ∃ B : ℝ≥0, ∀ᵐ x, ‖dv i x‖₊ ≤ B := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (by simpa only [eLpNorm_exponent_top] using (hv.2 i).1.2)
  choose C hC using bnd
  let K := max (C 0) (C 1)
  have hK (i : Fin 2) : ∀ᵐ x, ‖dv i x‖ ≤ (K:ℝ) := (hC i).mono fun x hx => (show ‖dv i x‖₊ ≤ K from hx.trans (by fin_cases i <;> simp [K]))
  have h n : LipschitzWith (2*K) (v ⋆[lsmul ℝ ℝ] (k n).normed volume) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact ((k n).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) (hv.1.locallyIntegrable (by simp)) ((k n).contDiff_normed (n := 1))).differentiable one_ne_zero
    intro x
    apply axis_bound
    intro i
    rw [wc]
    exact convolution_bound _ _ _ (hK i) x
  let f n := (v ⋆[lsmul ℝ ℝ] (k n).normed volume)
  let S := {x | Tendsto (fun n => f n x) atTop (𝓝 (v x))}
  have ha := approx_ae v (hv.1.locallyIntegrable (by simp)) k (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (by intro n; dsimp [k]; rw [pow_succ]; ring_nf; rfl)
  have hs : LipschitzOnWith (2*K) v S := LipschitzOnWith.of_dist_le_mul (fun x hx y hy => le_of_tendsto ((show Tendsto _ _ _ from hx).dist (show Tendsto _ _ _ from hy)) (Eventually.of_forall fun n => (h n).dist_le_mul x y))
  obtain ⟨g,hg,he⟩ := hs.extend_real
  exact ⟨_,g,hg,ha.mono (fun _ h => he h)⟩

end

lemma test_eq (g : Plane → ℝ) (K : ℝ≥0) (hg : LipschitzWith K g) (i : Fin 2) (φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    ∫ x, g x * (fderiv ℝ (φ : Plane → ℝ) x (EuclideanSpace.single i (1 : ℝ))) = -(∫ x, lineDeriv ℝ g x (EuclideanSpace.single i (1:ℝ)) * φ x) := by
  have hc := φ.contDiff
  have hs := φ.hasCompactSupport
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc (by simp)
  have h := hg.integral_lineDeriv_mul_eq (μ := volume) hD hs (EuclideanSpace.single i (1:ℝ))
  rw [h, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [((hc.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt _).lineDeriv, map_neg]
  ring

lemma sob_partial_unique (v g : Plane → ℝ) (dv : Fin 2 → Plane → ℝ) (hv : SobolevData ⊤ v dv)
    (he : v =ᵐ[volume] g) (K : ℝ≥0) (hg : LipschitzWith K g) (i : Fin 2) :
    dv i =ᵐ[volume] fun x => fderiv ℝ g x (EuclideanSpace.single i (1:ℝ)) := by
  simp only [SobolevData, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hv
  have ht : dv i =ᵐ[volume] fun x => lineDeriv ℝ g x (EuclideanSpace.single i (1:ℝ)) := by
    apply ae_eq_of_integral_contDiff_smul_eq ((hv.2 i).1.locallyIntegrable (by simp)) (hg.locallyIntegrable_lineDeriv _)
    intro f hf hs
    let φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ := ⟨f,hf,hs,Set.subset_univ _⟩
    have H := (hv.2 i).2 φ
    have H' := test_eq g K hg i φ
    have e : (∫ x, v x * (fderiv ℝ (φ : Plane → ℝ) x (EuclideanSpace.single i (1 : ℝ)))) = _ := integral_congr_ae (he.mul (Filter.EventuallyEq.refl _ (fun x => (fderiv ℝ (φ : Plane → ℝ) x (EuclideanSpace.single i (1 : ℝ))))))
    have eq := neg_injective (H.symm.trans (e.trans H'))
    simpa [smul_eq_mul, mul_comm, φ] using eq
  filter_upwards [ht, hg.ae_differentiableAt (μ := volume)] with x hx hd
  exact hx.trans ((hd.hasFDerivAt.hasLineDerivAt _).lineDeriv)

abbrev ChartSpec (Z : ℝ → ℝ → Plane) := ∀ s t, Z s t = (s+Real.sin t) • EuclideanSpace.single 0 (1:ℝ) + t • EuclideanSpace.single 1 (1:ℝ)

lemma chart (Z : ℝ → ℝ → Plane) (hz : ChartSpec Z) : MeasurePreserving (Function.uncurry Z) volume volume := by
  have H := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  let X (z : ℝ × ℝ) : Plane := EuclideanSpace.single 0 z.1 + EuclideanSpace.single 1 z.2
  have eq : X = (WithLp.toLp 2) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    funext z
    ext i
    fin_cases i <;> simp [X,MeasurableEquiv.finTwoArrow]
  rw [← eq] at H
  have hm := (MeasurePreserving.id volume).skew_product (g := fun x y : ℝ => y+Real.sin x) (by fun_prop) (μc := volume) (μd := volume) (Eventually.of_forall fun x => (measurePreserving_add_right volume (Real.sin x)).map_eq)
  have hh : MeasurePreserving (fun z : ℝ × ℝ => (z.1+Real.sin z.2,z.2)) volume volume := Measure.measurePreserving_swap.comp (hm.comp Measure.measurePreserving_swap)
  have he : Function.uncurry Z = X ∘ (fun z : ℝ × ℝ => (z.1+Real.sin z.2,z.2)) := by
    funext ⟨s,t⟩
    ext i
    fin_cases i <;> simp [X,Function.uncurry,hz]
  rw [he]
  exact H.comp hh

lemma with_input (A : Set ℝ) (hA : MeasurableSet A) (hf : volume A < ⊤) (Z : ℝ → ℝ → Plane) (hz : ChartSpec Z) :
    ∃ u du, SobolevData ⊤ u du ∧ ∀ᵐ s, ∀ t, du 0 (Z s t) = A.indicator (fun _ => (1:ℝ)) s := by
  obtain ⟨F,hF,⟨B,hb⟩,hd⟩ := primitive A hA hf
  let u (z : Plane) := F (z 0 - Real.sin (z 1))
  let du (i : Fin 2) (z : Plane) := lineDeriv ℝ u z (EuclideanSpace.single i (1:ℝ))
  have hLip : ∃ K, LipschitzWith K u := ⟨_,hF.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).lipschitz.sub (Real.lipschitzWith_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).lipschitz))⟩
  obtain ⟨K, hK⟩ := hLip
  refine ⟨u,du, ?_, ?_⟩
  · simp only [SobolevData, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    exact ⟨memLp_top_of_bound hK.continuous.aestronglyMeasurable B (Eventually.of_forall fun z => hb _),fun i => ⟨hK.memLp_lineDeriv _,test_eq u K hK i⟩⟩
  · filter_upwards [hd] with s hs
    intro t
    apply HasLineDerivAt.lineDeriv
    change HasDerivAt (fun r : ℝ => u (Z s t + r • EuclideanSpace.single 0 1)) _ 0
    have he : (fun r : ℝ => u (Z s t + r • EuclideanSpace.single 0 1)) = fun r => F (s+r) := by
      funext r
      dsimp [u]; simp [hz]; congr 1; ring
    rw [he]
    simpa [Function.comp_def] using! hs.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add s) (by simp)

lemma slices (A : Set ℝ) (Z : ℝ → ℝ → Plane) (hz : ChartSpec Z)
    (d : Plane → ℝ) (hd : ∀ᵐ s, ∀ t, d (Z s t) = A.indicator (fun _ => (1:ℝ)) s)
    (v : Plane → ℝ) (dv : Fin 2 → Plane → ℝ) (hv : SobolevData ⊤ v dv)
    (hs : ∀ i, ∃ f : SimpleFunc Plane ℝ, dv i =ᵐ[volume] (f : Plane → ℝ))
    (hclose : eLpNorm (fun x => d x - dv 0 x) ⊤ volume < ENNReal.ofReal (1/3 : ℝ)) :
    ∃ (S : Finset (ℝ × ℝ)) (D : ℝ → ℝ → ℝ × ℝ) (V : ℝ → ℝ → ℝ),
      (∀ t, Continuous fun s => V s t) ∧ (∀ s l r, AbsolutelyContinuousOnInterval (V s) l r) ∧
      (∀ᵐ s, ∀ᵐ t, D s t ∈ S) ∧ (∀ᵐ s, ∀ᵐ t, HasDerivAt (V s) (Real.cos t*(D s t).1 + (D s t).2) t ∧ (s ∈ A ↔ (1/2 : ℝ) < (D s t).1)) := by
  classical
  obtain ⟨K,g,hg,he'⟩ := rep v dv hv
  have he := sob_partial_unique v g dv hv he' K hg
  obtain ⟨f,hf⟩ := hs 0
  obtain ⟨f',hf'⟩ := hs 1
  let D (s t : ℝ) := (dv 0 (Z s t),dv 1 (Z s t))
  let V (s t : ℝ) := g (Z s t)
  have hm := chart Z hz
  have pull {P : Plane → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ s, ∀ᵐ t, P (Z s t) := Measure.ae_ae_of_ae_prod (p := fun st => P (Z st.1 st.2)) (hm.quasiMeasurePreserving.ae h)
  refine ⟨f.range ×ˢ f'.range, D,V, ?_, ?_, ?_, ?_⟩
  · intro t
    exact hg.continuous.comp (show Continuous (fun s => Z s t) by simp_rw [hz]; fun_prop)
  · intro s l r
    have hL (i : Fin 2) := (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1:ℝ) : Plane)).lipschitz
    have hh := ((hL 0).comp ((LipschitzWith.const s).add Real.lipschitzWith_sin)).add (hL 1)
    change AbsolutelyContinuousOnInterval (fun t => g (Z s t)) l r
    rw [funext (hz s)]
    exact (hg.comp hh).lipschitzOnWith.absolutelyContinuousOnInterval
  · filter_upwards [pull hf, pull hf'] with s hs hs'
    filter_upwards [hs,hs'] with t ht ht'
    exact Finset.mem_product.mpr ⟨by dsimp [D]; rw [ht]; exact f.mem_range_self _,by dsimp [D]; rw [ht']; exact f'.mem_range_self _⟩
  · have hc : ∀ᵐ z, ‖d z-dv 0 z‖ < (1/3:ℝ) := by
      rw [eLpNorm_exponent_top] at hclose
      filter_upwards [ae_le_eLpNormEssSup (f := fun x => d x - dv 0 x) (μ := volume)] with z hz
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp
      rw [ofReal_norm]
      exact hz.trans_lt hclose
    filter_upwards [hd,pull hc,pull (he 0),pull (he 1),pull (hg.ae_differentiableAt (μ := volume))] with s hs h1 h2 h3 h4
    filter_upwards [h1,h2,h3,h4] with t h1 h2 h3 h4
    constructor
    · have hb : HasDerivAt (Z s) ((Real.cos t) • EuclideanSpace.single 0 (1:ℝ) + EuclideanSpace.single 1 (1:ℝ)) t := by
        rw [funext (hz s)]
        simpa [Pi.add_def] using! (((Real.hasDerivAt_sin t).const_add s).smul_const (EuclideanSpace.single 0 (1:ℝ) : Plane)).add ((hasDerivAt_id t).smul_const (EuclideanSpace.single 1 (1:ℝ) : Plane))
      simpa [V,D,h2,h3,Function.comp_def] using! h4.hasFDerivAt.comp_hasDerivAt t hb
    · rw [hs t,Real.norm_eq_abs,abs_lt] at h1
      dsimp [D]; by_cases hh : s ∈ A <;> simp [hh] at h1 ⊢ <;> linarith

lemma propagate (V : ℝ → ℝ → ℝ) (T : Set ℝ) (hT : Dense T) (a b : ℝ) (C : ℝ)
    (hc : ∀ t, Continuous (fun s => V s t)) (hac : ∀ s l r, AbsolutelyContinuousOnInterval (V s) l r)
    (hb : ∀ s ∈ T, ∀ᵐ t, t ∈ Ioo a b → deriv (V s) t ≤ C) :
    ∀ s t, t ∈ Ioo a b → DifferentiableAt ℝ (V s) t → deriv (V s) t ≤ C := by
  let W (s t : ℝ) := V s t - C*t
  have hm : ∀ s, AntitoneOn (W s) (Ioo a b) := by
    intro s l hl r hr hlr
    have H (z : ℝ) (hz : z ∈ T) : W z r ≤ W z l := by
      have ac := hac z l r
      have he := ac.integral_deriv_eq_sub
      have hle : ∫ t in l..r, deriv (V z) t ≤ ∫ _ in l..r, C := by
        apply intervalIntegral.integral_mono_ae_restrict hlr ac.intervalIntegrable_deriv intervalIntegrable_const
        apply (ae_restrict_iff' measurableSet_Icc).2
        filter_upwards [hb z hz] with t ht h
        exact ht ⟨hl.1.trans_le h.1,h.2.trans_lt hr.2⟩
      rw [he, intervalIntegral.integral_const] at hle
      dsimp [W]; simp only [smul_eq_mul] at hle; linarith
    exact (isClosed_le ((hc r).sub continuous_const) ((hc l).sub continuous_const)).closure_subset_iff.mpr H (hT s)
  intro s t ht hd
  have hle := (hm s).derivWithin_nonpos (x := t)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] at hle
  have hd' : HasDerivAt (W s) (deriv (V s) t - C * 1) t := hd.hasDerivAt.sub ((hasDerivAt_id t).const_mul C)
  rw [hd'.deriv] at hle
  linarith

lemma dense_phase (A : Set ℝ) (h : ∀ a b : ℝ, a < b → 0 < volume (Ioo a b ∩ A)) (P : ℝ → Prop) (hp : ∀ᵐ s, P s) : Dense {s | s ∈ A ∧ P s} := by
  rw [Metric.dense_iff]
  intro s r hr
  have meas := h (s-r) (s+r) (by linarith)
  have hfreq : ∃ᶠ z in ae volume, z ∈ Ioo (s-r) (s+r) ∩ A := frequently_ae_iff.mpr meas.ne'
  obtain ⟨z,hz,hP⟩ := (hfreq.and_eventually hp).exists
  exact ⟨z, by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hz.1.1,hz.1.2],⟨hz.2,hP⟩⟩

lemma separation (S : Finset (ℝ × ℝ)) : ∃ t : ℝ, Set.InjOn (fun p : ℝ × ℝ => Real.cos t*p.1+p.2) (S : Set (ℝ × ℝ)) := by
  classical
  let bad := (S ×ˢ S).image (fun p => (p.2.2 - p.1.2)/(p.1.1-p.2.1))
  obtain ⟨k, hk, hn⟩ := (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finset bad
  refine ⟨Real.arccos k, ?_⟩
  rw [Real.cos_arccos hk.1.le hk.2.le]
  rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab he
  dsimp at he
  by_cases h : x = a
  · subst a; congr 1; linarith
  exfalso
  apply hn
  refine Finset.mem_image.mpr ⟨((x,y),(a,b)), Finset.mem_product.mpr ⟨hxy,hab⟩, ?_⟩
  dsimp
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  linarith only [he]

lemma max_split (S : Finset (ℝ × ℝ)) (hn : S.Nonempty) (t : ℝ) (F : (ℝ × ℝ) → ℝ → ℝ) (hc : ∀ p, Continuous (F p)) (hinj : Set.InjOn (fun p => F p t) S) :
    ∃ p ∈ S, ∃ C : ℝ, ∀ᶠ r in 𝓝 t, C < F p r ∧ ∀ q ∈ S.erase p, F q r ≤ C := by
  classical
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun q => F q t) hn
  have hlt q (hq : q ∈ S.erase p) : F q t < F p t := (hmax q (Finset.mem_of_mem_erase hq)).lt_of_ne fun he => (Finset.ne_of_mem_erase hq) (hinj (Finset.mem_of_mem_erase hq) hp he)
  obtain ⟨C,hC,hqC⟩ : ∃ C, C < F p t ∧ ∀ q ∈ S.erase p, F q t < C := by
    by_cases hy : (S.erase p).Nonempty
    · obtain ⟨q,hq,hm⟩ := (S.erase p).exists_max_image (fun q => F q t) hy
      obtain ⟨C,h1,h2⟩ := exists_between (hlt q hq)
      exact ⟨C,h2,fun u hu => (hm u hu).trans_lt h1⟩
    · exact ⟨_,sub_lt_self _ zero_lt_one, fun q hq => (hy ⟨q,hq⟩).elim⟩
  refine ⟨p,hp,C, (continuousAt_const.eventually_lt (hc p).continuousAt hC).and ?_⟩
  exact (Finset.eventually_all _).mpr (fun q hq => ((hc q).continuousAt.eventually_lt continuousAt_const (hqC q hq)).mono (fun _ h => h.le))

lemma obstruction (A : Set ℝ) (thick : Thick A) (S : Finset (ℝ × ℝ)) (D : ℝ → ℝ → ℝ × ℝ) (V : ℝ → ℝ → ℝ)
    (hc : ∀ t, Continuous (fun s => V s t)) (hac : ∀ s l r, AbsolutelyContinuousOnInterval (V s) l r)
    (hmem : ∀ᵐ s, ∀ᵐ t, D s t ∈ S)
    (hd : ∀ᵐ s, ∀ᵐ t, HasDerivAt (V s) (Real.cos t*(D s t).1 + (D s t).2) t ∧ (s ∈ A ↔ (1/2 : ℝ) < (D s t).1)) : False := by
  classical
  obtain ⟨t₀,hinj⟩ := separation S
  let F (p : ℝ × ℝ) (t : ℝ) := Real.cos t*p.1+p.2
  suffices H : ∀ R : Finset (ℝ × ℝ), R ⊆ S → ∀ a b : ℝ, t₀ ∈ Ioo a b → (∀ᵐ s, ∀ᵐ t, t ∈ Ioo a b → D s t ∈ R) → False by
    apply H S Subset.rfl (t₀-1) (t₀+1) (by constructor <;> linarith)
    exact hmem.mono fun s hs => hs.mono fun t ht _ => ht
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    intro hsub a b ht hR
    rcases R.eq_empty_or_nonempty with rfl|hn
    · obtain ⟨s,hs⟩ := hR.exists
      have hh : ∃ᶠ t in ae volume, t ∈ Ioo a b := frequently_ae_iff.mpr (isOpen_Ioo.measure_ne_zero volume ⟨_,ht⟩)
      obtain ⟨t,ht,hm⟩ := (hh.and_eventually hs).exists
      simpa using hm ht
    obtain ⟨p,hp,C,hC⟩ := max_split R hn t₀ F (by intro p; dsimp [F]; fun_prop) (hinj.mono hsub)
    obtain ⟨l,r,⟨hl,hr⟩,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hC.and (isOpen_Ioo.mem_nhds ht))
    let E : Set ℝ := if (1/2 : ℝ) < p.1 then Aᶜ else A
    have hE a b (hab : a < b) : 0 < volume (Ioo a b ∩ E) := by
      dsimp [E]; split
      · exact (thick a b hab).2
      · exact (thick a b hab).1
    let P (s : ℝ) := ∀ᵐ t, t ∈ Ioo l r → D s t ∈ R ∧ HasDerivAt (V s) (F (D s t) t) t ∧ (s ∈ A ↔ (1/2 : ℝ) < (D s t).1)
    have hP : ∀ᵐ s, P s := by
      filter_upwards [hd,hR] with s hs hmem
      filter_upwards [hs,hmem] with t ht' hm h
      exact ⟨hm (hI h).2, ht'⟩
    have hbound := propagate V _ (dense_phase E hE P hP) l r C hc hac (by
      intro s h
      filter_upwards [h.2] with t ht' htr
      obtain ⟨hmem,hder,hcol⟩ := ht' htr
      have hne : D s t ≠ p := by
        intro he
        rw [he] at hcol
        have hs := h.1
        dsimp [E] at hs
        split at hs <;> tauto
      rw [hder.deriv]
      exact (hI htr).1.2 _ (Finset.mem_erase.mpr ⟨hne,hmem⟩))
    apply ih (R.erase p) (Finset.erase_ssubset hp) (Finset.erase_subset p R |>.trans hsub) l r ⟨hl,hr⟩
    filter_upwards [hP] with s hs
    filter_upwards [hs] with t ht' htr
    obtain ⟨hm,hder,-⟩ := ht' htr
    refine Finset.mem_erase.mpr ⟨?_,hm⟩
    intro he
    have hh := hbound s t htr hder.differentiableAt
    rw [hder.deriv,he] at hh
    exact (hI htr).1.1.not_ge hh

end Obstruction

open Obstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212470.main) := by
  intro H
  obtain ⟨A,hA,hf,ht⟩ := finite_thick
  let Z (s t : ℝ) : Plane := (s+Real.sin t) • EuclideanSpace.single 0 (1:ℝ) + t • EuclideanSpace.single 1 (1:ℝ)
  have hz : ChartSpec Z := fun _ _ => rfl
  obtain ⟨u,du,hu,hd⟩ := with_input A hA hf Z hz
  obtain ⟨v,dv,hv,hs,-,hclose⟩ := H ⊤ isConnected_univ u du hu (1/3) (by norm_num)
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hs hclose
  obtain ⟨S,D,V,hc,hac,hm,hcol⟩ := slices A Z hz (du 0) hd v dv hv hs (hclose 0)
  exact obstruction A ht S D V hc hac hm hcol