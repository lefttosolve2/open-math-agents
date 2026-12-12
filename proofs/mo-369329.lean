import OMAStatements.S_mo_369329

namespace OMA.S_mo_369329

open Filter Topology

theorem samples (φ : Test) : Summable (fun n : ℤ => ‖φ (n : ℝ)‖) := by
  let C := SchwartzMap.seminorm ℂ 2 0 φ
  have h : Summable (fun n : ℤ => C * (1 / (n : ℝ)^2)) :=
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left C
  have h' : Summable (fun n : ℤ => if n = 0 then ‖φ 0‖ else C * (1 / (n : ℝ)^2)) := by
    apply h.congr_cofinite
    filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn using (if_neg hn).symm
  refine h'.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  by_cases hn : n = 0
  · simp [hn]
  rw [if_neg hn, mul_one_div, le_div_iff₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn))]
  simpa [C, sq_abs, Real.norm_eq_abs, mul_comm] using
    SchwartzMap.le_seminorm ℂ 2 0 φ (n : ℝ)

end OMA.S_mo_369329
namespace OMA.S_mo_369329

open Filter Topology
open scoped ENNReal

private noncomputable def weighted (k m : ℕ) (f : Test) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (|x| ^ k : ℝ) • iteratedDeriv m f x,
      (continuous_abs.pow _).smul (ContDiff.continuous_iteratedDeriv (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) m (f.smooth ⊤) (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)))⟩
    (2 * SchwartzMap.seminorm ℂ k m f) (fun x y => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have h (z : ℝ) : ‖(|z| ^ k : ℝ) • iteratedDeriv m f z‖ ≤
          SchwartzMap.seminorm ℂ k m f := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg z) k)] using
          f.le_seminorm' ℂ k m z
      exact (add_le_add (h x) (h y)).trans_eq (two_mul _).symm)

private lemma weighted_apply (k m : ℕ) (f : Test) (x : ℝ) :
    weighted k m f x = (|x| ^ k : ℝ) • iteratedDeriv m f x := rfl

private noncomputable def weightedCLM (k m : ℕ) : Test →L[ℂ] BoundedContinuousFunction ℝ ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (weighted k m) (fun f g => by
    ext x
    rw [BoundedContinuousFunction.add_apply, weighted_apply, weighted_apply, weighted_apply]
    change (|x| ^ k : ℝ) • iteratedDeriv m ((f : ℝ → ℂ) + (g : ℝ → ℂ)) x = _
    rw [iteratedDeriv_add ((f.smooth _).contDiffAt) ((g.smooth _).contDiffAt), smul_add])
    (fun c f => by
      ext x
      rw [BoundedContinuousFunction.smul_apply, weighted_apply, weighted_apply]
      change (|x| ^ k : ℝ) • iteratedDeriv m (c • (f : ℝ → ℂ)) x = _
      rw [iteratedDeriv_const_smul ((f.smooth _).contDiffAt), smul_comm, RingHom.id_apply])
    ⟨{(k,m)}, 1, zero_le_one, fun f => by
      simp only [Finset.sup_singleton, one_mul]
      change ‖weighted k m f‖ ≤ SchwartzMap.seminorm ℂ k m f
      apply (BoundedContinuousFunction.norm_le (apply_nonneg ..)).mpr
      intro x
      rw [weighted_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact f.le_seminorm' ℂ k m x⟩

private lemma weightedCLM_apply (k m : ℕ) (f : Test) : weightedCLM k m f = weighted k m f := rfl

private theorem complete_test : CompleteSpace Test := by
  let : (uniformity Test).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  have hc (k m : ℕ) : CauchySeq (fun j => weighted k m (u j)) := by
    simpa only [CauchySeq, weightedCLM_apply, Filter.map_map, Function.comp_def] using
      hu.map (weightedCLM k m).uniformContinuous
  choose v hv using fun k m => cauchySeq_tendsto_of_complete (hc k m)
  have hvu (k m : ℕ) : TendstoUniformly (fun j x => weighted k m (u j) x) (v k m) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hv k m)
  have hweight (k m : ℕ) (x : ℝ) : v k m x = (|x| ^ k : ℝ) • v 0 m x := by
    have h := (hvu 0 m).tendsto_at x
    simp only [weighted_apply, pow_zero, one_smul] at h
    exact tendsto_nhds_unique ((hvu k m).tendsto_at x) (by
      simpa only [weighted_apply] using tendsto_const_nhds.smul h (c := (|x| ^ k : ℝ)))
  have hderiv (m : ℕ) (x : ℝ) : HasDerivAt (v 0 m) (v 0 (m+1) x) x := by
    apply hasDerivAt_of_tendstoUniformly (l := (atTop : Filter ℕ)) (f := fun j => iteratedDeriv m (u j : ℝ → ℂ))
      (f' := fun j => iteratedDeriv (m+1) (u j : ℝ → ℂ))
    · simpa only [weighted_apply, pow_zero, one_smul] using hvu 0 (m+1)
    · exact Filter.Eventually.of_forall fun j y => by
        rw [iteratedDeriv_succ]
        exact (ContDiff.differentiable_iteratedDeriv (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) m ((u j).smooth ⊤) (by exact_mod_cast ENat.natCast_lt_top m) y).hasDerivAt
    · intro y
      simpa only [weighted_apply, pow_zero, one_smul] using (hvu 0 m).tendsto_at y
  have hiter (m : ℕ) : iteratedDeriv m (v 0 0 : ℝ → ℂ) = v 0 m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun x => (hderiv m x).deriv
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v 0 0 : ℝ → ℂ) := by
    apply contDiff_of_differentiable_iteratedDeriv (n := ⊤)
    intro m _
    rw [hiter]
    exact fun x => (hderiv m x).differentiableAt
  let f : Test := {
    toFun := v 0 0
    smooth' := hsmooth
    decay' := fun k m => ⟨‖v k m‖, fun x => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter, Real.norm_eq_abs,
        ← abs_of_nonneg (pow_nonneg (abs_nonneg x) k), ← Real.norm_eq_abs, ← norm_smul, ← hweight]
      exact (v k m).norm_coe_le_norm x⟩ }
  refine ⟨f, (schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds u f |>.mpr ?_⟩
  rintro ⟨k,m⟩ ε he
  have he2 : 0 < ε/2 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp (hv k m)) (ε/2) he2] with j hj
  change SchwartzMap.seminorm ℂ k m (u j - f) < ε
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound' ℂ k m _ he2.le fun x => ?_) (by linarith)
  change |x| ^ k * ‖iteratedDeriv m ((u j : ℝ → ℂ) - (v 0 0 : ℝ → ℂ)) x‖ ≤ ε/2
  rw [iteratedDeriv_sub ((u j).smooth _ |>.contDiffAt) (hsmooth.contDiffAt.of_le (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top))), hiter]
  have hx := (weighted k m (u j) - v k m).norm_coe_le_norm x
  rw [BoundedContinuousFunction.sub_apply, weighted_apply, hweight, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)] at hx
  rw [dist_eq_norm] at hj
  exact hx.trans hj.le

end OMA.S_mo_369329

namespace OMA.S_mo_369329

noncomputable section
open scoped SchwartzMap

private def atomWeight (n : ℤ) : ℝ := 1 / (n : ℝ) ^ 2

private lemma atomWeight_nonneg (n : ℤ) : 0 ≤ atomWeight n :=
  div_nonneg zero_le_one (sq_nonneg _)

private lemma atomWeight_sum : Summable atomWeight :=
  Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))

private lemma eval_sum (f : BoundedContinuousFunction ℝ ℂ) :
    Summable (fun n : ℤ => (atomWeight n : ℂ) * f n) :=
  Summable.of_norm_bounded (atomWeight_sum.mul_right ‖f‖) fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (atomWeight_nonneg n)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (atomWeight_nonneg _)

private def weightedEval : BoundedContinuousFunction ℝ ℂ →L[ℂ] ℂ :=
  let L : BoundedContinuousFunction ℝ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑' n : ℤ, (atomWeight n : ℂ) * f n
      map_add' := fun f g => by
        simp only [BoundedContinuousFunction.add_apply, mul_add]
        exact (eval_sum f).tsum_add (eval_sum g)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul,
          ← tsum_mul_left]
        exact tsum_congr fun _ => mul_left_comm _ _ _ }
  L.mkContinuous (∑' n : ℤ, atomWeight n) fun f => by
    change ‖∑' n : ℤ, (atomWeight n : ℂ) * f n‖ ≤ _
    rw [← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm (eval_sum f).norm).trans
      ((eval_sum f).norm.tsum_le_tsum ?_ (atomWeight_sum.mul_right ‖f‖))
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (atomWeight_nonneg n)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (atomWeight_nonneg _)

private def weightedComb : Dist :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    weightedEval.comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)

private lemma weightedComb_translate (φ : Test) (x : ℝ) :
    weightedComb (translate x φ) = ∑' n : ℤ, (atomWeight n : ℂ) * φ (n - x) := rfl

private lemma weightedComb_ok : Admissible weightedComb := by
  intro φ
  have hi : Function.Injective (fun v : ℤ × ℤ => (v.2, v.2 - v.1)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  have h : Summable (fun v : ℤ × ℤ => atomWeight v.2 * ‖φ (v.2 - (v.1 : ℝ))‖) := by
    simpa only [Function.comp_def, Int.cast_sub] using
      (atomWeight_sum.mul_of_nonneg (samples φ) atomWeight_nonneg
        (fun _ => norm_nonneg _)).comp_injective hi
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h.prod
  rw [weightedComb_translate]
  have he : (fun k : ℤ => ‖(atomWeight k : ℂ) * φ (k - (n : ℝ))‖) =
      (fun k : ℤ => atomWeight k * ‖φ (k - (n : ℝ))‖) := by
    funext k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (atomWeight_nonneg k)]
  exact (norm_tsum_le_tsum_norm (he.symm ▸ h.prod_factor n)).trans_eq (congrArg tsum he)

private lemma isolatingTest :
    ∃ φ : Test, φ 0 = 1 ∧ ∀ n : ℤ, n ≠ 0 → φ n = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  have hc := b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)
  let φ : Test := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨φ, ?_, ?_⟩
  · change ((b 0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  · intro n hn
    change ((b (n : ℝ) : ℝ) : ℂ) = 0
    have h : b.rOut ≤ dist (n : ℝ) 0 := by
      rw [Real.dist_eq, sub_zero]
      change 1 ≤ |(n : ℝ)|
      exact_mod_cast Int.one_le_abs hn
    rw [b.zero_of_le_dist h, Complex.ofReal_zero]

private lemma weightedComb_not_rapid : ¬ Rapid weightedComb := by
  rintro ⟨L, hL⟩
  obtain ⟨φ,h0,hs⟩ := isolatingTest
  obtain ⟨n,hn⟩ := exists_int_gt (max (0 : ℝ) (SchwartzMap.seminorm ℂ 3 0 (L φ)))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have he : (L φ) n = atomWeight n := by
    rw [hL, weightedComb_translate, tsum_eq_single n]
    · rw [sub_self, h0, mul_one]
    · intro m hm
      rw [← Int.cast_sub, hs (m-n) (sub_ne_zero.mpr hm), mul_zero]
  have h := (L φ).norm_pow_mul_le_seminorm ℂ 3 (n : ℝ)
  rw [he, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn0,
    abs_of_nonneg (atomWeight_nonneg n)] at h
  have hx : (n : ℝ)^3 * atomWeight n = n := by
    unfold atomWeight
    field_simp
  rw [hx] at h
  exact (not_lt_of_ge h) (lt_of_le_of_lt (le_max_right _ _) hn)

theorem proper_extension : ∃ T : Dist, Admissible T ∧ ¬ Rapid T :=
  ⟨weightedComb, weightedComb_ok, weightedComb_not_rapid⟩

end

open Filter Topology

private lemma rapid_delta (k : ℝ) : Rapid (TemperedDistribution.delta k) := by
  refine ⟨(translate k).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ)), ?_⟩
  intro φ x
  change φ (-(x - k)) = φ (k - x)
  rw [neg_sub]

theorem not_weak_extension :
    ¬ ∃ F : {T : Dist // Admissible T} → Dist, Continuous F ∧
      ∀ T : {T : Dist // Admissible T}, Rapid T.val →
        ∀ φ : Test, F T φ = ∑' n : ℤ, T.val (translate n φ) := by
  rintro ⟨F,hF,h⟩
  have h0 : Rapid 0 := ⟨0, fun _ _ => rfl⟩
  have ha : ∀ T : Dist, Rapid T → Admissible T := by
    rintro T ⟨L,hL⟩ f
    simpa only [hL] using samples (L f)
  let z : {T : Dist // Admissible T} := ⟨0, ha _ h0⟩
  let d (k : ℤ) : {T : Dist // Admissible T} :=
    ⟨TemperedDistribution.delta (k : ℝ), ha _ (rapid_delta _)⟩
  obtain ⟨φ,hφ,hs⟩ := isolatingTest
  have ht : Tendsto (fun k : ℤ => TemperedDistribution.delta (k : ℝ)) atTop (𝓝 (0 : Dist)) := by
    refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr (fun f => ?_)
    exact f.tendsto_cocompact.comp (tendsto_intCast_atTop_atTop.mono_right atTop_le_cocompact)
  have hd : Tendsto d atTop (𝓝 z) := tendsto_subtype_rng.mpr ht
  have hlim := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
    ((hF.tendsto z).comp hd) φ
  have he : ∀ k : ℤ, F (d k) φ = 1 := by
    intro k
    rw [h (d k) (rapid_delta (k : ℝ)), tsum_eq_single k]
    · change φ ((k : ℝ) - k) = 1
      rwa [sub_self]
    · intro n hn
      change φ ((k : ℝ) - n) = 0
      rw [← Int.cast_sub, hs (k-n) (sub_ne_zero.mpr (Ne.symm hn))]
  have hlim' : Tendsto (fun _ : ℤ => (1 : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, he, h z h0, z, zero_apply,
      tsum_zero] using hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim')

end OMA.S_mo_369329
namespace OMA.S_mo_369329

open Filter Topology
open scoped ENNReal

private theorem orbit_apply (T : Domain) (φ : Test) (n : ℤ) :
    orbit T φ n = (T : Dist) (translate n φ) := rfl

private noncomputable def finiteOrbit (T : Domain) (s : Finset ℤ) : Test →L[ℂ] Seq :=
  ∑ n ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 n).comp
    ((T : Dist).comp (translate n))

private theorem finiteOrbit_apply (T : Domain) (s : Finset ℤ) (φ : Test) :
    finiteOrbit T s φ = ∑ n ∈ s, lp.single 1 n (orbit T φ n) := by
  simp only [finiteOrbit, sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, orbit_apply]
  rfl

private noncomputable def orbitCLM (T : Domain) : Test →L[ℂ] Seq := by
  let : CompleteSpace Test := complete_test
  let : (uniformity Test).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  exact continuousLinearMapOfTendsto (finiteOrbit T) (tendsto_pi_nhds.mpr fun φ => by
    simp only [finiteOrbit_apply]
    exact lp.hasSum_single ENNReal.one_ne_top (orbit T φ))

private theorem orbitCLM_apply (T : Domain) (φ : Test) : orbitCLM T φ = orbit T φ := rfl

private noncomputable def periodize (T : Domain) : Dist :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    (lp.tsumCLM ℂ ℤ ℂ).comp (orbitCLM T)

private theorem periodize_apply (T : Domain) (φ : Test) :
    periodize T φ = ∑' n : ℤ, (T : Dist) (translate n φ) := rfl

private theorem periodize_periodic (T : Domain) : Periodic (periodize T) := by
  intro m φ
  simp only [periodize_apply]
  have he (n : ℤ) : Equiv.addRight m n = n + m := rfl
  simpa only [he, add_comm _ (m : ℝ), Int.cast_add, translate, SchwartzMap.compSubConstCLM_comp] using
    (Equiv.addRight m).tsum_eq (fun n : ℤ => (T : Dist) (translate n φ))

private theorem periodize_continuous :
    letI : TopologicalSpace Domain := orbitTopology
    Continuous (periodize : Domain → Dist) := by
  let : TopologicalSpace Domain := orbitTopology
  refine (PointwiseConvergenceCLM.isEmbedding_coeFn _ _ _).isInducing.continuous_iff.mpr ?_
  apply continuous_pi
  intro φ
  change Continuous (fun T : Domain => periodize T φ)
  have h : Continuous (fun T : Domain => orbit T φ) :=
    (continuous_apply φ).comp (continuous_induced_dom (f := fun T : Domain => orbit T))
  exact (lp.tsumCLM ℂ ℤ ℂ).continuous.comp h

private theorem proper_domain : ∃ T : Dist, ¬ Admissible T := by
  let D : Dist := TemperedDistribution.delta (0 : ℝ)
  have hD : Admissible D := by
    intro φ
    change Summable (fun n : ℤ => ‖φ (0 - (n : ℝ))‖)
    have he (n : ℤ) : Equiv.neg ℤ n = -n := rfl
    simpa only [he, zero_sub, Function.comp_def, Int.cast_neg] using
      (Equiv.neg ℤ).summable_iff.mpr (samples φ)
  let T := periodize (⟨D, hD⟩ : Domain)
  obtain ⟨φ,hφ,hsupport⟩ := isolatingTest
  have hT : T φ = 1 := by
    rw [periodize_apply, tsum_eq_single 0]
    · simpa [D, translate, TemperedDistribution.delta_apply, SchwartzMap.compSubConstCLM_apply]
    · intro i hi
      change φ (0 - (i : ℝ)) = 0
      simpa only [zero_sub, Int.cast_neg] using hsupport (-i) (neg_ne_zero.mpr hi)
  refine ⟨T, fun h => ?_⟩
  have hP := periodize_periodic (⟨D, hD⟩ : Domain)
  have hfalse : Summable (fun _ : ℤ => (1 : ℝ)) := by
    simpa only [show ∀ n : ℤ, T (translate n φ) = T φ from fun n => hP n φ, hT, norm_one] using h φ
  rw [summable_const_iff] at hfalse
  exact one_ne_zero hfalse

end OMA.S_mo_369329
namespace OMA.S_mo_369329

private noncomputable def periodizeLM : Domain →ₗ[ℂ] Dist :=
  { toFun := periodize
    map_add' := fun S T => by
      ext φ
      simp only [periodize_apply]
      change (∑' n : ℤ, ((S : Dist) (translate n φ) + (T : Dist) (translate n φ))) = _
      exact (Summable.of_norm (S.property φ)).tsum_add (Summable.of_norm (T.property φ))
    map_smul' := fun c T => by
      ext φ
      simp only [periodize_apply]
      change (∑' n : ℤ, c * (T : Dist) (translate n φ)) = c * _
      exact tsum_mul_left }

end OMA.S_mo_369329

/-- Unordered periodization extends the rapidly decreasing distributions on its largest
pointwise-summable domain. -/
theorem OMA.solution : type_of% @OMA.S_mo_369329.main := by
  open OMA.S_mo_369329 in
  refine ⟨fun T => ?_, ?_, proper_extension, proper_domain, ?_, ?_, not_weak_extension⟩
  · exact ⟨fun h φ => (h φ).of_norm, fun h φ => (h φ).norm⟩
  · rintro T ⟨L, hL⟩ φ
    simpa only [hL] using samples (L φ)
  · exact fun T => ⟨orbitCLM T, orbitCLM_apply T⟩
  · exact ⟨periodizeLM, periodize_continuous, fun T => ⟨periodize_periodic T, periodize_apply T⟩⟩
