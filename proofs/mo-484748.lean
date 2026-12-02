import OMAStatements.S_mo_484748
import Mathlib

namespace OMA.W293

open MeasureTheory Set

lemma lint_Ioc (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * (Iic a).indicator 1 r = ENNReal.ofReal (a ^ 2 / 2) := by
  have h1 : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * (Iic a).indicator 1 r
      = ∫⁻ r in Ioc (0:ℝ) a, ENNReal.ofReal r := by
    rw [← Ioi_inter_Iic, inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic]
    congr 1; ext r
    by_cases h2 : r ∈ Iic a <;> simp [indicator, h2]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le ha, integral_id]; congr 1; ring
  · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun r hr => le_of_lt hr.1)

lemma pair_bound (S1 S2 : Set ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h1 : ∀ r ∈ S1, 0 < r → r ≤ D) (h2 : ∀ r ∈ S2, 0 < r → r ≤ D)
    (h12 : ∀ r ∈ S1, ∀ s ∈ S2, 0 < r → 0 < s → r ^ 2 + s ^ 2 ≤ D ^ 2) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 ≤ D ^ 2 ∧
      (∀ r ∈ S1, 0 < r → r ≤ a) ∧ (∀ s ∈ S2, 0 < s → s ≤ b) := by
  by_cases e1 : ∃ r ∈ S1, 0 < r
  · by_cases e2 : ∃ s ∈ S2, 0 < s
    · obtain ⟨r0, hr0, hr0p⟩ := e1
      set a := sSup {r | r ∈ S1 ∧ 0 < r}
      have hbdd : BddAbove {r | r ∈ S1 ∧ 0 < r} := ⟨D, fun r hr => h1 r hr.1 hr.2⟩
      have ha : ∀ r ∈ S1, 0 < r → r ≤ a := fun r hr hp => le_csSup hbdd ⟨hr, hp⟩
      have hapos : 0 < a := lt_of_lt_of_le hr0p (ha r0 hr0 hr0p)
      have hs : ∀ s ∈ S2, 0 < s → a ^ 2 + s ^ 2 ≤ D ^ 2 := by
        intro s hs hsp
        have : a ≤ Real.sqrt (D ^ 2 - s ^ 2) := by
          apply csSup_le (show ({r | r ∈ S1 ∧ 0 < r} : Set ℝ).Nonempty from ⟨r0, hr0, hr0p⟩)
          intro r hr
          apply Real.le_sqrt_of_sq_le
          linarith [h12 r hr.1 s hs hr.2 hsp]
        have h3 := Real.sq_sqrt (show 0 ≤ D ^ 2 - s ^ 2 by nlinarith [h12 r0 hr0 s hs hr0p hsp])
        nlinarith [Real.sqrt_nonneg (D ^ 2 - s ^ 2)]
      refine ⟨a, Real.sqrt (D ^ 2 - a ^ 2), hapos.le, Real.sqrt_nonneg _, ?_, ha, ?_⟩
      · obtain ⟨s0, hs0, hs0p⟩ := e2
        have := hs s0 hs0 hs0p
        rw [Real.sq_sqrt (by nlinarith)]; linarith
      · intro s hs' hsp
        apply Real.le_sqrt_of_sq_le
        linarith [hs s hs' hsp]
    · push Not at e2
      refine ⟨D, 0, hD, le_rfl, by nlinarith, fun r hr hp => h1 r hr hp, fun s hs hp => ?_⟩
      exact absurd hp (not_lt.mpr (e2 s hs))
  · push Not at e1
    refine ⟨0, D, le_rfl, hD, by nlinarith, fun r hr hp => absurd hp (not_lt.mpr (e1 r hr)),
      fun s hs hp => h2 s hs hp⟩

lemma iso2 (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ p ∈ B, ∀ q ∈ B, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2) :
    volume B ≤ ENNReal.ofReal (Real.pi / 4 * D ^ 2) := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : Bornology.IsBounded B := by
    refine Metric.isBounded_iff.mpr ⟨D, fun p hp q hq => ?_⟩
    have := hD p hp q hq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;>
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hK : IsCompact (closure B) := hbdd.isCompact_closure
  obtain ⟨O, hO, hmin⟩ := hK.exists_isMinOn hne.closure continuous_snd.continuousOn
  have hcl : ∀ p ∈ B, ∀ q ∈ closure B, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2 := by
    intro p hp
    exact closure_minimal (fun q hq => hD p hp q hq)
      (isClosed_le (f := fun q : ℝ × ℝ => (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) (by fun_prop)
        continuous_const)
  set B' := (fun p => p + O) ⁻¹' B with hB'def
  have hB' : MeasurableSet B' := hB.preimage (measurable_id.add_const O)
  have hvol : volume B = volume B' := (measure_preimage_add_right volume O B).symm
  have hpos : ∀ p ∈ B', 0 ≤ p.2 := by
    intro p hp
    have : O.2 ≤ (p + O).2 := hmin (subset_closure hp)
    rw [Prod.snd_add] at this
    linarith
  have hnorm : ∀ p ∈ B', p.1 ^ 2 + p.2 ^ 2 ≤ D ^ 2 := by
    intro p hp
    have := hcl _ hp O hO
    simpa using this
  have hpair : ∀ p ∈ B', ∀ q ∈ B', (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2 := by
    intro p hp q hq
    have := hD _ hp _ hq
    simpa using this
  set h : ℝ → ENNReal := fun θ => ∫⁻ r in Ioi (0:ℝ),
    ENNReal.ofReal r * B'.indicator 1 (r * Real.cos θ, r * Real.sin θ) with hh
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • B'.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm p)) := by
    have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1) := measurable_fst.ennreal_ofReal
    have hg : Measurable (fun p => B'.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm p)) :=
      (Measurable.indicator measurable_one hB').comp continuous_polarCoord_symm.measurable
    exact hf.smul hg
  have hpolar : volume B' = ∫⁻ θ in Ioo (-Real.pi) Real.pi, h θ := by
    rw [← lintegral_indicator_one hB', ← lintegral_comp_polarCoord_symm]
    have ht : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hmeas.aemeasurable]
    rfl
  have hneg : ∀ θ ∈ Ioo (-Real.pi) 0, h θ ≤ 0 := by
    intro θ hθ
    have hs : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
    calc h θ ≤ ∫⁻ r in Ioi (0:ℝ), 0 := by
          refine setLIntegral_mono' measurableSet_Ioi (fun r hr => ?_)
          have : (r * Real.cos θ, r * Real.sin θ) ∉ B' := by
            intro hm
            have := hpos _ hm
            simp only at this
            nlinarith [mem_Ioi.mp hr]
          simp [indicator_of_notMem this]
      _ = 0 := by simp
  have hpr : ∀ θ ∈ Ico 0 (Real.pi / 2), h θ + h (θ + Real.pi / 2) ≤ ENNReal.ofReal (D ^ 2 / 2) := by
    intro θ _
    set S1 := {r : ℝ | (r * Real.cos θ, r * Real.sin θ) ∈ B'}
    set S2 := {r : ℝ | (r * Real.cos (θ + Real.pi / 2), r * Real.sin (θ + Real.pi / 2)) ∈ B'}
    have hsc := Real.sin_sq_add_cos_sq θ
    have c2 : Real.cos (θ + Real.pi / 2) = - Real.sin θ := Real.cos_add_pi_div_two θ
    have s2 : Real.sin (θ + Real.pi / 2) = Real.cos θ := Real.sin_add_pi_div_two θ
    have h1 : ∀ r ∈ S1, 0 < r → r ≤ D := by
      intro r hr hrp
      have := hnorm _ hr
      simp only at this
      have e : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * hsc
      nlinarith
    have h2 : ∀ r ∈ S2, 0 < r → r ≤ D := by
      intro r hr hrp
      have := hnorm _ hr
      simp only [c2, s2] at this
      have e : (r * -Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * hsc
      nlinarith
    have h12 : ∀ r ∈ S1, ∀ s ∈ S2, 0 < r → 0 < s → r ^ 2 + s ^ 2 ≤ D ^ 2 := by
      intro r hr s hs _ _
      have := hpair _ hr _ hs
      simp only [c2, s2] at this
      have e : (r * Real.cos θ - s * -Real.sin θ) ^ 2 + (r * Real.sin θ - s * Real.cos θ) ^ 2
          = r ^ 2 + s ^ 2 := by
        linear_combination (r ^ 2 + s ^ 2) * hsc
      linarith
    obtain ⟨a, b, ha0, hb0, hab, ha, hb⟩ := pair_bound S1 S2 D hD0 h1 h2 h12
    have hA : h θ ≤ ENNReal.ofReal (a ^ 2 / 2) := by
      rw [← lint_Ioc a ha0]
      refine setLIntegral_mono' measurableSet_Ioi (fun r hr => ?_)
      by_cases hm : (r * Real.cos θ, r * Real.sin θ) ∈ B'
      · have : r ∈ Iic a := ha r hm hr
        simp [indicator_of_mem hm, indicator_of_mem this]
      · simp [indicator_of_notMem hm]
    have hB2 : h (θ + Real.pi / 2) ≤ ENNReal.ofReal (b ^ 2 / 2) := by
      rw [← lint_Ioc b hb0]
      refine setLIntegral_mono' measurableSet_Ioi (fun r hr => ?_)
      by_cases hm : (r * Real.cos (θ + Real.pi / 2), r * Real.sin (θ + Real.pi / 2)) ∈ B'
      · have : r ∈ Iic b := hb r hm hr
        simp [indicator_of_mem hm, indicator_of_mem this]
      · simp [indicator_of_notMem hm]
    calc h θ + h (θ + Real.pi / 2) ≤ ENNReal.ofReal (a ^ 2 / 2) + ENNReal.ofReal (b ^ 2 / 2) :=
          add_le_add hA hB2
      _ = ENNReal.ofReal ((a ^ 2 + b ^ 2) / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (D ^ 2 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  have hshift : ∫⁻ θ in Ico (Real.pi / 2) Real.pi, h θ
      = ∫⁻ θ in Ico 0 (Real.pi / 2), h (θ + Real.pi / 2) := by
    have hpre : (fun x : ℝ => x + Real.pi / 2) ⁻¹' Ico (Real.pi / 2) Real.pi = Ico 0 (Real.pi / 2) := by
      ext x; simp only [mem_preimage, mem_Ico]; constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    rw [← hpre]
    exact ((measurePreserving_add_right volume (Real.pi / 2)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight _) h _).symm
  have hcover : Ioo (-Real.pi) Real.pi ⊆ Ioo (-Real.pi) 0 ∪ (Ico 0 (Real.pi / 2) ∪ Ico (Real.pi / 2) Real.pi) := by
    intro x hx
    rcases lt_or_ge x 0 with h0 | h0
    · exact Or.inl ⟨hx.1, h0⟩
    · rcases lt_or_ge x (Real.pi / 2) with h3 | h3
      · exact Or.inr (Or.inl ⟨h0, h3⟩)
      · exact Or.inr (Or.inr ⟨h3, hx.2⟩)
  rw [hvol, hpolar]
  calc ∫⁻ θ in Ioo (-Real.pi) Real.pi, h θ
      ≤ ∫⁻ θ in Ioo (-Real.pi) 0 ∪ (Ico 0 (Real.pi / 2) ∪ Ico (Real.pi / 2) Real.pi), h θ :=
        lintegral_mono_set hcover
    _ ≤ (∫⁻ θ in Ioo (-Real.pi) 0, h θ) + ((∫⁻ θ in Ico 0 (Real.pi / 2), h θ) +
          ∫⁻ θ in Ico (Real.pi / 2) Real.pi, h θ) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ ≤ 0 + ∫⁻ θ in Ico 0 (Real.pi / 2), (h θ + h (θ + Real.pi / 2)) := by
        rw [hshift]
        refine add_le_add ?_ ?_
        · calc ∫⁻ θ in Ioo (-Real.pi) 0, h θ ≤ ∫⁻ θ in Ioo (-Real.pi) 0, 0 :=
                setLIntegral_mono' measurableSet_Ioo hneg
            _ = 0 := by simp
        · exact le_lintegral_add _ _
    _ ≤ 0 + ∫⁻ θ in Ico 0 (Real.pi / 2), ENNReal.ofReal (D ^ 2 / 2) := by
        exact add_le_add le_rfl (setLIntegral_mono' measurableSet_Ico hpr)
    _ = ENNReal.ofReal (Real.pi / 4 * D ^ 2) := by
        rw [zero_add, setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma isoE (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : MeasurableSet A) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    volume A ≤ ENNReal.ofReal (Real.pi / 4 * D ^ 2) := by
  let T := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hT : MeasurePreserving T :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have h1 : volume (T.symm ⁻¹' A) = volume A :=
    hT.symm.measure_preimage hA.nullMeasurableSet
  rw [← h1]
  refine iso2 _ (T.symm.measurable hA) D hD0 (fun p hp q hq => ?_)
  have hd := hD _ hp _ hq
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hd
  have e0 : ∀ p : ℝ × ℝ, (T.symm p) 0 = p.1 := fun p => rfl
  have e1 : ∀ p : ℝ × ℝ, (T.symm p) 1 = p.2 := fun p => rfl
  rw [e0, e0, e1, e1, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at hd
  have hX : 0 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by positivity
  have := Real.sq_sqrt hX
  nlinarith [Real.sqrt_nonneg ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)]

lemma ball_sub (R : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ R)
    (s : ℝ) (hs : 0 ≤ s) (hsd : s < Metric.infDist x (frontier R)) :
    Metric.closedBall x s ⊆ R := by
  set r := Metric.infDist x (frontier R)
  have hr : 0 < r := lt_of_le_of_lt hs hsd
  have hfr : ∀ z ∈ Metric.ball x r, z ∉ frontier R := by
    intro z hz hzf
    have := Metric.infDist_le_dist_of_mem (x := x) hzf
    rw [Metric.mem_ball, dist_comm] at hz
    linarith
  have hcov : Metric.ball x r ⊆ interior R ∪ (closure R)ᶜ := by
    intro z hz
    by_cases hc : z ∈ closure R
    · left
      by_contra hi
      exact hfr z hz ⟨hc, hi⟩
    · right; exact hc
  have hxi : x ∈ interior R := by
    by_contra hi
    exact hfr x (Metric.mem_ball_self hr) ⟨subset_closure hx, hi⟩
  have hsub := (convex_ball x r).isPreconnected.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.mpr interior_subset_closure) hcov
    ⟨x, Metric.mem_ball_self hr, hxi⟩
  intro z hz
  exact interior_subset (hsub (Metric.closedBall_subset_ball hsd hz))

lemma key_dist (R : Set (EuclideanSpace ℝ (Fin 2))) (hb : Bornology.IsBounded R)
    (hdiam : Metric.diam R ≤ 1) (t : ℝ) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ R) (hy : y ∈ R) (hxd : t < Metric.infDist x (frontier R))
    (hyd : t < Metric.infDist y (frontier R)) : dist x y + 2 * t ≤ 1 := by
  classical
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  set u : EuclideanSpace ℝ (Fin 2) := if x = y then e else ‖x - y‖⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    by_cases h : x = y
    · simp [u, h, he]
    · simp only [u, h, if_false]
      exact norm_smul_inv_norm (sub_ne_zero.mpr h)
  have hray : SameRay ℝ (x - y) u := by
    by_cases h : x = y
    · simp [h, SameRay.zero_left]
    · simp only [u, h, if_false]
      exact SameRay.sameRay_nonneg_smul_right _ (inv_nonneg.mpr (norm_nonneg _))
  have hP : x + t • u ∈ R := ball_sub R x hx t ht.le hxd (by
    rw [Metric.mem_closedBall, dist_eq_norm]; simp [norm_smul, hu, abs_of_pos ht])
  have hQ : y - t • u ∈ R := ball_sub R y hy t ht.le hyd (by
    rw [Metric.mem_closedBall, dist_eq_norm]; simp [norm_smul, hu, abs_of_pos ht])
  have hPQ := Metric.dist_le_diam_of_mem hb hP hQ
  have heq : x + t • u - (y - t • u) = (x - y) + (2 * t) • u := by module
  rw [dist_eq_norm, heq, (hray.nonneg_smul_right (by positivity : (0:ℝ) ≤ 2 * t)).norm_add,
    norm_smul, hu, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 * t), mul_one] at hPQ
  rw [dist_eq_norm]; linarith

lemma G_integral : ∫ t in Ioi (0:ℝ), (Ioc (0:ℝ) (1/2)).indicator
    (fun t => Real.pi / 4 * (1 - 2 * t) ^ 2) t = Real.pi / 24 := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -(Real.pi / 24) * (1 - 2 * t) ^ 3)]
  · norm_num
  · intro t _
    have := ((((hasDerivAt_id' t).const_mul 2).const_sub 1).pow 3).const_mul (-(Real.pi / 24))
    exact this.congr_deriv (by push_cast; ring)
  · exact (by fun_prop : Continuous (fun t : ℝ => Real.pi / 4 * (1 - 2 * t) ^ 2)).intervalIntegrable _ _

end OMA.W293

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_484748.main := by
  intro R hR hb hdiam
  unfold OMA.S_mo_484748.weightedArea
  set d := fun x => Metric.infDist x (frontier R) with hd
  have hdc : Continuous d := Metric.continuous_infDist_pt _
  by_cases hi : Integrable d (volume.restrict R)
  swap
  · rw [integral_undef hi]; positivity
  rw [hi.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun x => Metric.infDist_nonneg)]
  rw [← OMA.W293.G_integral]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => measureReal_nonneg) ?_ ?_
  · exact ((by fun_prop : Continuous (fun t : ℝ => Real.pi / 4 * (1 - 2 * t) ^ 2)).integrableOn_Ioc.integrable_indicator measurableSet_Ioc).integrableOn
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht : 0 < t := ht
  have hmeasS : MeasurableSet {x | t < d x} := measurableSet_lt measurable_const hdc.measurable
  show (volume.restrict R).real {a | t < d a} ≤ _
  rw [measureReal_def, Measure.restrict_apply hmeasS]
  set S := {x | t < d x} ∩ R
  have hG0 : 0 ≤ (Ioc (0:ℝ) (1/2)).indicator (fun t => Real.pi / 4 * (1 - 2 * t) ^ 2) t :=
    indicator_nonneg (fun _ _ => by positivity) _
  rcases S.eq_empty_or_nonempty with hS | ⟨x0, hx0⟩
  · rw [hS]; simpa using hG0
  have hkey : ∀ x ∈ S, ∀ y ∈ S, dist x y + 2 * t ≤ 1 := fun x hx y hy =>
    OMA.W293.key_dist R hb hdiam t ht x y hx.2 hy.2 hx.1 hy.1
  have ht2 : t ≤ 1 / 2 := by have := hkey x0 hx0 x0 hx0; simp at this; linarith
  rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) (1/2) from ⟨ht, ht2⟩)]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have := OMA.W293.isoE S (hmeasS.inter hR) (1 - 2 * t) (by linarith) (fun x hx y hy => by
    linarith [hkey x hx y hy])
  convert this using 2
