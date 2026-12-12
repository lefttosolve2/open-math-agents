import OMAStatements.S_mo_112758

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace OMA.VitushkinProof

open OMA.S_mo_112758

private theorem eventually_small {P : ℝ≥0 → Prop} {b : ℝ≥0} (hb : 0 < b)
    (h : ∀ r, 0 < r → r < b → P r) : ∀ᶠ r in 𝓝[>] 0, P r := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with r hr hrb
  exact h r hr hrb

private theorem covering_finite {X : Type*} [MetricSpace X] {F : Set X} (hF : IsCompact F)
    {r : ℝ≥0} (hr : 0 < r) : N r F ≠ ⊤ := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨C, hCF, hC, hcover⟩ := hF.finite_cover_balls hr'
  have hcover' : Metric.IsCover r F C := Metric.isCover_iff_subset_iUnion_closedBall.2
    (hcover.trans (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall))
  exact ne_of_lt ((hcover'.coveringNumber_le_encard hCF).trans_lt hC.encard_lt_top)

private theorem finite_lower_bound {A : Type*} (s : Finset A) (f : A → ℝ≥0)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ d : ℝ≥0, 0 < d ∧ ∀ x ∈ s, d < f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d, hd, hds⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfa := hf a (Finset.mem_insert_self a s)
    refine ⟨min (f a / 2) d, lt_min (by positivity) hd, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (min_le_left ..).trans_lt (div_lt_self hfa (by norm_num))
    · exact (min_le_right ..).trans_lt (hds x hx)

private theorem covering_grows {X : Type*} [MetricSpace X] {F : Set X} (hF : F.Infinite) (m : ℕ) :
    ∀ᶠ r in 𝓝[>] 0, (m : ℕ∞) ≤ N r F := by
  classical
  obtain ⟨D, hDF, hDm⟩ := exists_subset_encard_eq (s := F) (k := (m : ℕ∞))
    (by simp [hF.encard_eq])
  have hD : D.Finite := encard_ne_top_iff.mp (by simp [hDm])
  let P := (hD.toFinset ×ˢ hD.toFinset).filter fun p => p.1 ≠ p.2
  obtain ⟨d, hd, hdist⟩ := finite_lower_bound P (fun p => nndist p.1 p.2) (by
    intro p hp
    exact pos_iff_ne_zero.mpr (fun hz => (Finset.mem_filter.mp hp).2 (nndist_eq_zero.mp hz)))
  refine eventually_small (b := d / 2) (by positivity) fun r _ hr => ?_
  have hsep : Metric.IsSeparated ((2 * r : ℝ≥0) : ℝ≥0∞) D := by
    intro x hx y hy hxy
    have hp : (x, y) ∈ P := by simp [P, hx, hy, hxy]
    have hxr : 2 * r < nndist x y :=
      (by simpa [mul_comm] using (lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mp hr :
        2 * r < d).trans (hdist _ hp)
    rw [edist_nndist]
    exact_mod_cast hxr
  calc
    (m : ℕ∞) = D.encard := hDm.symm
    _ ≤ Metric.packingNumber (2 * r) F := hsep.encard_le_packingNumber hDF
    _ ≤ Metric.externalCoveringNumber r F := Metric.packingNumber_two_mul_le_externalCoveringNumber r F
    _ ≤ N r F := Metric.externalCoveringNumber_le_coveringNumber r F

private theorem entropy_grows {X : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) (hi : F.Infinite) :
    Tendsto (fun r => entropy r F) (𝓝[>] 0) atTop := by
  refine (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_atTop.2 fun a => ?_)
  obtain ⟨m, hm⟩ := exists_nat_ge a
  filter_upwards [covering_grows hi m, self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with r hr hp
  have hm' := ENat.toNat_le_toNat hr (covering_finite hF hp)
  exact hm.trans (by exact_mod_cast hm')

private theorem entropy_mono_count {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : Set X} {G : Set Y} {r s : ℝ≥0} (hF : F.Nonempty) (hfin : N s G ≠ ⊤)
    (hN : N r F ≤ N s G) : entropy r F ≤ entropy s G := by
  have hpos : 0 < (N r F).toNat := by
    exact ENat.toNat_pos (ne_of_gt (Metric.coveringNumber_pos_iff.mpr hF)) (ne_top_of_le_ne_top hfin hN)
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hpos) (by
    exact_mod_cast ENat.toNat_le_toNat hN hfin)

private theorem qualifies_one_prefix {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {L : ℕ → X → Y} {F : Set X} (hF : IsCompact F) (hi : F.Infinite)
    {n : ℕ} (hGn : IsCompact (sample L n F)) (hGi : (sample L n F).Infinite) : Easy L F := by
  let G := sample L n F
  -- At radius √r in the measurement space, record the source radii with no larger cover.
  -- The added terms keep the source radius above this threshold and eventually above B * r.
  let threshold (r : ℝ≥0) := {s : ℝ≥0 | 0 < s ∧ N s F ≤ N (NNReal.sqrt r) G}
  have hBound (r : ℝ≥0) : BddBelow (threshold r) := ⟨0, fun _ _ => bot_le⟩
  have hNonempty (r : ℝ≥0) : (threshold r).Nonempty := by
    obtain ⟨x, hx⟩ := hi.nonempty
    obtain ⟨y, hy, hmax⟩ := hF.exists_isMaxOn hi.nonempty
      ((continuous_id.dist continuous_const).continuousOn (s := F) :
        ContinuousOn (fun z => dist z x) F)
    let s := nndist y x + 1
    have hs : 0 < s := by dsimp [s]; positivity
    have hcover : Metric.IsCover s F {x} := by
      refine Metric.isCover_iff_subset_iUnion_closedBall.2 fun z hz => ?_
      refine mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨mem_singleton x, ?_⟩⟩
      have hzx : dist z x ≤ dist y x := hmax hz
      exact Metric.mem_closedBall.2 (by
        simpa [s] using hzx.trans (show dist y x ≤ dist y x + 1 by linarith))
    have h_one : N s F ≤ 1 := by
      simpa using hcover.coveringNumber_le_encard (singleton_subset_iff.mpr hx)
    have h_pos : 0 < N (NNReal.sqrt r) G := Metric.coveringNumber_pos_iff.mpr hGi.nonempty
    exact ⟨s, hs, h_one.trans (Order.one_le_iff_pos.mpr h_pos)⟩
  let d (r : ℝ≥0) := 2 * r + NNReal.sqrt r + sInf (threshold r)
  have hd_le (r : ℝ≥0) : 2 * r ≤ d r :=
    (le_self_add : 2 * r ≤ 2 * r + NNReal.sqrt r).trans le_self_add
  have hd_root (r : ℝ≥0) : NNReal.sqrt r ≤ d r :=
    (le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ 2 * r from zero_le)).trans le_self_add
  have hd_pos (r : ℝ≥0) (hr : 0 < r) : 0 < d r :=
    (show 0 < (2 : ℝ≥0) * r by positivity).trans_le (hd_le r)
  have hd_mono : Monotone d := by
    intro r s hrs
    refine add_le_add (add_le_add (by gcongr) (NNReal.sqrt_le_sqrt.mpr hrs)) ?_
    apply csInf_le_csInf (hBound r) (hNonempty s)
    intro a ha
    exact ⟨ha.1, ha.2.trans (Metric.coveringNumber_anti (NNReal.sqrt_le_sqrt.mpr hrs))⟩
  have hroot : Tendsto NNReal.sqrt (𝓝[>] (0 : ℝ≥0)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within NNReal.sqrt
    · have hc := NNReal.continuous_sqrt.continuousAt (x := (0 : ℝ≥0))
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with r hr using
        NNReal.sqrt_pos.mpr hr
  have hd_zero : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => by exact (not_lt_of_ge (by positivity : 0 ≤ a) ha).elim, ?_⟩
    intro b hb
    have hbp : 0 < b / 2 := by positivity
    have hfin := covering_finite hF hbp
    have hcnt : ∀ᶠ r in 𝓝[>] 0, N (b / 2) F ≤ N (NNReal.sqrt r) G := by
      have h := hroot.eventually (covering_grows hGi (N (b / 2) F).toNat)
      simpa [ENat.natCast_toNat hfin] using h
    have hroot_zero : Tendsto NNReal.sqrt (𝓝[>] (0 : ℝ≥0)) (𝓝 0) :=
      hroot.mono_right nhdsWithin_le_nhds
    have hsmall_root := (tendsto_order.1 hroot_zero).2 (b / 4) (by positivity)
    filter_upwards [hcnt, eventually_small (b := b / 8) (by positivity) (fun r _ hr => hr),
      hsmall_root] with r hr hrsmall hsqrt
    have hInf := csInf_le (hBound r) (show b / 2 ∈ threshold r from ⟨hbp, hr⟩)
    have hsum : 2 * r + NNReal.sqrt r + b / 2 < b := by
      exact_mod_cast (show 2 * (r : ℝ) + (NNReal.sqrt r : ℝ) + (b : ℝ) / 2 < (b : ℝ) by
        have hh : (r : ℝ) < (b : ℝ) / 8 := by exact_mod_cast hrsmall
        have hs : (NNReal.sqrt r : ℝ) < (b : ℝ) / 4 := by exact_mod_cast hsqrt
        linarith)
    exact (add_le_add_right hInf _).trans_lt hsum
  have hNle (r : ℝ≥0) (hr : 0 < r) : N (d r) F ≤ N (NNReal.sqrt r) G := by
    have hlt : sInf (threshold r) < d r := lt_add_of_pos_left _ (by positivity)
    obtain ⟨s, hs, hsd⟩ := exists_lt_of_csInf_lt (hNonempty r) hlt
    exact (Metric.coveringNumber_anti hsd.le).trans hs.2
  have hd_right : Tendsto d (𝓝[>] 0) (𝓝[>] 0) :=
    by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd_zero
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with r hr using hd_pos r hr
  have hEntropy : Tendsto (fun r => entropy (d r) F) (𝓝[>] 0) atTop :=
    (entropy_grows hF hi).comp hd_right
  refine ⟨d, hd_mono, hd_le, hd_zero, fun B hB => ?_⟩
  have hGood : ∀ᶠ r in 𝓝[>] 0, qualifies L F (B * r) (d r) n := by
    refine eventually_small (b := (B * B)⁻¹) (by positivity) fun r hp hr => ?_
    have hrad : B * r ≤ NNReal.sqrt r := by
      apply (NNReal.le_sqrt_iff_sq_le).2
      have hinv : (B * B) * r ≤ 1 := by
        calc
          (B * B) * r ≤ (B * B) * (B * B)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ (mul_ne_zero hB.ne' hB.ne')
      calc
        (B * r) ^ 2 = ((B * B) * r) * r := by ring
        _ ≤ r := by simpa using (show ((B * B) * r) * r ≤ 1 * r by gcongr)
    have hfin : N (B * r) G ≠ ⊤ := covering_finite hGn (mul_pos hB hp)
    exact ⟨hrad.trans (hd_root r), covering_finite hF (hd_pos r hp), hfin,
      entropy_mono_count hi.nonempty hfin
      ((hNle r hp).trans (Metric.coveringNumber_anti hrad))⟩
  refine ⟨hGood.mono fun r hr => ⟨n, hr⟩, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun r => (nu L F (B * r) (d r) : ℝ) / entropy (d r) F)
    tendsto_const_nhds (tendsto_const_nhds.div_atTop hEntropy : Tendsto
      (fun r => (n : ℝ) / entropy (d r) F) (𝓝[>] 0) (𝓝 0))
  · filter_upwards [hEntropy.eventually_gt_atTop 0] with r hr
    exact div_nonneg (by positivity) hr.le
  · filter_upwards [hGood, hEntropy.eventually_gt_atTop 0] with r hr hpos
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sInf_le hr) hpos.le

private theorem compact_segment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  refine isCompact_Icc.image ?_
  change Continuous (fun t : ℝ => AffineMap.lineMap x y t)
  simp only [AffineMap.lineMap_apply]
  fun_prop

private theorem infinite_segment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hxy : x ≠ y) : (segment ℝ x y).Infinite := by
  rw [segment_eq_image_lineMap]
  apply Infinite.image
  · exact (AffineMap.lineMap_injective ℝ hxy).injOn
  · exact (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono Ioo_subset_Icc_self

private theorem sample_segment {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) (n : ℕ) (x y : X) :
    sample (fun j z => L j z) n (segment ℝ x y) =
      segment ℝ (fun i : Fin n => L i.val x) (fun i : Fin n => L i.val y) := by
  simp only [sample, segment_eq_image_lineMap, Set.image_image]
  congr 1
  funext t i
  simp [AffineMap.lineMap_apply]

private theorem easy_linear_nonconstant {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) {F : Set X}
    (hc : IsCompact F) (hv : Convex ℝ F) (hi : F.Infinite)
    (hcont : ∀ j, ContinuousOn (L j) F) {j : ℕ} {x y : X}
    (hx : x ∈ F) (hy : y ∈ F) (hxy : L j x ≠ L j y) :
    Easy (fun i z => L i z) F := by
  let n := j + 1
  have hne : (fun i : Fin n => L i.val x) ≠ (fun i : Fin n => L i.val y) :=
    fun h => hxy (congrFun h ⟨j, Nat.lt_succ_self j⟩)
  refine qualifies_one_prefix hc hi (n := n) (hc.image_of_continuousOn ?_) ?_
  · exact continuousOn_pi.2 fun i => hcont i.val
  · apply Infinite.mono (s := sample (fun i z => L i z) n (segment ℝ x y))
    · exact image_mono (hv.segment_subset hx hy)
    · rw [sample_segment]
      exact infinite_segment hne

private theorem easy_not_constant {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {L : ℕ → X → Y} {F : Set X} (hc : IsCompact F) (hi : F.Infinite)
    (he : Easy L F) : ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y := by
  classical
  by_contra! hall
  obtain ⟨x, hx⟩ := hi.nonempty
  have hsingle (n : ℕ) : sample L n F = {fun i : Fin n => L i.val x} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_singleton_iff.mpr (funext fun i => hall i.val y x hy hx)
    · exact singleton_subset_iff.mpr ⟨x, hx, rfl⟩
  obtain ⟨d, _, hd_le, hd, hb⟩ := he
  have hdr : Tendsto d (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with r hr
    exact (show 0 < (2 : ℝ≥0) * r by have : 0 < r := hr; positivity).trans_le (hd_le r)
  have heG := ((entropy_grows hc hi).comp hdr).eventually_gt_atTop (0 : ℝ)
  have heQ := (hb 1 (by norm_num)).1
  have heFalse : ∀ᶠ _r : ℝ≥0 in 𝓝[>] 0, False := by
    filter_upwards [heG, heQ] with r hr hq
    obtain ⟨n, _, _, _, hQ⟩ := hq
    have hz : entropy (1 * r) (sample L n F) = 0 := by
      rw [hsingle]
      simp [entropy, Metric.coveringNumber_singleton]
    exact (not_lt_of_ge (hQ.trans_eq hz)) hr
  have : (𝓝[>] (0 : ℝ≥0)).NeBot := nhdsGT_neBot _
  exact heFalse.exists.choose_spec

private theorem linear_exists {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) :
    (∃ F : Set X, IsCompact F ∧ Convex ℝ F ∧ F.Infinite ∧
      Easy (fun i x => L i x) F) ↔ ∃ i x, L i x ≠ 0 := by
  constructor
  · rintro ⟨F, hc, _, hi, he⟩
    obtain ⟨i, x, y, _, _, hxy⟩ := easy_not_constant hc hi he
    exact ⟨i, x - y, by simpa [map_sub, sub_ne_zero] using hxy⟩
  · rintro ⟨i, x, hx⟩
    have hx0 : (0 : X) ≠ x := by
      intro h
      exact hx (by simp [← h])
    let F := segment ℝ (0 : X) x
    let n := i + 1
    have hne : (fun j : Fin n => L j.val (0 : X)) ≠ (fun j : Fin n => L j.val x) := by
      intro h
      exact hx (by simpa using (congrFun h ⟨i, Nat.lt_succ_self i⟩).symm)
    refine ⟨F, compact_segment _ _, convex_segment _ _, infinite_segment hx0, ?_⟩
    apply qualifies_one_prefix (compact_segment _ _) (infinite_segment hx0) (n := n)
    · rw [sample_segment]
      exact compact_segment _ _
    · rw [sample_segment]
      exact infinite_segment hne

private theorem easy_iff_nonconstant {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) (F : Set X)
    (hc : IsCompact F) (hv : Convex ℝ F) (hi : F.Infinite)
    (hcont : ∀ i, ContinuousOn (L i) F) :
    Easy (fun i x => L i x) F ↔ ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y := by
  refine ⟨easy_not_constant hc hi, ?_⟩
  rintro ⟨i, x, y, hx, hy, hxy⟩
  exact easy_linear_nonconstant L hc hv hi hcont hx hy hxy

private theorem uniform_covering_number (T : ℝ) [Fact (0 < T)] (r : ℝ≥0)
    (F : Set C(AddCircle T, ℂ)) :
    N r F = ⨅ (A : Set C(AddCircle T, ℂ)) (_ : A ⊆ F)
      (_ : ∀ f ∈ F, ∃ g ∈ A, ∀ x : AddCircle T, dist (f x) (g x) ≤ (r : ℝ)), A.encard := by
  have hcover (A : Set C(AddCircle T, ℂ)) :
      Metric.IsCover r F A ↔
        ∀ f ∈ F, ∃ g ∈ A, ∀ x : AddCircle T, dist (f x) (g x) ≤ (r : ℝ) := by
    simp only [Metric.isCover_iff_subset_iUnion_closedBall, Set.subset_def, Set.mem_iUnion,
      Metric.mem_closedBall, exists_prop, ContinuousMap.dist_le r.coe_nonneg]
  change Metric.coveringNumber r F = _
  simp_rw [Metric.coveringNumber, hcover]

private noncomputable def fourierCoefficientMap (T : ℝ) [Fact (0 < T)] (k : ℤ) :
    CircleL2 T →L[ℝ] ℂ :=
  (innerSL ℂ (fourierBasis (T := T) k)).restrictScalars ℝ

private theorem fourierCoefficientMap_apply (T : ℝ) [Fact (0 < T)] (k : ℤ) (f : CircleL2 T) :
    fourierCoefficientMap T k f = fourierCoeff f k :=
  (HilbertBasis.repr_apply_apply fourierBasis f k).symm.trans (fourierBasis_repr f k)

private theorem fourierL2_injective (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierL2 T order j f) := by
  intro f g h
  apply (fourierBasis (T := T)).repr.injective
  ext k
  obtain ⟨j, rfl⟩ := order.surjective k
  simpa only [fourierBasis_repr, FourierL2] using congrFun h j

private theorem easy_fourierL2 (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) (F : Set (CircleL2 T))
    (hc : IsCompact F) (hv : Convex ℝ F) (hi : F.Infinite) : Easy (FourierL2 T order) F := by
  let L (j : ℕ) : CircleL2 T →L[ℝ] ℂ := fourierCoefficientMap T (order j)
  have hL (j : ℕ) (f : CircleL2 T) : L j f = FourierL2 T order j f :=
    fourierCoefficientMap_apply T (order j) f
  obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
  have hn : ∃ j, L j x ≠ L j y := by
    by_contra! h
    exact hxy (fourierL2_injective T order (funext fun j => by simpa only [hL] using h j))
  obtain ⟨j, hj⟩ := hn
  have he := easy_linear_nonconstant (fun i => (L i).toLinearMap) hc hv hi
    (fun i => (L i).continuous.continuousOn) hx hy hj
  simpa only [ContinuousLinearMap.coe_coe, hL] using he

private theorem easy_fourierUniform (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierUniform T order j f) ∧
    ∀ F : Set C(AddCircle T, ℂ),
      IsCompact F → Convex ℝ F → F.Infinite → Easy (FourierUniform T order) F := by
  let J : C(AddCircle T, ℂ) →L[ℝ] CircleL2 T :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℝ
  -- The Haar coefficients agree on the continuous function and its L² representative.
  have hcoeff (j : ℕ) (f : C(AddCircle T, ℂ)) :
      FourierL2 T order j (J f) = fourierCoeff f (order j) := by
    change fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℝ f) (order j) = _
    exact congrFun (fourierCoeff_congr_ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) AddCircle.haarAddCircle f)) (order j)
  have hsplit (j : ℕ) (f : C(AddCircle T, ℂ)) :
      Complex.equivRealProdCLM (FourierL2 T order j (J f)) = FourierUniform T order j f := by
    rw [hcoeff]
    rfl
  have hinj : Function.Injective (fun f j => FourierUniform T order j f) := by
    intro f g h
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
      (AddCircle.haarAddCircle (T := T))
    apply fourierL2_injective T order
    funext j
    change FourierL2 T order j (J f) = FourierL2 T order j (J g)
    apply Complex.equivRealProdCLM.injective
    rw [hsplit, hsplit]
    exact congrFun h j
  refine ⟨hinj, fun F hc hv hi => ?_⟩
  let L (j : ℕ) : C(AddCircle T, ℂ) →L[ℝ] ℝ × ℝ :=
    Complex.equivRealProdCLM.toContinuousLinearMap.comp
      ((fourierCoefficientMap T (order j)).comp J)
  have hL (j : ℕ) (f : C(AddCircle T, ℂ)) : L j f = FourierUniform T order j f := by
    change Complex.equivRealProdCLM (fourierCoefficientMap T (order j) (J f)) = _
    rw [fourierCoefficientMap_apply]
    exact hsplit j f
  obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
  obtain ⟨j, hj⟩ : ∃ j, L j x ≠ L j y := by
    by_contra! h
    exact hxy (hinj (funext fun j => by simpa only [hL] using h j))
  have he := easy_linear_nonconstant (fun i => (L i).toLinearMap) hc hv hi
    (fun i => (L i).continuous.continuousOn) hx hy hj
  simpa only [ContinuousLinearMap.coe_coe, hL] using he

end OMA.VitushkinProof

open OMA.VitushkinProof OMA.S_mo_112758

theorem OMA.solution : type_of% @OMA.S_mo_112758.main :=
  ⟨fun _ _ hF hi ⟨_, hcompact, hinfinite⟩ => qualifies_one_prefix hF hi hcompact hinfinite,
    linear_exists, easy_iff_nonconstant, uniform_covering_number, easy_fourierUniform,
    easy_fourierL2⟩
