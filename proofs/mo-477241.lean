import OMAStatements.S_mo_477241
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace OMA.Pulse

abbrev Raw := ℝ × (ℝ≥0 → ℝ)
abbrev QR := {q : ℚ // 0 < q ∧ q < 1}
abbrev Ph := Ioo (0:ℝ) 1
noncomputable abbrev time (q : QR) : ℝ≥0 := ⟨(q.1:ℝ),by exact_mod_cast q.2.1.le⟩
noncomputable abbrev shape (δ x s : ℝ) : ℝ := (Icc 0 δ).indicator (fun _ : ℝ => (1 : ℝ)) (Int.fract (s-x))
noncomputable def code (δ x : ℝ) (q : QR) : ℝ := ∫ s in (0:ℝ)..(q.1:ℝ), shape δ x s
noncomputable def vector {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (A : ℝ) (ω : Ω) (q : QR) := limsup (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Y (k+time q) ω - Y k ω)) atTop / A
noncomputable def decoder (δ : ℝ) : (QR → ℝ) → Ph := by
  have : Nonempty Ph := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  exact Classical.epsilon fun g => Measurable g ∧ ∀ x : Ph, g (code δ x) = x

lemma shape_integrable (δ x a b : ℝ) : IntervalIntegrable (shape δ x) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' ((measurable_const.indicator measurableSet_Icc).comp (measurable_id.sub measurable_const).fract).aestronglyMeasurable (ae_of_all _ (fun s => by simp only [shape, Set.indicator_apply]; split <;> norm_num))
lemma shape_on_unit {δ x s : ℝ} (h : 0 ≤ s-x) (h' : s-x < 1) : shape δ x s = if s-x ≤ δ then 1 else 0 := by
  simp [shape, Int.fract_eq_self.mpr ⟨h,h'⟩, h, Set.indicator_apply]
lemma shape_before_unit {δ x s : ℝ} (h : -1 ≤ s-x) (h' : s-x < 0) : shape δ x s = if s-x+1 ≤ δ then 1 else 0 := by
  have hz : Int.fract (s-x+1) = s-x+1 := Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  simp only [Int.fract_add_one] at hz
  simp [shape, hz, show 0 ≤ s-x+1 by linarith, Set.indicator_apply]
lemma different_arc {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hx : x ∈ Ph) (hy : y ∈ Ph) (hxy : x < y) :
    ∃ a b u v : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ u ≠ v ∧ ∀ s ∈ Ioo a b, shape δ x s = u ∧ shape δ y s = v := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  by_cases h : δ ≤ x-y+1
  · refine ⟨x,min y (x+δ),1,0,hx.le,lt_min hxy (by linarith), (min_le_left _ _).trans hy'.le, one_ne_zero, ?_⟩
    rintro s ⟨hs,hs'⟩
    have ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
    rw [shape_on_unit (by linarith : 0 ≤ s-x) (by linarith), shape_before_unit (by linarith : -1 ≤ s-y) (by linarith)]
    simp [show s-x ≤ δ by linarith,show ¬ s-y+1 ≤ δ by linarith]
  · refine ⟨max 0 (x+δ-1), x,0,1,le_max_left _ _, max_lt hx (by linarith), hx'.le,zero_ne_one, ?_⟩
    rintro s ⟨hs,hs'⟩
    have ⟨hs₁,hs₂⟩ := max_lt_iff.mp hs
    rw [shape_before_unit (by linarith : -1 ≤ s-x) (by linarith), shape_before_unit (by linarith : -1 ≤ s-y) (by linarith)]
    simp [show ¬ s-x+1 ≤ δ by linarith,show s-y+1 ≤ δ by linarith]
lemma code_ne {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hx : x ∈ Ph) (hy : y ∈ Ph) (hxy : x < y) : code δ x ≠ code δ y := by
  intro he
  obtain ⟨a,b,u,v,ha,hab,hb,huv,hg⟩ := different_arc hδ hδ' hx hy hxy
  obtain ⟨p,hap,hpb⟩ := exists_rat_btwn hab
  obtain ⟨q,hpq,hqb⟩ := exists_rat_btwn hpb
  let i : QR := ⟨p, by exact_mod_cast ha.trans_lt hap, by exact_mod_cast hpb.trans_le hb⟩
  let j : QR := ⟨q, by exact_mod_cast ha.trans_lt (hap.trans hpq), by exact_mod_cast hqb.trans_le hb⟩
  have h1 := congrFun he i
  have h2 := congrFun he j
  dsimp only [code,i,j] at h1 h2
  have splitI (w : ℝ) := intervalIntegral.integral_add_adjacent_intervals (shape_integrable δ w 0 p) (shape_integrable δ w p q)
  have heI : (∫ s in (p:ℝ)..(q:ℝ), shape δ x s) = ∫ s in (p:ℝ)..(q:ℝ), shape δ y s := by linarith only [splitI x,splitI y,h1,h2]
  have hI : ∀ s ∈ uIcc (p:ℝ) (q:ℝ), s ∈ Ioo a b := fun s hs => by rw [uIcc_of_le hpq.le] at hs; exact ⟨hap.trans_le hs.1,hs.2.trans_lt hqb⟩
  rw [intervalIntegral.integral_congr (fun s hs => (hg s (hI s hs)).1),intervalIntegral.integral_congr (fun s hs => (hg s (hI s hs)).2)] at heI
  simp only [intervalIntegral.integral_const,smul_eq_mul] at heI
  exact huv (mul_left_cancel₀ (sub_ne_zero.mpr hpq.ne') heI)
lemma decoder_ok {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) : Measurable (decoder δ) ∧ ∀ x : Ph, decoder δ (code δ x) = x := by
  have : StandardBorelSpace Ph := measurableSet_Ioo.standardBorel
  have : Nonempty Ph := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  let f := fun x : Ph => code δ x
  have hm : Measurable f := by
    apply measurable_pi_lambda
    intro q
    change Measurable (fun x : Ph => ∫ s in (0:ℝ)..(q.val:ℝ), shape δ x s)
    simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ q.val by exact_mod_cast q.property.1.le)]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact ((measurable_const.indicator measurableSet_Icc).comp (measurable_snd.sub (measurable_subtype_coe.comp measurable_fst)).fract).stronglyMeasurable
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · exact code_ne hd hd' x.property y.property h he
    · exact code_ne hd hd' y.property x.property h he.symm
  let emb := hm.measurableEmbedding hi
  have hex : ∃ g : (QR → ℝ) → Ph, Measurable g ∧ ∀ x : Ph, g (code δ x) = x := ⟨emb.invFun,emb.measurable_invFun,emb.leftInverse_invFun⟩
  exact Classical.epsilon_spec hex

lemma drift_shift (δ x : ℝ) (k : ℕ) (r : ℝ≥0) :
    (∫ s in Icc (0 : ℝ) ((k:ℝ)+r), shape δ x s) - (∫ s in Icc (0 : ℝ) k, shape δ x s) = ∫ s in (0:ℝ)..r, shape δ x s := by
  have hper (s : ℝ) : shape δ x (s+k) = shape δ x s := by simp [shape, show s + k - x = s - x + k by ring]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (shape_integrable δ x 0 k) (shape_integrable δ x k (k+r))
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := (r:ℝ)) (shape δ x) (k:ℝ)
  simp only [hper, zero_add, add_comm (r:ℝ) (k:ℝ)] at h2
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show 0 ≤ (k:ℝ) + r by positivity), ← intervalIntegral.integral_of_le (show 0 ≤ (k:ℝ) by positivity)]
  linarith
lemma average_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal W P) (r : ℝ≥0) (hr : r ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (W (k+r) ω - W k ω)) atTop (𝓝 0) := by
  let V := fun (k : ℕ) (ω : Ω) => W (k+r) ω - W k ω
  have hi : ∀ i j : ℕ, i < j → IndepFun (V i) (V j) P := by
    intro i j hij
    have hle : (i : ℝ≥0) + r ≤ j := calc
      _ ≤ (i : ℝ≥0) + 1 := by gcongr
      _ ≤ j := by exact_mod_cast hij
    let a : Set.Iic (j : ℝ≥0) := ⟨i+r, hle⟩
    let b : Set.Iic (j : ℝ≥0) := ⟨i, by change (i:ℝ≥0) ≤ j; exact_mod_cast hij.le⟩
    exact ((h.indepFun_shift j).comp (measurable_pi_apply r) ((measurable_pi_apply a).sub (measurable_pi_apply b))).symm
  have hv (i : ℕ) : HasLaw (V i) (gaussianReal 0 r) P := (h.shift i).hasLaw_eval r
  have hind : Pairwise (fun i j => IndepFun (V i) (V j) P) := fun _ _ hij => (lt_or_gt_of_ne hij).elim (hi _ _) (fun hh => (hi _ _ hh).symm)
  have hint : Integrable (V 0) P := by simpa [V] using (h.shift 0).integrable_eval r
  have ha := strong_law_ae V hint hind (fun i => (hv i).identDistrib (hv 0))
  have hm : (∫ ω, V 0 ω ∂P) = 0 := by simpa [V] using (h.shift 0).integral_eval r
  simpa only [hm, smul_eq_mul] using ha
lemma average_signal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal W P) (X : Ω → ℝ) (δ A σ : ℝ) (r : ℝ≥0) (hr : r ≤ 1) :
    let Y := S_mo_477241.observation X W δ A σ
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Y (k+r) ω - Y k ω)) atTop (𝓝 (A * ∫ s in (0:ℝ)..r, shape δ (X ω) s)) := by
  dsimp only
  filter_upwards [average_noise h r hr] with ω hw
  let c := A * ∫ s in (0:ℝ)..r, shape δ (X ω) s
  have heq (k:ℕ) : S_mo_477241.observation X W δ A σ (k+r) ω - S_mo_477241.observation X W δ A σ k ω = c + σ * (W (k+r) ω - W k ω) := by
    unfold S_mo_477241.observation
    simp only [NNReal.coe_add, NNReal.coe_natCast]
    dsimp only [c, shape]
    linear_combination A * drift_shift δ (X ω) k r
  have ht := (hw.const_mul σ).const_add c
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

noncomputable def law : ProbabilityMeasure Raw := Classical.epsilon fun Q => ∃ ν : Measure (ℝ≥0 → ℝ), IsProjectiveLimit ν BrownianReal.projectiveFamily ∧ (Q : Measure Raw) = (volume.restrict (Icc (0:ℝ) 1)).prod ν
lemma raw_mp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hu : pdf.IsUniform X (Icc 0 1) P volume) {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable (W t)) (hB : IsPreBrownianReal W P) (hi : IndepFun X (fun ω t => W t ω) P) : MeasurePreserving (fun ω => (X ω, fun t => W t ω)) P (law : Measure Raw) := by
  let φ := fun ω => (X ω, fun t => W t ω)
  have hw : Measurable (fun ω t => W t ω) := measurable_pi_lambda _ hW
  have hφ : Measurable φ := hX.prodMk hw
  let ν := P.map (fun ω t => W t ω)
  have hν : IsProjectiveLimit ν BrownianReal.projectiveFamily := by
    intro S
    rw [show ν = _ from rfl,Measure.map_map (Finset.measurable_restrict _) hw]
    exact (hB.hasLaw S).map_eq
  have heq : P.map φ = (volume.restrict (Icc (0:ℝ) 1)).prod ν := by
    dsimp only [φ,ν]
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hw.aemeasurable).mp hi]
    congr 1
    ext s hs
    rw [Measure.map_apply hX hs, hu.measure_preimage (by simp) (by simp) hs, Measure.restrict_apply hs]
    simp [inter_comm]
  have ht : ∃ Q : ProbabilityMeasure Raw, ∃ μ : Measure (ℝ≥0 → ℝ), IsProjectiveLimit μ BrownianReal.projectiveFamily ∧ (Q : Measure Raw) = (volume.restrict (Icc (0:ℝ) 1)).prod μ := ⟨⟨P.map φ,Measure.isProbabilityMeasure_map hφ.aemeasurable⟩,ν,hν,heq⟩
  obtain ⟨μ,hμ,he⟩ := Classical.epsilon_spec ht
  change (law : Measure Raw) = _ at he
  exact ⟨hφ,heq.trans (by rw [he,hν.unique hμ])⟩
noncomputable abbrev rawY (δ A σ : ℝ) := S_mo_477241.observation (Prod.fst : Raw → ℝ) (fun t (z:Raw) => z.2 t) δ A σ
noncomputable def target (δ A σ : ℝ) (v : Raw) : ℝ := (decoder δ (vector (rawY δ A σ) A v)).val
lemma rawYm (δ A σ : ℝ) (t : ℝ≥0) : Measurable (rawY δ A σ t) := by
  unfold rawY S_mo_477241.observation
  apply Measurable.add _ ((measurable_const).mul (((measurable_pi_apply t).comp measurable_snd).sub ((measurable_pi_apply (0:ℝ≥0)).comp measurable_snd)))
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_const.indicator measurableSet_Icc).comp (measurable_snd.sub (measurable_fst.comp measurable_fst)).fract).stronglyMeasurable
lemma interior_X {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → ℝ} (hu : pdf.IsUniform X (Icc 0 1) P volume) : ∀ᵐ ω ∂P, X ω ∈ Ioo 0 1 := by
  rw [ae_iff]
  change P (X ⁻¹' (Ioo 0 1)ᶜ) = 0
  rw [hu.measure_preimage (by simp) (by simp) measurableSet_Ioo.compl]
  have hs : Icc (0:ℝ) 1 ∩ (Ioo 0 1)ᶜ ⊆ {0,1} := by intro x hx; simp_all [Set.mem_Icc,Set.mem_Ioo]; grind
  rw [measure_mono_null hs (((finite_singleton (1:ℝ)).insert 0).measure_zero _), ENNReal.zero_div]
lemma actual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {δ A σ : ℝ}
    (hA : 0 < A) (hu : pdf.IsUniform X (Icc 0 1) P volume) (hg : ∀ x : Ph, decoder δ (code δ x) = x) (hB : IsPreBrownianReal W P) :
    target δ A σ ∘ (fun ω => (X ω,fun t => W t ω)) =ᵐ[P] X := by
  let φ := fun ω => (X ω,fun t => W t ω)
  have ha (q : QR) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, (rawY δ A σ (k+time q) (φ ω) - rawY δ A σ k (φ ω))) atTop (𝓝 (A * code δ (X ω) q)) := average_signal hB X δ A σ (time q) (by change (q.1:ℝ) ≤ 1; exact_mod_cast q.2.2.le)
  filter_upwards [ae_all_iff.mpr ha,interior_X P hu] with ω hw hx
  have he : vector (rawY δ A σ) A (φ ω) = code δ (X ω) := by
    funext q
    dsimp only [vector]
    rw [(hw q).limsup_eq]
    field_simp
  change (decoder δ (vector _ _ (φ ω))).val = _
  rw [he]
  exact congrArg Subtype.val (hg ⟨X ω,hx⟩)

noncomputable abbrev obsF {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) : Filtration ℝ≥0 mΩ where
  seq t := ⨆ s : Iic t, MeasurableSpace.comap (Y s.val) inferInstance
  mono' s t h := iSup_le fun u => le_iSup_of_le (⟨u.val,u.property.trans h⟩ : Iic t) le_rfl
  le' t := iSup_le fun s => (hY s.val).comap_le
lemma vec_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (A : ℝ) : Measurable[⨆ n : ℕ, obsF hY n] (vector Y A) := by
  let F := obsF hY
  let m := ⨆ n : ℕ, F n
  have hm (t : ℝ≥0) : Measurable[m] (Y t) := by
    have hs : MeasurableSpace.comap (Y t) inferInstance ≤ F ⌈t⌉₊ := le_iSup_of_le (⟨t, mem_Iic.mpr (Nat.le_ceil t)⟩ : Iic ((⌈t⌉₊ : ℕ) : ℝ≥0)) le_rfl
    exact measurable_iff_comap_le.mpr (hs.trans (le_iSup (fun n : ℕ => F n) _))
  letI := m
  apply measurable_pi_lambda
  intro q
  apply Measurable.div_const
  apply Measurable.limsup
  intro n
  apply measurable_const.mul
  exact Finset.measurable_fun_sum _ fun k _ => (hm _).sub (hm _)

lemma countable_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ι → Set Ω} {z : ℝ≥0∞}
    (h : ∀ S : Finset ι, P (⋃ i ∈ S, B i) ≤ z) {D : Set ι} (hD : D.Countable) : P (⋃ i ∈ D, B i) ≤ z := by
  classical
  have := hD.to_subtype
  rw [biUnion_eq_iUnion, iUnion_eq_iUnion_finset (fun i : D => B i), Directed.measure_iUnion]
  · apply iSup_le
    intro S
    simpa using h (S.image Subtype.val)
  · apply directed_of_isDirected_le
    intro s t hst
    exact biUnion_mono (show (s : Set D) ⊆ t from hst) fun _ _ => Subset.rfl
lemma coinit (D : Set ℝ≥0) : ∃ E ⊆ D, E.Countable ∧ ∀ t ∈ D, ∃ s ∈ E, s ≤ t := by
  classical
  by_cases h : ∃ a ∈ D, ∀ b ∈ D, a ≤ b
  · obtain ⟨a,ha,h⟩ := h
    exact ⟨{a},singleton_subset_iff.mpr ha,countable_singleton _,fun b hb => ⟨a,by simp,h b hb⟩⟩
  obtain ⟨E,hE,hEd⟩ := TopologicalSpace.exists_countable_dense D
  refine ⟨Subtype.val '' E, image_subset_iff.mpr (fun t _ => t.property), hE.image _, ?_⟩
  intro t ht
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ D, u < t := by by_contra! hn; exact h ⟨t,ht,hn⟩
  obtain ⟨v,hv,hev⟩ := hEd.inter_open_nonempty {v : D | v.val < t} (isOpen_lt continuous_subtype_val continuous_const) ⟨⟨u,hu⟩,hu'⟩
  exact ⟨v,⟨v,hev,rfl⟩,hv.le⟩
set_option maxHeartbeats 800000 in
lemma envelope {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P] (B : ℝ≥0 → Set Ω) (hm : ∀ t, MeasurableSet (B t)) :
    ∃ D : Set ℝ≥0, D.Countable ∧ ∀ t, ∀ᵐ ω ∂P, ω ∈ B t → ω ∈ ⋃ s ∈ D ∩ Iic t, B s := by
  classical
  let U (S : Finset ℝ≥0) := ⋃ s ∈ S, B s
  let K (q : ℚ) := {t : ℝ≥0 | ∃ S : Finset ℝ≥0, (S : Set ℝ≥0) ⊆ Iic t ∧ (q:ℝ) < P.real (U S)}
  choose E hE hc hcoin using fun q => coinit (K q)
  have H : ∀ q (e : E q), ∃ S : Finset ℝ≥0, (S : Set ℝ≥0) ⊆ Iic e.val ∧ (q:ℝ) < P.real (U S) := fun q e => hE q e.2
  choose S hS hlt using H
  let D := ⋃ (q : ℚ) (e : E q), (S q e : Set ℝ≥0)
  have hD : D.Countable := countable_iUnion (fun q => by have := (hc q).to_subtype; exact countable_iUnion fun e => (S q e).countable_toSet)
  refine ⟨D,hD,?_⟩
  intro t
  let T := ⋃ s ∈ D ∩ Iic t, B s
  have hmT : MeasurableSet T := MeasurableSet.biUnion (hD.mono inter_subset_left) (fun s _ => hm s)
  have hfin (J : Finset ℝ≥0) (hJ : (J : Set ℝ≥0) ⊆ Iic t) : P (U J) ≤ P T := by
    by_contra! hn
    have hnr : P.real T < P.real (U J) := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hn
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hnr
    obtain ⟨e,he,het⟩ := hcoin q t ⟨J,hJ,hq'⟩
    let j : E q := ⟨e,he⟩
    have hsub : U (S q j) ⊆ T := biUnion_mono (fun s hs => ⟨mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨j,hs⟩⟩,(hS q j hs).trans het⟩) fun _ _ => Subset.rfl
    exact (not_lt_of_ge (measureReal_mono hsub (measure_ne_top _ _))) (hq.trans (hlt q j))
  let V : Set (Iic t) := Subtype.val ⁻¹' (insert t D)
  have hV : V.Countable := (hD.insert t).preimage Subtype.val_injective
  have hle : P (⋃ s ∈ V, B s.val) ≤ P T := by
    apply countable_bound _ hV
    intro J
    simpa [U] using hfin (J.image Subtype.val) (by simpa using fun j (_ : j ∈ J) => j.property)
  have hsub : (B t \ T) ∪ T ⊆ ⋃ s ∈ V, B s.val := by
    rintro ω (hw|hw)
    · exact mem_iUnion₂.mpr ⟨⟨t,mem_Iic.mpr le_rfl⟩, Or.inl rfl, hw.1⟩
    · obtain ⟨s,hs,hw⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion₂.mpr ⟨⟨s,hs.2⟩,Or.inr hs.1,hw⟩
  have hle' := (measure_mono hsub).trans hle
  rw [measure_union disjoint_sdiff_left hmT] at hle'
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hle'
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  have hnull : P (B t \ T) = 0 := (ENNReal.toReal_eq_zero_iff _).mp (by linarith [ENNReal.toReal_nonneg (a := P (B t \ T))]) |>.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  apply measure_mono_null _ hnull
  intro ω hw
  exact Classical.not_imp.mp hw
lemma maximal_fin {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] {P : Measure Ω} [IsFiniteMeasure P]
    (F : Filtration ι mΩ) (Z : Ω → ℝ) (hZ : Integrable Z P) (a : ℝ) (B : ι → Set Ω) (hm : ∀ i, MeasurableSet[F i] (B i))
    (hB : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → a ≤ P[Z | F i] ω) (S : Finset ι) :
    a * P.real (⋃ i ∈ S, B i) ≤ ∫ ω in ⋃ i ∈ S, B i, Z ω ∂P := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hmax ih =>
    let T := ⋃ j ∈ S, B j
    have hTm : MeasurableSet[F i] T := MeasurableSet.biUnion (Finset.countable_toSet S) (fun j hj => F.mono (hmax j hj).le _ (hm j))
    have hmD : MeasurableSet[F i] (B i \ T) := (hm i).diff hTm
    have hd : a * P.real (B i \ T) ≤ ∫ ω in B i \ T, Z ω ∂P := by
      rw [← setIntegral_condExp (F.le i) hZ hmD, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      apply integral_mono_ae (integrable_const a) integrable_condExp.integrableOn
      filter_upwards [ae_restrict_mem (F.le i _ hmD), ae_restrict_of_ae (hB i)] with ω hw h using h hw.1
    change a * P.real T ≤ ∫ ω in T, Z ω ∂P at ih
    have hu : (⋃ j ∈ insert i S, B j) = (B i \ T) ∪ T := by simp [T]
    rw [hu,measureReal_union Set.disjoint_sdiff_left (F.le i _ hTm) (measure_ne_top _ _) (measure_ne_top _ _),setIntegral_union Set.disjoint_sdiff_left (F.le i _ hTm) hZ.integrableOn hZ.integrableOn, mul_add]
    linarith
noncomputable def bad {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (k n : ℕ) (t : ℝ≥0) : Set Ω :=
  if (n:ℝ≥0) ≤ t then {ω | 1 / ((k:ℝ)+1) < |C t ω - C n ω|} else ∅
lemma risk_envelope {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    {X : Ω → ℝ} (hX : Integrable X P) (N k : ℕ) :
    let Z := P[X | F N]
    let B := bad (fun t => P[X | F t]) k N
    (∀ t, MeasurableSet[F t] (B t)) ∧ (∀ t, ∀ᵐ ω ∂P, ω ∈ B t → 1 / ((k:ℝ)+1) ≤ P[fun ω => |X ω - Z ω| | F t] ω) := by
  classical
  intro Z B
  constructor
  · intro t
    by_cases h : (N:ℝ≥0) ≤ t
    · simp only [B,bad,if_pos h]
      letI := F t
      exact measurableSet_lt measurable_const (stronglyMeasurable_condExp.measurable.sub ((stronglyMeasurable_condExp (m := F N) (μ := P) (f := X)).measurable.mono (F.mono h) le_rfl)).abs
    · simp [B,bad,h]
  · intro t
    by_cases h : (N:ℝ≥0) ≤ t
    · have hZ : Integrable Z P := integrable_condExp
      have hsub := condExp_sub hX hZ (F t)
      have hsm : StronglyMeasurable[F t] Z := stronglyMeasurable_condExp.mono (F.mono h)
      rw [condExp_of_stronglyMeasurable (F.le t) hsm hZ] at hsub
      filter_upwards [norm_condExp_le (m := F t) (μ := P) (X-Z),hsub] with ω hw he hB
      simp only [B,bad,if_pos h,mem_setOf_eq] at hB
      change ‖P[X-Z | F t] ω‖ ≤ _ at hw
      rw [he,Real.norm_eq_abs] at hw
      exact le_trans (le_of_lt hB) hw
    · simp [B,bad,h]
lemma frequent_not_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P] (G : ℕ → Set Ω) (h : Tendsto (fun n => P (G n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ω ∉ G n := by
  simp only [frequently_atTop, ae_all_iff]
  intro n
  rw [ae_iff]
  have hle (k : ℕ) (hk : n ≤ k) : {ω | ¬ ∃ k ≥ n, ω ∉ G k} ⊆ G k := fun ω hω => by by_contra hg; exact hω ⟨k,hk,hg⟩
  have hzero : P {ω | ¬ ∃ k ≥ n, ω ∉ G k} ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h ((eventually_ge_atTop n).mono fun k hk => measure_mono (hle k hk))
  exact bot_unique hzero
lemma alltime {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    {X : Ω → ℝ} (hX : Integrable X P)
    (hCX : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => P[X | F n] ω) atTop (𝓝 (X ω)))
    (hL : Tendsto (fun n : ℕ => ∫ ω, |X ω - P[X | F n] ω| ∂P) atTop (𝓝 0)) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[F t] (M t)) ∧ (∀ t, M t =ᵐ[P] P[X | F t]) ∧ ∀ᵐ ω ∂P, Tendsto (fun t => M t ω) atTop (𝓝 (X ω)) := by
  classical
  let C := fun t => P[X | F t]
  have hC (t) : Measurable[F t] (C t) := stronglyMeasurable_condExp.measurable
  have hB (k n : ℕ) := risk_envelope F hX n k
  choose D hD hn using fun k n => envelope P (bad C k n) fun t => F.le t _ ((hB k n).1 t)
  let R k n t := ⋃ s ∈ D k n ∩ Iic t, bad C k n s
  let G k n := ⋃ s ∈ D k n, bad C k n s
  have hm k n t : MeasurableSet[F t] (bad C k n t \ R k n t) := ((hB k n).1 t).diff (MeasurableSet.biUnion ((hD k n).mono inter_subset_left) fun s hs => F.mono hs.2 _ ((hB k n).1 s))
  have hs k n t : R k n t ⊆ G k n := biUnion_mono inter_subset_left fun _ _ => Subset.rfl
  have hG (k : ℕ) : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ω ∉ G k n := by
    apply frequent_not_mem
    let a := 1 / ((k:ℝ)+1)
    have hap : 0 < a := by dsimp [a]; positivity
    let e (n:ℕ) := ∫ ω, |X ω - C n ω| ∂P
    have hub n : P (G k n) ≤ ENNReal.ofReal (e n / a) := by
      apply countable_bound _ (hD k n)
      intro S
      have hz : Integrable (fun ω => |X ω - C n ω|) P := (hX.sub integrable_condExp).abs
      have hh := maximal_fin F _ hz a (bad C k n) (hB k n).1 (hB k n).2 S
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ hap).mpr
      rw [mul_comm]
      exact hh.trans (setIntegral_le_integral hz (ae_of_all _ fun ω => abs_nonneg _))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => zero_le) hub
    have hel : Tendsto e atTop (𝓝 0) := hL
    have HH := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hel.div_const a)
    rw [zero_div, ENNReal.ofReal_zero] at HH
    exact HH
  let S (t : ℝ≥0) := ⋃ k, ⋃ n, bad C k n t \ R k n t
  let M (t : ℝ≥0) := (S t).piecewise (C ⌊t⌋₊) (C t)
  have hme t : MeasurableSet[F t] (S t) := MeasurableSet.iUnion fun k => MeasurableSet.iUnion (hm k · t)
  refine ⟨M,fun t => ((hC _).mono (F.mono (Nat.floor_le (show 0 ≤ t from zero_le))) le_rfl).piecewise (hme t) (hC t),?_,?_⟩
  · intro t
    have h := ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun n => hn k n t))
    filter_upwards [h] with ω hw
    apply Set.piecewise_eq_of_notMem
    intro hh
    obtain ⟨k,n,hh⟩ := mem_iUnion₂.mp hh
    exact hh.2 (hw k n hh.1)
  · filter_upwards [ae_all_iff.mpr hG,hCX] with ω hw ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have ht' := (Metric.tendsto_nhds.mp ht) (ε/2) (half_pos hε)
    obtain ⟨n,hg,hxn⟩ := ((hw k).and_eventually ht').exists
    have hfl : Tendsto (fun t : ℝ≥0 => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
    filter_upwards [eventually_ge_atTop (n:ℝ≥0), hfl.eventually ht'] with t hnt hxf
    by_cases h : ω ∈ S t
    · simpa [M,piecewise,h,C] using (lt_trans hxf (half_lt_self hε))
    · have hgood : ω ∉ bad C k n t := fun hbad => h (mem_iUnion₂.mpr ⟨k,n,hbad, fun hr => hg (hs k n t hr)⟩)
      simp only [bad,if_pos hnt,mem_setOf_eq,not_lt] at hgood
      change dist (C _ ω) (X ω) < _ at hxn
      simp only [M,piecewise,h,if_false,Real.dist_eq] at *
      linarith [abs_sub_le (C t ω) (C n ω) (X ω)]

lemma compare_estimator {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX : Integrable X P) (hZ : Integrable Z P) (hmZ : Measurable[m] Z) :
    (∫ ω, |P[X | m] ω - X ω| ∂P) ≤ 2 * ∫ ω, |X ω - Z ω| ∂P := by
  have hsub := condExp_sub hX hZ m
  rw [condExp_of_stronglyMeasurable hm hmZ.stronglyMeasurable hZ] at hsub
  let D := fun ω => |X ω - Z ω|
  have hD : Integrable D P := (hX.sub hZ).abs
  have h : (fun ω => |P[X | m] ω - X ω|) ≤ᵐ[P] fun ω => P[D | m] ω + D ω := by
    filter_upwards [hsub, norm_condExp_le (m := m) (μ := P) (X-Z)] with ω hw hh
    change ‖P[X-Z | m] ω‖ ≤ P[D | m] ω at hh
    rw [hw, Real.norm_eq_abs, Pi.sub_apply] at hh
    change |P[X | m] ω - X ω| ≤ P[D | m] ω + |X ω - Z ω|
    have := abs_sub_le (P[X | m] ω) (Z ω) (X ω)
    linarith [abs_sub_comm (Z ω) (X ω)]
  calc
    _ ≤ ∫ ω, P[D | m] ω + D ω ∂P := integral_mono_ae (integrable_condExp.sub hX).abs (integrable_condExp.add hD) h
    _ = _ := by rw [integral_add integrable_condExp hD, integral_condExp hm, two_mul]
noncomputable def estBound {Ω : Type*} {mΩ : MeasurableSpace Ω} (Q : Measure Ω) (F : Filtration ℝ≥0 mΩ) (Z : Ω → ℝ) (t : ℝ≥0) := 2 * ∫ v, |Z v - Q[Z | F ⌊t⌋₊] v| ∂Q
lemma getLimits {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] (F : Filtration ℝ≥0 mΩ) {Z : Ω → ℝ} (hz : Integrable Z Q) (hmz : Measurable[⨆ n : ℕ, F n] Z) : (∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => Q[Z | F n] ω) atTop (𝓝 (Z ω))) ∧ Tendsto (fun n : ℕ => ∫ ω, |Z ω - Q[Z | F n] ω| ∂Q) atTop (𝓝 0) := by
  let f : Filtration ℕ mΩ := ⟨fun n => F n,fun _ _ h => F.mono (Nat.cast_le.mpr h),fun n => F.le n⟩
  have hme : StronglyMeasurable[⨆ n, f n] Z := hmz.stronglyMeasurable
  refine ⟨hz.tendsto_ae_condExp (ℱ := f) hme,?_⟩
  have hl := hz.tendsto_eLpNorm_condExp (ℱ := f) hme
  have he (n : ℕ) : (∫ ω, |Z ω - Q[Z | F n] ω| ∂Q) = (eLpNorm (Q[Z | f n] - Z) 1 Q).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (integrable_condExp.sub hz).aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall (fun ω => abs_sub_comm _ _)
  simp_rw [he]
  simpa [Function.comp_def] using (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hl
lemma bound_info {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] (F : Filtration ℝ≥0 mΩ) {Z : Ω → ℝ} (hz : Integrable Z Q) (hl : Tendsto (fun n : ℕ => ∫ ω, |Z ω - Q[Z | F n] ω| ∂Q) atTop (𝓝 0)) {M : ℝ≥0 → Ω → ℝ} (he : ∀ t, M t =ᵐ[Q] Q[Z | F t]) : Tendsto (estBound Q F Z) atTop (𝓝 0) ∧ ∀ t, (∫ ω, |M t ω-Z ω| ∂Q) ≤ estBound Q F Z t := by
  have hfl : Tendsto (fun t : ℝ≥0 => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  constructor
  · have HH := (hl.comp hfl).const_mul 2
    rw [mul_zero] at HH
    exact HH
  intro t
  calc
    _ = ∫ ω, |Q[Z | F t] ω - Z ω| ∂Q := integral_congr_ae ((he t).mono fun ω hw => by simp [hw])
    _ ≤ _ := compare_estimator (F.le t) hz integrable_condExp (stronglyMeasurable_condExp.measurable.mono (F.mono (Nat.floor_le (show 0 ≤ t from zero_le))) le_rfl)

lemma mp_int {Ω V : Type*} {mΩ : MeasurableSpace Ω} {mV : MeasurableSpace V} {P : Measure Ω} {Q : Measure V}
    {φ : Ω → V} (hp : MeasurePreserving φ P Q) {Z : V → ℝ} (hz : AEStronglyMeasurable Z Q) : (∫ ω, Z (φ ω) ∂P) = ∫ v, Z v ∂Q := by
  rw [← hp.map_eq] at hz ⊢
  exact (integral_map hp.measurable.aemeasurable hz).symm
lemma pull_ce {Ω V : Type*} {mΩ : MeasurableSpace Ω} {mV : MeasurableSpace V} {P : Measure Ω} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {φ : Ω → V} (hp : MeasurePreserving φ P Q) {m : MeasurableSpace V} (hm : m ≤ mV) {Z : V → ℝ} (hz : Integrable Z Q) : Q[Z | m] ∘ φ =ᵐ[P] P[Z ∘ φ | m.comap φ] := by
  letI := mV
  have hle : m.comap φ ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hp.measurable.comap_le
  have hmz : StronglyMeasurable[m.comap φ] (Q[Z | m] ∘ φ) := stronglyMeasurable_condExp.comp_measurable (comap_measurable _)
  apply ae_eq_condExp_of_forall_setIntegral_eq hle (hp.integrable_comp_of_integrable hz) (fun _ _ _ => (hp.integrable_comp_of_integrable integrable_condExp).integrableOn) _ hmz.aestronglyMeasurable
  rintro _ ⟨s,hs,rfl⟩ _
  have hp' : MeasurePreserving φ (P.restrict (φ ⁻¹' s)) (Q.restrict s) := hp.restrict_preimage (hm _ hs)
  exact (mp_int hp' integrable_condExp.integrableOn.aestronglyMeasurable).trans ((setIntegral_condExp hm hz hs).trans (mp_int hp' hz.integrableOn.aestronglyMeasurable).symm)
lemma pull_model {Ω V : Type*} {mΩ : MeasurableSpace Ω} {mV : MeasurableSpace V} {P : Measure Ω} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {φ : Ω → V} (hp : MeasurePreserving φ P Q) {Y : ℝ≥0 → V → ℝ} (hY : ∀ t, Measurable (Y t)) {Z : V → ℝ} (hz : Integrable Z Q) {X : Ω → ℝ} (hx : Z ∘ φ =ᵐ[P] X)
    (M : ℝ≥0 → V → ℝ) (hm : ∀ t, Measurable[obsF hY t] (M t)) (he : ∀ t, M t =ᵐ[Q] Q[Z | obsF hY t]) (ha : ∀ᵐ v ∂Q, Tendsto (fun t => M t v) atTop (𝓝 (Z v))) :
    let Y' := fun t => Y t ∘ φ
    let F := fun t => ⨆ s : Iic t, MeasurableSpace.comap (Y' s.val) inferInstance
    (∀ t, Measurable[F t] (M t ∘ φ)) ∧ (∀ t, M t ∘ φ =ᵐ[P] P[X | F t]) ∧ (∀ᵐ ω ∂P, Tendsto (fun t => M t (φ ω)) atTop (𝓝 (X ω))) ∧ ∀ t, (∫ ω, |M t (φ ω) - X ω| ∂P) = ∫ v, |M t v - Z v| ∂Q := by
  intro Y' F
  have hF t : F t = (obsF hY t).comap φ := by simp only [obsF, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Y',F]
  refine ⟨fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩
  · rw [hF]
    exact (hm t).comp (comap_measurable _)
  · rw [hF]
    exact (hp.quasiMeasurePreserving.ae_eq_comp (he t)).trans ((pull_ce hp ((obsF hY).le t) hz).trans (condExp_congr_ae hx))
  · filter_upwards [hp.quasiMeasurePreserving.tendsto_ae ha,hx] with ω hw hx
    exact hx ▸ hw
  · calc
      _ = ∫ ω, |M t (φ ω) - Z (φ ω)| ∂P := integral_congr_ae (hx.mono fun ω hw => by rw [← hw]; rfl)
      _ = _ := mp_int hp ((((hm t).mono ((obsF hY).le t) le_rfl).aestronglyMeasurable.sub hz.aestronglyMeasurable).norm)
end OMA.Pulse
open OMA.Pulse

theorem OMA.solution : type_of% @OMA.S_mo_477241.main := by
  classical
  let Q := (law : Measure Raw)
  refine ⟨fun δ A σ => estBound Q (obsF (rawYm δ A σ)) (target δ A σ),?_⟩
  intro δ A σ hd hd' hA hσ
  let F := obsF (rawYm δ A σ)
  let Z := target δ A σ
  obtain ⟨hg,hgi⟩ := decoder_ok hd hd'
  have hzm : Measurable[⨆ n : ℕ, F n] Z := measurable_subtype_coe.comp (hg.comp (vec_meas (rawYm δ A σ) A))
  have hZ : Integrable Z Q := (integrable_const (1:ℝ)).mono' ((hzm.mono (iSup_le fun n => F.le _) le_rfl).aestronglyMeasurable) (ae_of_all _ fun v => by
    have h := (decoder δ (vector (rawY δ A σ) A v)).property
    change ‖(decoder δ (vector (rawY δ A σ) A v)).val‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos h.1]; exact h.2.le)
  obtain ⟨ha,hl⟩ := getLimits F hZ hzm
  obtain ⟨M,hm,he,hlim⟩ := alltime F hZ ha hl
  obtain ⟨hb,hb'⟩ := bound_info F hZ hl he
  refine ⟨hb,?_⟩
  intro Ω mΩ P hP X W hX hW hu hB hi
  let φ := fun ω => (X ω,fun t => W t ω)
  have hp := raw_mp hX hu hW hB.toIsPreBrownianReal hi
  have hx := actual (σ := σ) hA hu hgi hB.toIsPreBrownianReal
  obtain ⟨hm',he',ha',herr⟩ := pull_model hp (rawYm δ A σ) hZ hx M hm he hlim
  have hbd (t) := (herr t).le.trans (hb' t)
  refine ⟨fun t => M t ∘ φ,hm',he',ha',?_,hbd⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun t => integral_nonneg fun ω => abs_nonneg _) hbd