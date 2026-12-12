import OMAStatements.S_mo_112758
import Mathlib

-- Problem: mo-112758
-- Upstream: https://mathoverflow.net/questions/112758
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal


namespace OMA.Aux_mo_112758
open OMA.S_mo_112758

lemma finiteN {X : Type*} [MetricSpace X] {F : Set X} (hF : IsCompact F)
    {r : ℝ≥0} (hr : 0 < r) : N r F ≠ ⊤ := by
  obtain ⟨C, hCF, hC, hc⟩ := Metric.exists_finite_isCover_of_isCompact hr.ne' hF
  exact ((hc.coveringNumber_le_encard hCF).trans_lt hC.encard_lt_top).ne

lemma bigN {X A : Type*} [MetricSpace X] {F : Set X} (hF : F.Infinite)
    {l : Filter A} {d : A → ℝ≥0} (hd : Tendsto d l (𝓝 0)) (k : ℕ) :
    ∀ᶠ r in l, (k : ℕ∞) ≤ N (d r) F := by
  obtain ⟨C, hCF, hC, hc⟩ := hF.exists_subset_ncard_eq k
  have ht : Tendsto (fun r => 2 * d r) l (𝓝 (0 : ℝ≥0)) := by
    simpa using tendsto_const_nhds.mul hd (a := (2 : ℝ≥0))
  have hpairs : ∀ᶠ r in l, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (↑(2 * d r) : ℝ≥0∞) < edist x y := by
    refine hC.eventually_all.mpr fun x _ => hC.eventually_all.mpr fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · have hp : (0 : ℝ≥0) < nndist x y := pos_iff_ne_zero.mpr (fun h => hxy (nndist_eq_zero.mp h))
      filter_upwards [(tendsto_order.mp ht).2 _ hp] with r hr
      rw [edist_nndist, ENNReal.coe_lt_coe]
      exact fun _ => hr
  have hs : ∀ᶠ r in l, Metric.IsSeparated (↑(2 * d r)) C :=
    hpairs.mono fun _ hr _ hx _ hy hxy => hr _ hx _ hy hxy
  filter_upwards [hs] with r hr
  calc (k : ℕ∞) = C.encard := by rw [← hC.cast_ncard_eq, hc]
    _ ≤ Metric.packingNumber (2 * d r) F := hr.encard_le_packingNumber hCF
    _ ≤ Metric.externalCoveringNumber (d r) F :=
      Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ N (d r) F := Metric.externalCoveringNumber_le_coveringNumber _ _

lemma entropy_big {X A : Type*} [MetricSpace X] {F : Set X} (hF : F.Infinite)
    (hK : IsCompact F) {l : Filter A} {d : A → ℝ≥0} (hd : Tendsto d l (𝓝 0))
    (hp : ∀ᶠ r in l, 0 < d r) :
    Tendsto (fun r => entropy (d r) F) l atTop := by
  have ht : Tendsto (fun r => ((N (d r) F).toNat : ℝ)) l atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge b
    filter_upwards [bigN hF hd k, hp] with r hr hpos
    have h := ENat.toNat_le_toNat hr (finiteN hK hpos)
    exact hk.trans (by exact_mod_cast h)
  exact (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp ht

lemma entropy_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : Set X} {G : Set Y} {a b : ℝ≥0}
    (hF : F.Nonempty) (hf : N a F ≠ ⊤) (hg : N b G ≠ ⊤)
    (h : N a F ≤ N b G) : entropy a F ≤ entropy b G := by
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr hF).ne' hf
  · exact_mod_cast ENat.toNat_le_toNat h hg

lemma eventually_sqrt_bound (B : ℝ≥0) :
    ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, B * r ≤ NNReal.sqrt r := by
  have ht : Tendsto (fun r : ℝ≥0 => B * NNReal.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun r : ℝ≥0 => NNReal.sqrt r) (𝓝[>] 0) (𝓝 0) := by
      simpa using NNReal.continuous_sqrt.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0)
    simpa using tendsto_const_nhds.mul hs (a := B)
  filter_upwards [(tendsto_order.mp ht).2 1 (by norm_num)] with r hr
  have hh := mul_le_mul_of_nonneg_right hr.le (zero_le : 0 ≤ NNReal.sqrt r)
  rwa [one_mul, mul_assoc, ← pow_two, NNReal.sq_sqrt] at hh

lemma easy_prefix {X Y : Type*} [MetricSpace X] [MetricSpace Y] (L : ℕ → X → Y)
    (F : Set X) (hK : IsCompact F) (hF : F.Infinite)
    (n : ℕ) (hGk : IsCompact (sample L n F)) (hG : (sample L n F).Infinite) :
    Easy L F := by
  let G := sample L n F
  let S : ℝ≥0 → Set ℝ≥0 := fun r => {δ | 1 ≤ δ ∨ N δ F ≤ N (NNReal.sqrt r) G}
  let e : ℝ≥0 → ℝ≥0 := fun r => sInf (S r)
  let d : ℝ≥0 → ℝ≥0 := fun r => max (2 * r) (NNReal.sqrt r + e r)
  have hS (r : ℝ≥0) : (S r).Nonempty := ⟨1, Or.inl le_rfl⟩
  have hSbdd (r : ℝ≥0) : BddBelow (S r) := ⟨0, fun _ _ => zero_le⟩
  have he : Monotone e := by
    intro a b hab
    apply le_csInf (hS b)
    intro x hx
    apply csInf_le (hSbdd a)
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (Metric.coveringNumber_anti (NNReal.sqrt.monotone hab)))
  have hs : Tendsto (fun r : ℝ≥0 => NNReal.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    simpa using NNReal.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0)
  have he0 : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge (zero_le : 0 ≤ a) ha).elim, fun a ha => ?_⟩
    obtain ⟨b, hb, hba⟩ := exists_between ha
    have hN := finiteN hK hb
    filter_upwards [bigN hG hs (N b F).toNat] with r hr
    have hmem : b ∈ S r := Or.inr (by rwa [ENat.natCast_toNat hN] at hr)
    exact (csInf_le (hSbdd r) hmem).trans_lt hba
  have hd : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun r : ℝ≥0 => 2 * r) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun r : ℝ≥0 => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul hi (a := (2 : ℝ≥0))
    simpa [d] using hm.max (hs.add he0)
  have hp : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r :=
    eventually_mem_nhdsWithin
  have hdp : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), 0 < d r :=
    hp.mono fun r hr => (by positivity : (0 : ℝ≥0) < 2 * r).trans_le (le_max_left _ _)
  refine ⟨d, ?_, fun r => le_max_left _ _, hd, ?_⟩
  · intro a b hab
    exact max_le_max (mul_le_mul_of_nonneg_left hab (by positivity)) (add_le_add (NNReal.sqrt.monotone hab) (he hab))
  · intro B hB
    have hqual : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), qualifies L F (B * r) (d r) n := by
      filter_upwards [hp, eventually_sqrt_bound B, (tendsto_order.mp hd).2 1 (by norm_num), hdp] with r hr hbr hlt hdr
      have hdgt : e r < d r := by
        exact (lt_add_of_pos_left _ (NNReal.sqrt_pos.mpr hr)).trans_le (le_max_right _ _)
      obtain ⟨δ, hδ, hδd⟩ := exists_lt_of_csInf_lt (hS r) hdgt
      have hN : N δ F ≤ N (NNReal.sqrt r) G := by
        rcases hδ with h | h
        · exact (not_le_of_gt (hδd.trans hlt) h).elim
        · exact h
      have hNF := finiteN hK hdr
      have hNG := finiteN hGk (mul_pos hB hr)
      refine ⟨hbr.trans (le_self_add.trans (le_max_right _ _)), hNF, hNG, ?_⟩
      apply entropy_le hF.nonempty hNF hNG
      exact (Metric.coveringNumber_anti hδd.le).trans (hN.trans (Metric.coveringNumber_anti hbr))
    refine ⟨hqual.mono fun _ h => ⟨n, h⟩, ?_⟩
    have hE := entropy_big hF hK hd hdp
    have hupper : Tendsto (fun r => (n : ℝ) / entropy (d r) F) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hE
    apply squeeze_zero' _ _ hupper
    · filter_upwards [hE.eventually_ge_atTop 1] with r hr
      exact div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hr)
    · filter_upwards [hqual, hE.eventually_ge_atTop 1] with r hr hE'
      apply div_le_div_of_nonneg_right _ (zero_le_one.trans hE')
      exact_mod_cast (Nat.sInf_le hr : nu L F (B * r) (d r) ≤ n)

lemma easy_nonconstant {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {L : ℕ → X → Y} {F : Set X} (hK : IsCompact F) (hF : F.Infinite)
    (hE : Easy L F) :
    ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y := by
  classical
  by_contra hn
  obtain ⟨x, hx⟩ := hF.nonempty
  have hc (i : ℕ) {y : X} (hy : y ∈ F) : L i y = L i x := by
    by_contra hne
    exact hn ⟨i, y, x, hy, hx, hne⟩
  have hsingle (n : ℕ) : sample L n F = {fun i : Fin n => L i.val x} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_singleton_iff.mpr (funext fun i => hc i.val hy)
    · intro hz
      exact ⟨x, hx, (mem_singleton_iff.mp hz).symm⟩
  obtain ⟨d, _, h2, hd, hqual⟩ := hE
  have hp : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < d r :=
    (eventually_mem_nhdsWithin : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioi 0).mono
      fun r hr => (mul_pos (by norm_num : (0 : ℝ≥0) < 2) hr).trans_le (h2 r)
  have he := (entropy_big hF hK hd hp).eventually_gt_atTop 0
  obtain ⟨r, hr, n, h⟩ := (he.and (hqual 1 (by norm_num)).1).exists
  have hzero : entropy (1 * r) (sample L n F) = 0 := by
    rw [hsingle]
    simp [entropy]
  exact (not_le_of_gt hr) (h.2.2.2.trans_eq hzero)

lemma easy_of_coordinate {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {L : ℕ → X → Y} {F : Set X} (hK : IsCompact F) (hFc : IsPreconnected F)
    (hF : F.Infinite) (hcont : ∀ i, ContinuousOn (L i) F)
    {i : ℕ} {x y : X} (hx : x ∈ F) (hy : y ∈ F) (hne : L i x ≠ L i y) :
    Easy L F := by
  let n := i + 1
  let P : X → Fin n → Y := fun z j => L j.val z
  have hPc : ContinuousOn P F := continuousOn_pi.mpr fun j => hcont j.val
  have hnt : (P '' F).Nontrivial := by
    refine ⟨P x, mem_image_of_mem P hx, P y, mem_image_of_mem P hy, fun h => hne ?_⟩
    exact congrFun h (⟨i, Nat.lt_succ_self i⟩ : Fin n)
  exact easy_prefix L F hK hF n (hK.image_of_continuousOn hPc)
    ((hFc.image P hPc).infinite_of_nontrivial hnt)

lemma easy_of_injective {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {L : ℕ → X → Y} {F : Set X} (hK : IsCompact F) (hFc : IsPreconnected F)
    (hF : F.Infinite) (hcont : ∀ i, ContinuousOn (L i) F)
    (hinj : Function.Injective (fun x i => L i x)) :
    Easy L F := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hF.nontrivial
  have hn : ∃ i, L i x ≠ L i y := by
    by_contra! h
    exact hxy (hinj (funext h))
  obtain ⟨i, hi⟩ := hn
  exact easy_of_coordinate hK hFc hF hcont hx hy hi

lemma compact_segment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma easy_segment {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) (i : ℕ) (x : X)
    (hx : L i x ≠ 0) : ∃ F : Set X, IsCompact F ∧ Convex ℝ F ∧ F.Infinite ∧
        Easy (fun j y => L j y) F := by
  let F := segment ℝ (0 : X) x
  have hK : IsCompact F := compact_segment _ _
  have hcv : Convex ℝ F := convex_segment _ _
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have hInf : F.Infinite := hcv.isPreconnected.infinite_of_nontrivial
    ⟨x, right_mem_segment _ _ _, 0, left_mem_segment _ _ _, hx0⟩
  let n := i + 1
  let P : X →ₗ[ℝ] (Fin n → Y) := LinearMap.pi fun j => L j.val
  have hP : P x ≠ 0 := fun h => hx (congrFun h (⟨i, Nat.lt_succ_self i⟩ : Fin n))
  have hs : sample (fun j y => L j y) n F = segment ℝ 0 (P x) := by
    change P.toAffineMap '' segment ℝ 0 x = _
    rw [image_segment]
    simp
  refine ⟨F, hK, hcv, hInf, easy_prefix _ _ hK hInf n ?_ ?_⟩
  · rw [hs]
    exact compact_segment _ _
  · rw [hs]
    exact (convex_segment _ _).isPreconnected.infinite_of_nontrivial
      ⟨P x, right_mem_segment _ _ _, 0, left_mem_segment _ _ _, hP⟩

lemma cover_uniform (T : ℝ) [Fact (0 < T)] (r : ℝ≥0) (F : Set C(AddCircle T, ℂ)) :
    N r F = ⨅ (A : Set C(AddCircle T, ℂ)) (_ : A ⊆ F)
        (_ : ∀ f ∈ F, ∃ g ∈ A, ∀ x : AddCircle T, dist (f x) (g x) ≤ (r : ℝ)), A.encard := by
  have h (A : Set C(AddCircle T, ℂ)) : Metric.IsCover r F A ↔
      ∀ f ∈ F, ∃ g ∈ A, ∀ x : AddCircle T, dist (f x) (g x) ≤ (r : ℝ) := by
    simp only [Metric.isCover_iff_subset_iUnion_closedBall, subset_def, mem_iUnion,
      Metric.mem_closedBall, exists_prop, ContinuousMap.dist_le r.coe_nonneg]
  simp only [N, Metric.coveringNumber, h]

noncomputable def coeffCLM (T : ℝ) [Fact (0 < T)] (m : ℤ) : CircleL2 T →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 m).comp
    (fourierBasis (T := T)).repr.toContinuousLinearEquiv.toContinuousLinearMap

lemma coeffCLM_apply (T : ℝ) [Fact (0 < T)] (m : ℤ) (f : CircleL2 T) :
    coeffCLM T m f = fourierCoeff f m := fourierBasis_repr f m

lemma fourierL2_inj (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierL2 T order j f) := by
  intro f g h
  apply (fourierBasis (T := T)).repr.injective
  apply Subtype.ext
  funext m
  rw [fourierBasis_repr, fourierBasis_repr]
  exact (order.apply_symm_apply m) ▸ congrFun h (order.symm m)

lemma fourierUniform_inj (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierUniform T order j f) := by
  intro f g h
  apply ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle
  apply fourierL2_inj T order
  funext j
  change fourierCoeff _ (order j) = fourierCoeff _ (order j)
  rw [fourierCoeff_toLp, fourierCoeff_toLp]
  have hj := congrFun h j
  exact Complex.ext (congrArg Prod.fst hj) (congrArg Prod.snd hj)

lemma fourierUniform_cont (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) (j : ℕ) :
    Continuous (FourierUniform T order j) := by
  let c : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
    (coeffCLM T (order j)).comp (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ)
  have heq (f : C(AddCircle T, ℂ)) : c f = fourierCoeff (f : AddCircle T → ℂ) (order j) := by
    exact (coeffCLM_apply T _ _).trans (fourierCoeff_toLp f _)
  have h : FourierUniform T order j = fun f => ((c f).re, (c f).im) := by
    funext f
    simp only [FourierUniform, heq]
  rw [h]
  exact (Complex.continuous_re.comp c.continuous).prodMk (Complex.continuous_im.comp c.continuous)

end OMA.Aux_mo_112758

theorem OMA.solution : type_of% @OMA.S_mo_112758.main := by
  refine ⟨?_, ?_, ?_, OMA.Aux_mo_112758.cover_uniform, ?_, ?_⟩
  · intro X Y _ _ L F hK hF h
    obtain ⟨n, hGk, hG⟩ := h
    exact OMA.Aux_mo_112758.easy_prefix L F hK hF n hGk hG
  · intro X Y _ _ _ _ L
    constructor
    · rintro ⟨F, hK, _, hF, hE⟩
      obtain ⟨i, x, y, _, _, hxy⟩ := OMA.Aux_mo_112758.easy_nonconstant hK hF hE
      exact ⟨i, x - y, by simpa only [map_sub, sub_ne_zero] using hxy⟩
    · rintro ⟨i, x, hx⟩
      exact OMA.Aux_mo_112758.easy_segment L i x hx
  · intro X Y _ _ _ _ L F hK hcv hF hc
    exact ⟨OMA.Aux_mo_112758.easy_nonconstant hK hF, fun ⟨_, _, _, hx, hy, hn⟩ =>
      OMA.Aux_mo_112758.easy_of_coordinate hK hcv.isPreconnected hF hc hx hy hn⟩
  · intro T _ order
    refine ⟨OMA.Aux_mo_112758.fourierUniform_inj T order, ?_⟩
    intro F hK hcv hF
    exact OMA.Aux_mo_112758.easy_of_injective hK hcv.isPreconnected hF
      (fun j => (OMA.Aux_mo_112758.fourierUniform_cont T order j).continuousOn) (OMA.Aux_mo_112758.fourierUniform_inj T order)
  · intro T _ order F hK hcv hF
    apply OMA.Aux_mo_112758.easy_of_injective hK hcv.isPreconnected hF _ (OMA.Aux_mo_112758.fourierL2_inj T order)
    intro j
    have h : OMA.S_mo_112758.FourierL2 T order j = OMA.Aux_mo_112758.coeffCLM T (order j) := by
      funext f
      exact (OMA.Aux_mo_112758.coeffCLM_apply T _ f).symm
    rw [h]
    exact (OMA.Aux_mo_112758.coeffCLM T (order j)).continuous.continuousOn
