import OMAStatements.S_mo_503574

namespace OMA.S_mo_503574
open Geometry Classical
open scoped BigOperators NNReal ENNReal Topology
universe u v

abbrev full (V : Type*) : AbstractSimplicialComplex V := ⊤
noncomputable abbrev vert {V : Type*} (i : V) : V →₀ ℝ := Finsupp.single i 1

lemma full_face {V : Type*} (s : Finset V) (hs : s.Nonempty) :
    s.image vert ∈ (standardComplex (full V)).faces := by
  change s.image vert ∈ (fun t : Finset V => t.image vert) '' {t | t.Nonempty}
  exact ⟨s, hs, rfl⟩

lemma full_common {V : Type*} (x y : Realization (full V)) :
    ∃ s ∈ (standardComplex (full V)).faces,
      x.val ∈ convexHull ℝ (↑s : Set (V →₀ ℝ)) ∧
      y.val ∈ convexHull ℝ (↑s : Set (V →₀ ℝ)) := by
  obtain ⟨a, ha, hx⟩ := x.property
  obtain ⟨b, hb, hy⟩ := y.property
  change a ∈ (fun t : Finset V => t.image vert) '' {t | t.Nonempty} at ha
  change b ∈ (fun t : Finset V => t.image vert) '' {t | t.Nonempty} at hb
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  exact ⟨(u ∪ v).image vert, full_face _ (hu.mono Finset.subset_union_left),
    convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_left)) hx,
    convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_right)) hy⟩

noncomputable def embedLp {V : Type*} : (V →₀ ℝ) →ₗ[ℝ] lp (fun _ : V => ℝ) 2 where
  toFun x := ⟨fun i => x i, by
    have h : Summable (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal) :=
      summable_of_ne_finset_zero (s := x.support) (fun i hi => by
        rw [Finsupp.notMem_support_iff.mp hi, norm_zero, Real.zero_rpow (by norm_num)])
    exact memℓp_gen h⟩
  map_add' x y := by ext i; rfl
  map_smul' r x := by ext i; rfl

lemma embedLp_apply {V : Type*} (x : V →₀ ℝ) (i : V) : embedLp x i = x i := rfl

lemma seg_edist {V : Type*} (x y : V →₀ ℝ) :
    segmentLength x y = edist (embedLp x) (embedLp y) := by
  rw [edist_dist, dist_eq_norm, ← map_sub]
  unfold segmentLength
  congr 1
  generalize x - y = z
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (embedLp z)
  norm_num [ENNReal.toReal_ofNat, Real.rpow_natCast, embedLp_apply, Real.norm_eq_abs, sq_abs] at h
  rw [tsum_eq_sum (s := z.support) (fun i hi => by simp [Finsupp.notMem_support_iff.mp hi])] at h
  rw [Finsupp.sum, ← h, Real.sqrt_sq (norm_nonneg _)]

lemma chain_bound {A : Type*} [PseudoEMetricSpace A] (k : ℕ) (p : Fin (k + 1) → A) :
    edist (p 0) (p (Fin.last k)) ≤ ∑ i : Fin k, edist (p i.castSucc) (p i.succ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    refine (edist_triangle _ (p (Fin.succ 0)) _).trans (add_le_add_right ?_ _)
    simpa only [Fin.succ_last, Fin.succ_castSucc] using ih (fun i => p i.succ)

lemma full_edist {V : Type*} (x y : Realization (full V)) :
    plEDist (full V) x y = edist (embedLp x.val) (embedLp y.val) := by
  apply le_antisymm
  · obtain ⟨s, hs, hx, hy⟩ := full_common x y
    rw [← seg_edist]
    apply sInf_le
    refine ⟨1, Fin.cons x (fun _ => y), rfl, rfl, ?_, ?_⟩
    · intro i
      fin_cases i
      exact ⟨s, hs, hx, hy⟩
    · simp
  · apply le_sInf
    rintro _ ⟨k, p, hx, hy, _, rfl⟩
    simp_rw [seg_edist]
    rw [← hx, ← hy]
    exact chain_bound k (fun i => embedLp (p i).val)

lemma full_topology {V : Type*} : plTopology (full V) =
    TopologicalSpace.induced (fun x : Realization (full V) => embedLp x.val) inferInstance := by
  let e := fun x : Realization (full V) => embedLp x.val
  let := plTopology (full V)
  apply le_antisymm
  · intro U hU
    change @IsOpen _ (TopologicalSpace.induced e _) U at hU
    obtain ⟨O, hO, rfl⟩ := hU
    have H : e ⁻¹' O = ⋃ (x : Realization (full V)) (r : ℝ≥0∞)
        (_ : Metric.eball (e x) r ⊆ O), {y | plEDist (full V) x y < r} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨r, hr, hball⟩ := EMetric.isOpen_iff.mp hO _ hx
        exact ⟨x, r, hball, by simpa [full_edist] using hr⟩
      · rintro ⟨y, r, hs, h⟩
        apply hs
        change edist (e x) (e y) < r
        rwa [edist_comm, ← full_edist y x]
    change IsOpen (e ⁻¹' O)
    rw [H]
    exact isOpen_iUnion (fun x => isOpen_iUnion (fun r => isOpen_iUnion (fun _ =>
      TopologicalSpace.GenerateOpen.basic _ ⟨x, r, rfl⟩)))
  · apply le_generateFrom
    rintro U ⟨x, r, rfl⟩
    exact ⟨Metric.eball (e x) r, Metric.isOpen_eball, by ext y; simp [e, full_edist, edist_comm]⟩

noncomputable def rvert {V : Type*} (i : V) : Realization (full V) :=
  ⟨vert i, {vert i}, by simpa only [Finset.image_singleton] using full_face {i} (by simp),
    subset_convexHull ℝ _ (by simp)⟩

lemma full_connected {V : Type*} [Nonempty V] :
    @ConnectedSpace (Realization (full V)) (plTopology (full V)) := by
  let := plTopology (full V)
  let e := fun x : Realization (full V) => embedLp x.val
  have he : Topology.IsInducing e := ⟨full_topology⟩
  have hc : Convex ℝ (Set.range e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    obtain ⟨s, hs, hx, hy⟩ := full_common x y
    have hz := (convex_convexHull ℝ (↑s : Set (V →₀ ℝ))) hx hy ha hb hab
    refine ⟨⟨a • x.val + b • y.val, s, hs, hz⟩, ?_⟩
    simp [e]
  have : Nonempty (Realization (full V)) := ⟨rvert (Classical.choice ‹Nonempty V›)⟩
  apply connectedSpace_iff_univ.mpr
  refine ⟨Set.univ_nonempty, he.isPreconnected_image.mp ?_⟩
  rw [Set.image_univ]
  exact hc.isPreconnected

lemma full_coord {V : Type*} (x : Realization (full V)) (i : V) : x.val i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨s, hs, hx⟩ := x.property
  change s ∈ (fun t : Finset V => t.image vert) '' {t | t.Nonempty} at hs
  obtain ⟨t, _, rfl⟩ := hs
  let e : (V →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lapply i
  apply convexHull_min (s := (↑(t.image vert) : Set (V →₀ ℝ))) (t := e ⁻¹' Set.Icc 0 1) _ ((convex_Icc _ _).linear_preimage e) hx
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  change Finsupp.single j (1 : ℝ) i ∈ Set.Icc 0 1
  by_cases H : j = i <;> simp [H]

noncomputable def edgeVec {V : Type*} (i j : V) (t : ℝ) : V →₀ ℝ :=
  (1 - t) • vert i + t • vert j

noncomputable def edgePoint {V : Type*} (i j : V) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    Realization (full V) := by
  refine ⟨edgeVec i j t, ({i, j} : Finset V).image vert, full_face _ (by simp), ?_⟩
  apply (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  all_goals simp

lemma edgeVec_ne {V : Type*} {i j : V} (hij : i ≠ j) {t : ℝ} (ht : t ≠ 0) :
    vert i ≠ edgeVec i j t := by
  intro h
  have H := congrArg (fun u : V →₀ ℝ => u j) h
  simp [edgeVec, hij] at H
  exact ht H.symm

lemma edgeVec_half {V : Type*} (i j : V) (t : ℝ) :
    (1 / 2 : ℝ) • vert i + (1 / 2 : ℝ) • edgeVec i j t = edgeVec i j (t / 2) := by
  unfold edgeVec
  module

lemma half_face {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {S : Set (Finset E)}
    {a b : E} (hne : a ≠ b) (hs : ({a} : Finset E) ∈ S) (hp : ({a,b} : Finset E) ∈ S) :
    ({a} : Finset E) ∈ barycentricStep S ∧
    ({a, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b} : Finset E) ∈ barycentricStep S := by
  have hcent : ({a,b} : Finset E).centroid ℝ id = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
    rw [Finset.centroid, Finset.affineCombination_eq_linear_combination]
    · simp [Finset.centroidWeights, Finset.card_pair hne, Finset.sum_pair hne, one_div]
    · norm_num [Finset.centroidWeights, Finset.card_pair hne, Finset.sum_pair hne]
  have hsingle : ({a} : Finset E).centroid ℝ id = a := by
    rw [Finset.centroid, Finset.affineCombination_eq_linear_combination]
    · simp [Finset.centroidWeights]
    · simp [Finset.centroidWeights]
  constructor
  · refine ⟨{{a}}, by simp, ?_, ?_, by simp only [Finset.image_singleton, hsingle]⟩
    · intro u hu
      rcases Finset.mem_singleton.mp hu with rfl
      exact hs
    · simp
  · refine ⟨{{a}, {a,b}}, by simp, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hs
      · rwa [Finset.mem_singleton.mp hu]
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
    · simp only [Finset.image_insert, Finset.image_singleton, hsingle, hcent]
      ext v
      simp

lemma dyad_face {V : Type*} {i j : V} (hij : i ≠ j) (n : ℕ) :
    ({vert i} : Finset (V →₀ ℝ)) ∈ subdivisionFaces (standardComplex (full V)).faces n ∧
    ({vert i, edgeVec i j ((1 / 2 : ℝ) ^ n)} : Finset (V →₀ ℝ)) ∈
      subdivisionFaces (standardComplex (full V)).faces n := by
  induction n with
  | zero =>
    constructor
    · simpa [subdivisionFaces] using full_face {i} (by simp)
    · simpa [subdivisionFaces, edgeVec] using full_face {i, j} (by simp)
  | succ n ih =>
    rw [subdivisionFaces, pow_succ, show (1 / 2 : ℝ)^n * (1 / 2) = (1 / 2 : ℝ)^n / 2 by ring, ← edgeVec_half]
    exact half_face (edgeVec_ne hij (pow_ne_zero n (by norm_num : (1 / 2 : ℝ) ≠ 0))) ih.1 ih.2

lemma pair_comb {A P : Type*} [DecidableEq A] [AddCommGroup P] [Module ℝ P]
    {a b : A} (hab : a ≠ b) (f : A → P) (w : A → ℝ) (h : w a + w b = 1) :
    ({a,b} : Finset A).affineCombination ℝ f w = w a • f a + w b • f b := by
  rw [Finset.affineCombination_eq_linear_combination, Finset.sum_pair hab]
  rwa [Finset.sum_pair hab]

lemma simp_mid {V W : Type*} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {n m : ℕ} {h : Realization K → Realization L} (hh : IsSimplicialRealization n m h)
    (a b x : Realization K) (hab : a.val ≠ b.val)
    (hs : ({a.val,b.val} : Finset (V →₀ ℝ)) ∈ subdivisionFaces (standardComplex K).faces n)
    (hx : x.val = (1 / 2 : ℝ) • a.val + (1 / 2 : ℝ) • b.val) :
    (h x).val = (1 / 2 : ℝ) • (h a).val + (1 / 2 : ℝ) • (h b).val := by
  obtain ⟨g, _, hg⟩ := hh
  let w₁ := fun v : V →₀ ℝ => if v = a.val then (1 : ℝ) else 0
  let w₂ := fun v : V →₀ ℝ => if v = b.val then (1 : ℝ) else 0
  let w := fun _ : V →₀ ℝ => (1 / 2 : ℝ)
  have ws₁ : w₁ a.val + w₁ b.val = 1 := by simp [w₁, hab.symm]
  have ws₂ : w₂ a.val + w₂ b.val = 1 := by simp [w₂, hab]
  have ws : w a.val + w b.val = 1 := by norm_num [w]
  have h₁ := hg _ hs w₁ (fun v _ => by dsimp [w₁]; split <;> norm_num)
    (by rwa [Finset.sum_pair hab]) a (by rw [pair_comb hab id _ ws₁]; simp [w₁, hab.symm])
  have h₂ := hg _ hs w₂ (fun v _ => by dsimp [w₂]; split <;> norm_num)
    (by rwa [Finset.sum_pair hab]) b (by rw [pair_comb hab id _ ws₂]; simp [w₂, hab])
  have hm := hg _ hs w (fun _ _ => by norm_num [w]) (by rwa [Finset.sum_pair hab]) x
    (by rw [pair_comb hab id _ ws]; exact hx)
  rw [pair_comb hab g _ ws₁] at h₁
  rw [pair_comb hab g _ ws₂] at h₂
  simp [w₁, hab.symm] at h₁
  simp [w₂, hab] at h₂
  rw [pair_comb hab g _ ws, ← h₁, ← h₂] at hm
  exact hm

abbrev Src := ULift.{u} ℕ
abbrev Tgt := ULift.{v} Bool
abbrev lo : Tgt := ULift.up false
abbrev hi : Tgt := ULift.up true

noncomputable def bump (i : ℕ) (t : ℝ) : ℝ := max 0 (1 - ((i : ℝ) + 2) * (1 - t))

lemma bump_zero (i : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) : bump i t = 0 := by
  unfold bump
  apply max_eq_left
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hi (show 0 ≤ 1 - t by linarith)]

noncomputable def spikes (x : Realization (full Src)) : ℝ := ∑' i : Src, bump i.down (x.val i)

lemma spikes_range (x : Realization (full Src)) : min 1 (spikes x) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_min zero_le_one (tsum_nonneg fun i => le_max_left _ _), min_le_left _ _⟩

lemma spikes_cont : @Continuous _ _ (plTopology (full Src.{u})) _ spikes := by
  let := plTopology (full Src.{u})
  let e := fun x : Realization (full Src.{u}) => embedLp x.val
  have hc : Continuous e := (show Topology.IsInducing e from ⟨full_topology⟩).continuous
  rw [continuous_iff_continuousAt]
  intro x
  have hn : ∀ᶠ y in 𝓝 x, e y ∈ Metric.ball (e x) (1 / 2) :=
    hc.continuousAt (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
  have heq : spikes =ᶠ[𝓝 x] (fun y => ∑ i ∈ x.val.support, bump i.down (y.val i)) := by
    filter_upwards [hn] with y hy
    apply tsum_eq_sum
    intro i hi
    apply bump_zero
    have hx0 := Finsupp.notMem_support_iff.mp hi
    have hd := (lp.lipschitzWith_one_eval (E := fun _ : Src.{u} => ℝ) 2 i).dist_le_mul (e y) (e x)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, embedLp_apply, embedLp_apply, hx0, sub_zero] at hd
    exact (le_abs_self _).trans (hd.trans (Metric.mem_ball.mp hy).le)
  have H (i : Src.{u}) : Continuous (fun y : Realization (full Src.{u}) => bump i.down (y.val i)) := by
    have he : Continuous (fun y : Realization (full Src.{u}) => y.val i) :=
      (lp.lipschitzWith_one_eval (E := fun _ : Src.{u} => ℝ) 2 i).continuous.comp hc
    unfold bump
    fun_prop
  exact (continuous_finsetSum _ (fun i _ => H i)).continuousAt.congr heq.symm

lemma spike_at_vert (x : Realization (full Src)) (i : Src) (hx : x.val = vert i) : spikes x = 1 := by
  unfold spikes
  rw [tsum_eq_single i]
  · simp [hx, bump]
  · intro j hj
    apply bump_zero
    simp [hx, hj.symm]

lemma spike_at_edge (x : Realization (full Src)) {i j : Src} (hi : i ≠ j) {t : ℝ}
    (ht : t ≤ 1 / 2) (hit : 1 ≤ ((i.down : ℝ) + 2) * t) (hx : x.val = edgeVec i j t) :
    spikes x = 0 := by
  unfold spikes
  have H (k : Src) : bump k.down (x.val k) = 0 := by
    rcases eq_or_ne k i with rfl | hk
    · have he : x.val k = 1 - t := by simp [hx, edgeVec, hi.symm]
      rw [he, bump, max_eq_left]
      nlinarith only [hit]
    · apply bump_zero
      by_cases hz : k = j
      · subst k
        simpa [hx, edgeVec, hi] using ht
      · have hz' : j ≠ k := Ne.symm hz
        simp [hx, edgeVec, hk.symm, hz']
  simp [H]

noncomputable def counter (x : Realization (full Src.{u})) : Realization (full Tgt.{v}) :=
  edgePoint lo hi (min 1 (spikes x)) (spikes_range x)

lemma counter_coord (x : Realization (full Src.{u})) : (counter x).val hi.{v} = min 1 (spikes x) := by
  change edgeVec lo hi (min 1 (spikes x)) hi.{v} = _
  simp [edgeVec, lo, hi]

lemma counter_cont : @Continuous _ _ (plTopology (full Src.{u})) (plTopology (full Tgt.{v})) counter := by
  let := plTopology (full Src.{u})
  rw [full_topology (V := Tgt.{v})]
  apply continuous_induced_rng.mpr
  change Continuous (fun x : Realization (full Src.{u}) => embedLp (edgeVec lo hi.{v} (min 1 (spikes x))))
  simp only [edgeVec, map_add, map_smul]
  have hc : Continuous spikes := spikes_cont
  fun_prop

lemma counter_coarse : ∃ C : ℝ≥0, ∀ x y : Realization (full Src.{u}),
    plEDist (full Tgt.{v}) (counter x) (counter y) ≤ (C : ℝ≥0∞) * (1 + plEDist (full Src.{u}) x y) := by
  let z := embedLp (vert hi.{v}) - embedLp (vert lo)
  refine ⟨‖z‖₊, ?_⟩
  intro x y
  let t := min 1 (spikes x)
  let s := min 1 (spikes y)
  have ht : t ∈ Set.Icc 0 1 := spikes_range x
  have hs : s ∈ Set.Icc 0 1 := spikes_range y
  have hn : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  rw [full_edist, edist_dist, dist_eq_norm]
  change ENNReal.ofReal ‖embedLp (edgeVec lo hi.{v} t) - embedLp (edgeVec lo hi.{v} s)‖ ≤ _
  have he : embedLp (edgeVec lo hi.{v} t) - embedLp (edgeVec lo hi.{v} s) = (t - s) • z := by
    simp only [z, edgeVec, map_add, map_smul]
    module
  rw [he, norm_smul, Real.norm_eq_abs]
  calc
    ENNReal.ofReal (|t - s| * ‖z‖) ≤ ENNReal.ofReal ‖z‖ := ENNReal.ofReal_le_ofReal (by
      simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg z))
    _ ≤ (‖z‖₊ : ℝ≥0∞) * (1 + plEDist (full Src.{u}) x y) := by
      change ENNReal.ofReal ((‖z‖₊ : ℝ≥0) : ℝ) ≤ _
      rw [ENNReal.ofReal_coe_nnreal, mul_add, mul_one]
      exact le_self_add

lemma coord_close {V : Type*} {x y : Realization (full V)} (i : V) {ε : ℝ}
    (h : plEDist (full V) x y < ENNReal.ofReal ε) : |x.val i - y.val i| < ε := by
  rw [full_edist] at h
  have H := (lp.lipschitzWith_one_eval (E := fun _ : V => ℝ) 2 i) (embedLp x.val) (embedLp y.val)
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at H
  change ENNReal.ofReal |x.val i - y.val i| ≤ _ at H
  have h' := ENNReal.toReal_lt_of_lt_ofReal (H.trans_lt h)
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using h'

end OMA.S_mo_503574

open OMA.S_mo_503574
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503574.main) := by
  intro H
  obtain ⟨n, m, h, hh, hclose⟩ := H (full Src) (full Tgt) full_connected full_connected
    counter counter_cont counter_coarse (1 / 4) (by norm_num)
  let d : ℝ := (1 / 2) ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n)
  have hd₂ : 0 < d / 2 := by positivity
  obtain ⟨i, hi'⟩ := exists_nat_gt (max 0 (1 / (d / 2)))
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    exact (not_lt_of_ge (le_max_left (0 : ℝ) (1 / (d / 2)))) (by simpa using hi')
  have hit : 1 ≤ ((i : ℝ) + 2) * (d / 2) := (div_le_iff₀ hd₂).mp (by
    have hn := (le_max_right 0 (1 / (d / 2))).trans_lt hi'
    linarith)
  let a := rvert (ULift.up i : Src)
  let b := edgePoint (ULift.up i : Src) (ULift.up 0) d ⟨hd.le, hd'⟩
  let x := edgePoint (ULift.up i : Src) (ULift.up 0) (d / 2) ⟨hd₂.le, by linarith⟩
  have hne : (ULift.up i : Src) ≠ ULift.up 0 := fun e => hi0 (congrArg ULift.down e)
  have ha : (counter a).val hi = 1 := by rw [counter_coord, spike_at_vert a _ rfl, min_self]
  have hx : (counter x).val hi = 0 := by
    rw [counter_coord, spike_at_edge x hne (by linarith : d / 2 ≤ 1 / 2) hit rfl]
    norm_num
  have hdist (y : Realization (full Src)) : |(counter y).val hi - (h y).val hi| < 1 / 4 :=
    coord_close hi ((le_iSup (fun y => plEDist (full Tgt) (counter y) (h y)) y).trans_lt hclose)
  have hA := (abs_lt.mp (hdist a)).2
  have hX := (abs_lt.mp (hdist x)).1
  rw [ha] at hA
  rw [hx] at hX
  have hB := (full_coord (h b) hi).1
  have hm := simp_mid hh a b x (edgeVec_ne hne hd.ne') (dyad_face hne n).2 (edgeVec_half _ _ d).symm
  have hm' := congrArg (fun u : Tgt →₀ ℝ => u hi) hm
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hm'
  linarith
