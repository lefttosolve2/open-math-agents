import OMAStatements.S_mo_262189
open OMA.S_mo_262189
open scoped Manifold ContDiff Pointwise Topology
open Set Filter

lemma oma262189_chain {E : Type} [NormedAddCommGroup E]
    {S : Set E} (hS : IsCompact S) (z : S)
    (N : ℕ → ℕ) (p : ℕ → ℕ → S) (d : ℕ → ℝ)
    (hstart : ∀ i, p i 0 = z)
    (hstep : ∀ i k, k < N i → dist (p i (k+1)) (p i k) ≤ d i)
    (hd : Tendsto d atTop (𝓝 0)) {A : Set E} (hA : IsClosed A)
    (hend : ∀ i, (p i (N i) : E) ∈ A) :
    ∃ b ∈ connectedComponent z, (b : E) ∈ A := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨b, -, φ, hφ, hb⟩ :=
    (isCompact_univ : IsCompact (univ : Set S)).tendsto_subseq
      (x := fun i => p i (N i)) (fun _ => mem_univ _)
  refine ⟨b, ?_, hA.mem_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp hb)
    (Eventually.of_forall fun i => hend (φ i))⟩
  rw [connectedComponent_eq_iInter_isClopen]
  refine mem_iInter.mpr fun U => ?_
  let f : S → ℝ := U.val.indicator fun _ => 1
  have hf : Continuous f := U.property.1.continuous_indicator continuous_const
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) 1 zero_lt_one
  have he : ∀ᶠ i in atTop, d (φ i) < δ :=
    (hd.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hδ)
  have hc : ∀ᶠ i in atTop, p (φ i) (N (φ i)) ∈ U.val := by
    filter_upwards [he] with i hi
    generalize hq : φ i = j at hi ⊢
    have aux : ∀ k ≤ N j, p j k ∈ U.val := by
      intro k
      induction k with
      | zero => intro _; rw [hstart]; exact U.property.2
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        by_contra hn
        have hlt := hδf (lt_of_le_of_lt (hstep j k (by omega)) hi)
        have hbad : dist (f (p j (k+1))) (f (p j k)) < 1 := hlt
        simpa [f, indicator_of_mem hprev, indicator_of_notMem hn, Real.dist_eq] using hbad
    exact aux _ le_rfl
  exact U.property.1.1.mem_of_tendsto hb hc

lemma oma262189_chart (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G] :
    let E := EuclideanSpace ℝ (Fin n)
    let e := chartAt E (1 : G)
    let c : G → E := fun g => e g - e 1
    let a : E → G := fun v => e.symm (v + e 1)
    ∃ R : ℝ, 0 < R ∧
      (∀ x, ‖x‖ ≤ R → x + e 1 ∈ e.target) ∧
      (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
        a x * a y ∈ e.source ∧
        ‖c (a x * a y) - c (a x) - y‖ ≤ (1/16 : ℝ) * ‖y‖) := by
  letI := topologicalGroup_of_lieGroup (𝓡 n) ∞ (G := G)
  let E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E (1 : G)
  let c : G → E := fun g => e g - e 1
  let a : E → G := fun v => e.symm (v + e 1)
  have h1 : (1 : G) ∈ e.source := mem_chart_source E 1
  have ht : e (1 : G) ∈ e.target := e.map_source h1
  have ha0 : a 0 = 1 := by simpa [a] using e.left_inv h1
  have ha : ContinuousAt a 0 := (e.symm.continuousAt ht).comp_of_eq
    (continuousAt_id.add continuousAt_const) (zero_add _)
  let m : E × E → E := fun p => e (e.symm p.1 * e.symm p.2)
  have hm : ContDiffAt ℝ ∞ m (e 1, e 1) := by
    have h := (contMDiff_mul (𝓡 n) (∞ : ℕ∞ω) (G := G)) (1, 1)
    rw [contMDiffAt_iff] at h
    have h' := h.2
    rw [extChartAt_prod] at h'
    simp only [mul_one] at h'
    change ContDiffWithinAt ℝ ∞ m (range (id : E × E → E × E)) (e 1, e 1) at h'
    simpa only [range_id, contDiffWithinAt_univ] using h'
  let z : E × E := (e 1, e 1)
  let L : E × E →L[ℝ] E := fderiv ℝ m z
  have hs : HasStrictFDerivAt m L z := hm.hasStrictFDerivAt (by simp)
  have hL : ∀ y : E, L (0, y) = y := by
    intro y
    let f : E → E × E := fun b => (e 1, b)
    have hfd : HasFDerivAt f (ContinuousLinearMap.inr ℝ E E) (e 1) := by
      exact (hasFDerivAt_const (e 1) (e 1)).prodMk (hasFDerivAt_id (e 1))
    have hcomp := hs.hasFDerivAt.comp (e 1) hfd
    have hid : (m ∘ f) =ᶠ[𝓝 (e 1)] id := by
      filter_upwards [e.open_target.mem_nhds ht] with b hb
      simp [m, f, e.left_inv h1, e.right_inv hb]
    have heq := (hcomp.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (e 1))
    exact DFunLike.congr_fun heq y
  have he := hs.isLittleO.def (show (0 : ℝ) < 1/16 by norm_num)
  let f : E × E → (E × E) × (E × E) :=
    fun p => ((p.1 + e 1, p.2 + e 1), (p.1 + e 1, e 1))
  have hf : Continuous f := by fun_prop
  have hf0 : f (0, 0) = (z, z) := by simp [f, z]
  have hev : ∀ᶠ p : E × E in 𝓝 (0, 0),
      ‖m (f p).1 - m (f p).2 - L ((f p).1 - (f p).2)‖ ≤
        (1/16 : ℝ) * ‖(f p).1 - (f p).2‖ :=
    (show Tendsto f (𝓝 (0, 0)) (𝓝 (z,z)) by
      rw [← hf0]; exact hf.continuousAt).eventually he
  have hat : ∀ᶠ v : E in 𝓝 0, v + e 1 ∈ e.target :=
    (continuousAt_id.add continuousAt_const).tendsto.eventually
      (by simpa using e.open_target.mem_nhds ht)
  have hsrc : ∀ᶠ p : E × E in 𝓝 (0, 0), a p.1 * a p.2 ∈ e.source := by
    have hfst : ContinuousAt (fun p : E × E => a p.1) (0,0) :=
      ha.comp_of_eq (continuousAt_fst (p := ((0 : E), (0 : E)))) rfl
    have hsnd : ContinuousAt (fun p : E × E => a p.2) (0,0) :=
      ha.comp_of_eq (continuousAt_snd (p := ((0 : E), (0 : E)))) rfl
    have hh := hfst.mul hsnd
    apply hh.tendsto.eventually
    simpa [ha0] using e.open_source.mem_nhds h1
  have ht' : ∀ᶠ p : E × E in 𝓝 (0, 0),
      p.1 + e 1 ∈ e.target ∧ p.2 + e 1 ∈ e.target :=
    ((continuousAt_fst (p := ((0 : E), (0 : E)))).tendsto.eventually hat).and
      ((continuousAt_snd (p := ((0 : E), (0 : E)))).tendsto.eventually hat)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hev.and hsrc).and ht')
  refine ⟨r/2, by positivity, ?_, ?_⟩
  · intro x hx
    have hx' : (x, (0 : E)) ∈ Metric.ball (0, 0) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [dist_zero_right, dist_self, max_eq_left (norm_nonneg x)]
      linarith
    exact (hball hx').2.1
  · intro x y hx hy
    have hxy : (x,y) ∈ Metric.ball (0, 0) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [dist_zero_right, max_lt_iff]
      constructor <;> linarith
    obtain ⟨⟨hexy, hsource⟩, hxt, hyt⟩ := hball hxy
    refine ⟨hsource, ?_⟩
    have hh : (f (x,y)).1 - (f (x,y)).2 = (0,y) := by simp [f]
    rw [hh, hL] at hexy
    simpa [m, f, a, c, e.left_inv h1, Prod.norm_def, max_eq_right (norm_nonneg y),
      sub_sub_sub_cancel_right] using hexy

lemma oma262189_iter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {R : ℝ} (hR : 0 < R) (h0 : (0 : E) ∈ S)
    (m : E → E → E)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖m x y - x - y‖ ≤ (1/16 : ℝ) * ‖y‖ ∧ (‖m x y‖ ≤ R → m x y ∈ S))
    (x : ℕ → E) (hx : ∀ i, x i ∈ S) (hx0 : ∀ i, x i ≠ 0)
    (htend : Tendsto x atTop (𝓝 0)) {v : E} (hv : ‖v‖ = 1)
    (hvt : Tendsto (fun i => ‖x i‖⁻¹ • x i) atTop (𝓝 v))
    (hS : IsCompact S) (t : ℝ) (ht : 0 < t) (htR : t < R/2) :
    ∃ b ∈ connectedComponent (⟨0,h0⟩ : S), ‖(b : E) - t • v‖ ≤ t/4 := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend (t/16) (by positivity)).and
      (Metric.tendsto_nhds.mp hvt (1/16) (by norm_num)))
  let y (i : ℕ) := x (i+j)
  let r (i : ℕ) := ‖y i‖
  have hr (i : ℕ) : 0 < r i := norm_pos_iff.mpr (hx0 _)
  have hrs (i : ℕ) : r i < t/16 := by
    simpa [r, y, dist_zero_right] using (hj (i+j) (by omega)).1
  have hdir (i : ℕ) : ‖y i - r i • v‖ ≤ (1/16 : ℝ) * r i := by
    have h := (hj (i+j) (by omega)).2
    change dist ((r i)⁻¹ • y i) v < 1/16 at h
    rw [dist_eq_norm] at h
    have he : y i - r i • v = r i • ((r i)⁻¹ • y i - v) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (hr i), mul_comm]
    gcongr
  let N (i : ℕ) : ℕ := ⌊t / r i⌋₊
  have hN (i k : ℕ) (hk : k ≤ N i) : (k : ℝ) * r i ≤ t := by
    apply (le_div_iff₀ (hr i)).mp
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  let p (i k : ℕ) : E := Nat.rec 0 (fun _ z => m z (y i)) k
  have hp0 (i : ℕ) : p i 0 = 0 := rfl
  have hps (i k : ℕ) : p i (k+1) = m (p i k) (y i) := rfl
  have hp (i k : ℕ) (hk : k ≤ N i) :
      p i k ∈ S ∧ ‖p i k‖ ≤ R ∧
        ‖p i k - ((k : ℝ) * r i) • v‖ ≤ ((k : ℝ) * r i) / 8 := by
    induction k with
    | zero => simp [hp0, h0, hR.le]
    | succ k ih =>
      obtain ⟨hmS, hmR, he⟩ := ih (by omega)
      have hs := hm (p i k) hmS (y i) (hx _) hmR (show r i ≤ R by linarith [hrs i])
      have hdecomp : p i (k+1) - (((k+1 : ℕ) : ℝ) * r i) • v =
          (m (p i k) (y i) - p i k - y i) +
          (p i k - ((k : ℝ) * r i) • v) + (y i - r i • v) := by
        push_cast
        rw [add_mul, one_mul, add_smul]
        rw [hps]
        abel
      have herror : ‖p i (k+1) - (((k+1 : ℕ) : ℝ) * r i) • v‖ ≤
          (((k+1 : ℕ) : ℝ) * r i) / 8 := by
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        have hle := norm_add_le (m (p i k) (y i) - p i k - y i)
          (p i k - ((k : ℝ) * r i) • v)
        push_cast
        linarith [hs.1, hdir i]
      have hsize := norm_le_norm_sub_add (p i (k+1)) ((((k+1 : ℕ) : ℝ) * r i) • v)
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hsize
      have hR' : ‖p i (k+1)‖ ≤ R := by linarith [hN i (k+1) hk]
      exact ⟨by rw [hps]; exact hs.2 (by rwa [← hps]), hR', herror⟩
  let P (i k : ℕ) : S := ⟨p i (min k (N i)), (hp i _ (min_le_right _ _)).1⟩
  have hP (i k : ℕ) (hk : k ≤ N i) : (P i k : E) = p i k := by simp [P, min_eq_left hk]
  have hstep (i k : ℕ) (hk : k < N i) : dist (P i (k+1)) (P i k) ≤ 2 * r i := by
    rw [Subtype.dist_eq, hP i _ (by omega), hP i _ hk.le, dist_eq_norm]
    have h := hp i k hk.le
    have hh := (hm _ h.1 _ (hx _) h.2.1 (show r i ≤ R by linarith [hrs i])).1
    rw [hps]
    change ‖m (p i k) (y i) - p i k - y i‖ ≤ (1/16 : ℝ) * r i at hh
    have hh' : ‖m (p i k) (y i) - p i k‖ ≤
        ‖m (p i k) (y i) - p i k - y i‖ + r i :=
      norm_le_norm_sub_add _ _
    linarith [hr i]
  have hend (i : ℕ) : ‖(P i (N i) : E) - t • v‖ ≤ t/4 := by
    rw [hP i _ le_rfl]
    have hf := (div_lt_iff₀ (hr i)).mp (Nat.lt_floor_add_one (t / r i))
    have hft := hN i (N i) le_rfl
    have heq : p i (N i) - t • v =
        (p i (N i) - ((N i : ℝ) * r i) • v) + (((N i : ℝ) * r i) - t) • v := by
      rw [sub_smul]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hft)]
    have he := (hp i (N i) le_rfl).2.2
    change t < ((N i : ℝ) + 1) * r i at hf
    rw [add_mul, one_mul] at hf
    linarith [hrs i]
  have hdt : Tendsto (fun i => 2 * r i) atTop (𝓝 0) := by
    have hshift : Tendsto (fun i : ℕ => i+j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k => ⟨k, fun i hi => by omega⟩
    have hy : Tendsto y atTop (𝓝 0) := htend.comp hshift
    simpa using (hy.norm.const_mul (2 : ℝ))
  simpa only [Metric.mem_closedBall, dist_eq_norm] using oma262189_chain hS ⟨0,h0⟩ N P (fun i => 2 * r i)
    (fun i => Subtype.ext (by simp [P, hp0])) hstep hdt
    (Metric.isClosed_closedBall (x := t • v) (ε := t/4))
    (fun i => Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hend i))

set_option maxHeartbeats 1000000 in
lemma oma262189_open (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    IsOpen (connectedComponent (1 : H)) := by
  classical
  letI := topologicalGroup_of_lieGroup (𝓡 n) ∞ (G := G)
  let E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E (1 : G)
  let c : G → E := fun g => e g - e 1
  let a : E → G := fun v => e.symm (v + e 1)
  obtain ⟨R, hR, htarget, hmul⟩ := oma262189_chart n G
  change (∀ x : E, ‖x‖ ≤ R → x + e 1 ∈ e.target) at htarget
  change (∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
    a x * a y ∈ e.source ∧ ‖c (a x * a y) - c (a x) - y‖ ≤ (1/16 : ℝ) * ‖y‖) at hmul
  let K := Subgroup.connectedComponentOfOne H
  change IsOpen (K : Set H)
  apply K.isOpen_of_mem_nhds
  by_contra hn
  have h1 : (1 : G) ∈ e.source := mem_chart_source E 1
  have ha0 : a 0 = 1 := by simpa [a] using e.left_inv h1
  have hc0 : c 1 = 0 := sub_self _
  have hac (g : G) (hg : g ∈ e.source) : a (c g) = g := by
    simp [a, c, e.left_inv hg]
  have hca (x : E) (hx : ‖x‖ ≤ R) : c (a x) = x := by
    simp [a, c, e.right_inv (htarget x hx)]
  have ha (x : E) (hx : ‖x‖ ≤ R) : ContinuousAt a x :=
    (e.symm.continuousAt (htarget x hx)).comp_of_eq
      (show ContinuousAt (fun v : E => v + e 1) x from
        continuousAt_id.add continuousAt_const) rfl
  have hc : ContinuousAt c 1 := (e.continuousAt h1).sub continuousAt_const
  let B : Set E := Metric.closedBall 0 R
  let S : Set E := {x | x ∈ B ∧ a x ∈ H}
  have hB : IsCompact B := isCompact_closedBall _ _
  have haB : ContinuousOn a B := fun x hx => (ha x (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx)).continuousWithinAt
  have hS : IsCompact S := by
    let T : Set B := (fun x : B => a x) ⁻¹' (H : Set G)
    letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
    have hT : IsClosed T := hH.preimage haB.domRestrict
    have heq : S = Subtype.val '' T := by
      ext x
      exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩, by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩
    rw [heq]
    exact hT.isCompact.image continuous_subtype_val
  have hnorm (x : S) : ‖(x : E)‖ ≤ R := by
    simpa [B, Metric.mem_closedBall, dist_zero_right] using x.2.1
  have h0 : (0 : E) ∈ S := ⟨Metric.mem_closedBall.mpr (by simpa using hR.le), ha0 ▸ H.one_mem⟩
  let z : S := ⟨0,h0⟩
  let q : S → H := fun x => ⟨a x, x.2.2⟩
  have hq : Continuous q :=
    ((haB.mono (fun _ hx => hx.1)).domRestrict).subtype_mk _
  have hq0 : q z = 1 := Subtype.ext ha0
  have hex (ε : ℝ) (hε : 0 < ε) : ∃ w : S, q w ∉ K ∧ ‖(w : E)‖ < ε := by
    have hnear : ∀ᶠ g : H in 𝓝 1, (g : G) ∈ e.source ∧ ‖c g‖ < min ε R := by
      have hv : Tendsto (fun g : H => (g : G)) (𝓝 1) (𝓝 (1 : G)) :=
        continuous_subtype_val.continuousAt
      have hw : Tendsto (fun g : H => ‖c g‖) (𝓝 1) (𝓝 0) := by
        simpa [hc0] using (hc.tendsto.comp hv).norm
      exact (hv.eventually (e.open_source.mem_nhds h1)).and
        (hw.eventually (gt_mem_nhds (lt_min hε hR)))
    by_contra hno
    apply hn
    filter_upwards [hnear] with g hg
    have hgR := (lt_min_iff.mp hg.2).2.le
    let w : S := ⟨c g, ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hgR),
      by rw [hac g hg.1]; exact g.2⟩⟩
    have hw : q w = g := Subtype.ext (hac g hg.1)
    by_contra hgK
    exact hno ⟨w, hw ▸ hgK, (lt_min_iff.mp hg.2).1⟩
  choose w hwK hw using fun i : ℕ => hex (1 / ((i : ℝ) + 1)) (by positivity)
  have hmin (i : ℕ) : ∃ b : S, (q (w i))⁻¹ * q b ∈ K ∧
      ∀ s : S, (q (w i))⁻¹ * q s ∈ K → ‖(b : E)‖ ≤ ‖(s : E)‖ := by
    let T : Set S := (fun s : S => (q (w i))⁻¹ * q s) ⁻¹' (K : Set H)
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    have hk : IsClosed (K : Set H) := isClosed_connectedComponent
    have hT : IsCompact T := (hk.preimage (continuous_const.mul hq)).isCompact
    have hnT : T.Nonempty := ⟨w i, by simp [T]⟩
    obtain ⟨b, hb, hbmin⟩ := hT.exists_isMinOn hnT
      (continuous_subtype_val.norm.continuousOn : ContinuousOn (fun s : S => ‖(s : E)‖) T)
    exact ⟨b, hb, fun s hs => hbmin hs⟩
  choose b hb hbmin using hmin
  let x (i : ℕ) : E := b i
  have hx0 (i : ℕ) : x i ≠ 0 := by
    intro he
    have he' : b i = z := Subtype.ext he
    have hh := hb i
    rw [he', hq0, mul_one] at hh
    exact hwK i (by simpa using K.inv_mem hh)
  have hxt : Tendsto x atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun i hi => ?_⟩
    rw [dist_zero_right]
    have hn' : 1 / ε < (i : ℝ) := hN.trans_le (Nat.cast_le.mpr hi)
    have hlt : 1 / ((i : ℝ) + 1) < ε := by
      apply (div_lt_iff₀ (by positivity : 0 < (i : ℝ)+1)).mpr
      have hh := (div_lt_iff₀ hε).mp hn'
      nlinarith
    exact ((hbmin i (w i) (by simp)).trans_lt (hw i)).trans hlt
  let u (i : ℕ) : E := ‖x i‖⁻¹ • x i
  have hu (i : ℕ) : ‖u i‖ = 1 := by
    change ‖‖x i‖⁻¹ • x i‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx0 i))]
  have hsph : IsCompact (Metric.sphere (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset Metric.isClosed_sphere Metric.sphere_subset_closedBall
  obtain ⟨v, hv, φ, hφ, hvt⟩ := hsph.tendsto_subseq
    (x := u) (fun i => by simpa [Metric.mem_sphere, dist_zero_right] using hu i)
  have hv' : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hprod (s : E) (hs : s ∈ S) (y : E) (hy : y ∈ S) (hsR : ‖s‖ ≤ R) (hyR : ‖y‖ ≤ R) :
      ‖c (a s * a y) - s - y‖ ≤ (1/16 : ℝ) * ‖y‖ ∧
        (‖c (a s * a y)‖ ≤ R → c (a s * a y) ∈ S) := by
    have hh := hmul s y hsR hyR
    refine ⟨by simpa only [hca s hsR] using hh.2, fun hn => ⟨?_, ?_⟩⟩
    · simpa [B, Metric.mem_closedBall, dist_zero_right] using hn
    · rw [hac _ hh.1]
      exact H.mul_mem hs.2 hy.2
  have hdiv : ContinuousAt (fun p : E × E => a p.1 / a p.2) (0,0) := by
    have hf : ContinuousAt (fun p : E × E => a p.1) (0,0) :=
      (ha 0 (by simpa using hR.le)).comp_of_eq continuousAt_fst rfl
    have hg : ContinuousAt (fun p : E × E => a p.2) (0,0) :=
      (ha 0 (by simpa using hR.le)).comp_of_eq continuousAt_snd rfl
    have hi : ContinuousAt (fun p : E × E => (a p.2)⁻¹) (0,0) :=
      (continuous_inv : Continuous (Inv.inv : G → G)).continuousAt.comp_of_eq hg rfl
    have heq : (fun p : E × E => a p.1 / a p.2) =
        (fun p : E × E => a p.1) * (fun p : E × E => (a p.2)⁻¹) :=
      funext fun p => div_eq_mul_inv (a p.1) (a p.2)
    rw [heq]
    exact hf.mul hi
  have hdiv0 : a 0 / a 0 = 1 := div_self' _
  have he : ∀ᶠ p : E × E in 𝓝 (0,0),
      a p.1 / a p.2 ∈ e.source ∧ ‖c (a p.1 / a p.2)‖ < R := by
    have hh : Tendsto (fun p : E × E => a p.1 / a p.2) (𝓝 (0,0)) (𝓝 1) := by
      simpa only [hdiv0] using hdiv.tendsto
    have hc' : Tendsto (fun p : E × E => ‖c (a p.1 / a p.2)‖) (𝓝 (0,0)) (𝓝 0) := by
      simpa only [hc0, norm_zero, Function.comp_apply] using (hc.tendsto.comp hh).norm
    exact (hh.eventually (e.open_source.mem_nhds h1)).and (hc'.eventually (gt_mem_nhds hR))
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (hxt.comp hφ.tendsto_atTop) (min (R/2) (δ/2)) (by positivity)).and
      (Metric.tendsto_nhds.mp hvt (1/16) (by norm_num)))
  let i := φ j
  let t := ‖x i‖
  have ht : 0 < t := norm_pos_iff.mpr (hx0 i)
  have ht' : t < min (R/2) (δ/2) := by
    simpa [t, i, dist_zero_right, Function.comp_def] using (hj j le_rfl).1
  have htR := (lt_min_iff.mp ht').1
  obtain ⟨s, hs, hse⟩ := oma262189_iter hR h0
    (fun x y => c (a x * a y)) hprod (x ∘ φ) (fun k => (b (φ k)).2)
    (fun k => hx0 (φ k)) (hxt.comp hφ.tendsto_atTop) hv' hvt hS t ht htR
  have hsK : q s ∈ K := by
    change q s ∈ connectedComponent (1 : H)
    rw [← hq0]
    exact hq.mapsTo_connectedComponent z hs
  have hsR := hnorm s
  have hsn : ‖(s : E)‖ ≤ 5*t/4 := by
    have hh := norm_le_norm_sub_add (s : E) (t • v)
    rw [norm_smul, hv', mul_one, Real.norm_eq_abs, abs_of_pos ht] at hh
    linarith
  have hxtv : ‖x i - t • v‖ ≤ t/16 := by
    have hh := (hj j le_rfl).2
    change dist (t⁻¹ • x i) v < 1/16 at hh
    rw [dist_eq_norm] at hh
    have heq : x i - t • v = t • (t⁻¹ • x i - v) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have hxs : ‖x i - (s : E)‖ ≤ 5*t/16 := by
    have heq : x i - (s : E) = (x i - t • v) - ((s : E) - t • v) := by abel
    rw [heq]
    linarith [norm_sub_le (x i - t • v) ((s : E) - t • v)]
  have hbδ : (x i, (s : E)) ∈ Metric.ball (0,0) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_zero_right, max_lt_iff]
    have htd := (lt_min_iff.mp ht').2
    constructor <;> linarith
  obtain ⟨hdsrc, hdR⟩ := hδball hbδ
  let w' : E := c (a (x i) / a s)
  have haw : a w' = a (x i) / a s := hac _ hdsrc
  have hw' : w' ∈ S := ⟨by simpa [B, Metric.mem_closedBall, dist_zero_right] using hdR.le,
    by rw [haw]; exact H.div_mem (b i).2.2 s.2.2⟩
  let b' : S := ⟨w',hw'⟩
  have hb' : q b' = q (b i) / q s := Subtype.ext haw
  have hcos : (q (w i))⁻¹ * q b' ∈ K := by
    rw [hb', div_eq_mul_inv, ← mul_assoc]
    exact K.mul_mem (hb i) (K.inv_mem hsK)
  have hest := (hmul w' s hdR.le hsR).2
  have hcancel : a w' * a s = a (x i) := by
    rw [haw]
    simp [div_eq_mul_inv, mul_assoc]
  rw [hcancel, hca (x i) (hnorm (b i)), hca w' hdR.le] at hest
  have hle : t ≤ ‖w'‖ := hbmin i b' hcos
  have hn := norm_le_norm_sub_add w' (x i - (s : E))
  have hre : w' - (x i - (s : E)) = -(x i - w' - (s : E)) := by abel
  rw [hre, norm_neg] at hn
  nlinarith

lemma oma262189_sigma {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [ConnectedSpace G] :
    SigmaCompactSpace G := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  let U := K ∪ K⁻¹
  have hU : IsCompact U := hK.union hK.inv
  have hi : ∀ x ∈ U, x⁻¹ ∈ U := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inr (by simpa using hx)
    · exact Or.inl (by simpa using hx)
  let V : Subgroup G := Subgroup.closure U
  have hV : (V : Set G) ∈ 𝓝 (1 : G) :=
    mem_of_superset hK1 (fun _ hx => Subgroup.subset_closure (Or.inl hx : _ ∈ U))
  have ho : IsOpen (V : Set G) := V.isOpen_of_mem_nhds hV
  have hc : IsClosed (V : Set G) := (⟨V, ho⟩ : OpenSubgroup G).isClosed
  have hv : (V : Set G) = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, V.one_mem⟩
  have hpowK (n : ℕ) : IsCompact (U ^ n) := by
    induction n with
    | zero => simpa [pow_zero] using (isCompact_singleton (x := (1 : G)))
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hU
  refine ⟨fun n => U ^ n, hpowK, ?_⟩
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ V := by
    change x ∈ (V : Set G)
    rw [hv]
    exact mem_univ x
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact mem_iUnion.mpr ⟨1, by simpa using hx⟩
  | one => exact mem_iUnion.mpr ⟨0, by simp⟩
  | mul x y hx hy hx' hy' =>
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx'
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy'
    refine mem_iUnion.mpr ⟨m + n, ?_⟩
    rw [pow_add]
    exact mem_mul.mpr ⟨x, hm, y, hn, rfl⟩
  | inv x hx hx' =>
    have hu : U⁻¹ = U := by
      ext y
      exact ⟨fun hy => by simpa using hi _ hy, hi _⟩
    have hpow (m : ℕ) : (U ^ m)⁻¹ = U ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hmul : (U ^ m * U)⁻¹ = U⁻¹ * (U ^ m)⁻¹ := by
          ext z
          change z⁻¹ ∈ U ^ m * U ↔ z ∈ U⁻¹ * (U ^ m)⁻¹
          constructor
          · rintro ⟨a, ha, b, hb, hab⟩
            refine ⟨b⁻¹, by simpa using hb, a⁻¹, by simpa using ha, ?_⟩
            change a * b = z⁻¹ at hab
            change b⁻¹ * a⁻¹ = z
            rw [← mul_inv_rev, hab, inv_inv]
          · rintro ⟨b, hb, a, ha, hba⟩
            refine ⟨a⁻¹, ha, b⁻¹, hb, ?_⟩
            change b * a = z at hba
            change a⁻¹ * b⁻¹ = z⁻¹
            rw [← mul_inv_rev, hba]
        calc
          (U ^ (m + 1))⁻¹ = (U ^ m * U)⁻¹ := by rw [pow_succ]
          _ = U⁻¹ * (U ^ m)⁻¹ := hmul
          _ = U * U ^ m := by rw [hu, ih]
          _ = U ^ (m + 1) := (pow_succ' U m).symm
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx'
    refine mem_iUnion.mpr ⟨m, ?_⟩
    rw [← hpow m]
    simpa using hm

lemma oma262189_count {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hopen : IsOpen (connectedComponent (1 : H))) :
    Countable (ConnectedComponents H) := by
  letI : SigmaCompactSpace H := hH.sigmaCompactSpace
  have hop (x : H) : IsOpen (connectedComponent x) := by
    let e : H ≃ₜ H := Homeomorph.mulLeft x
    have he := e.isOpenMap _ hopen
    have heq : e '' connectedComponent (1 : H) = connectedComponent (e 1) := by
      simpa only [connectedComponentIn_univ, image_univ_of_surjective e.surjective] using
        e.image_connectedComponentIn (mem_univ (1 : H))
    rwa [heq, show e 1 = x from mul_one x] at he
  obtain ⟨S, hSc, hcover⟩ := countable_cover_nhds_of_sigmaCompact
    (fun x : H => (hop x).mem_nhds mem_connectedComponent)
  letI : Countable S := hSc.to_subtype
  let f : S → ConnectedComponents H := fun x => ConnectedComponents.mk x.1
  suffices Function.Surjective f from this.countable
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ x)
  exact ⟨⟨y, hy⟩, (ConnectedComponents.coe_eq_coe'.mpr hxy).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_262189.main := by
  intro n G _ _ _ _ _ H hH
  letI := topologicalGroup_of_lieGroup (𝓡 n) ∞ (G := G)
  letI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) G
  letI := oma262189_sigma (G := G)
  exact oma262189_count H hH (oma262189_open n G H hH)
