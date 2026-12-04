import OMAStatements.S_mo_214596

open OMA.S_mo_214596
open Filter Topology

lemma OMA.mo214596_tendsto_eval {α : Type*} [TopologicalSpace α]
    {K : Set α} {F : ℕ → α → ℝ} {f : α → ℝ}
    {φ : ℕ → ℕ} {u : ℕ → α} {a : α}
    (hF : TendstoUniformlyOn F f atTop K) (hf : ContinuousOn f K)
    (ha : a ∈ K) (hφ : Tendsto φ atTop atTop)
    (hu : Tendsto u atTop (𝓝[K] a)) :
    Tendsto (fun k => F (φ k) (u k)) atTop (𝓝 (f a)) := by
  have hfa : Tendsto f (𝓝[K] a) (𝓝 (f a)) := hf a ha
  have hfu : Tendsto (fun k => f (u k)) atTop (𝓝 (f a)) := hfa.comp hu
  have huK : ∀ᶠ k in atTop, u k ∈ K := (tendsto_nhdsWithin_iff.mp hu).2
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have happrox : ∀ᶠ k in atTop, ∀ z ∈ K, dist (f z) (F (φ k) z) < ε / 2 :=
    hφ.eventually (Metric.tendstoUniformlyOn_iff.mp hF (ε / 2) hhalf)
  have hclose := Metric.tendsto_nhds.mp hfu (ε / 2) hhalf
  filter_upwards [happrox, hclose, huK] with k hk hkc hkK
  have herr : dist (F (φ k) (u k)) (f (u k)) < ε / 2 := by
    rw [dist_comm]
    exact hk (u k) hkK
  calc
    dist (F (φ k) (u k)) (f a) ≤
        dist (F (φ k) (u k)) (f (u k)) + dist (f (u k)) (f a) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add herr hkc
    _ = ε := by ring

theorem OMA.solution : type_of% @OMA.S_mo_214596.main := by
  intro n m K H G Hn Gn x xlim hK hKconv hHc hHconv hGc hGconv
    hSlater hHn hGn hfeas hmin hcluster
  obtain ⟨φ, hφmono, hlim⟩ := hcluster
  have hφ : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have hmem (N : ℕ) (w : E n) :
      w ∈ FeasN Gn K N ↔ w ∈ K ∧ ∀ i, Gn N i w ≤ 0 := by
    simp only [FeasN, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
  have hsubK : ∀ᶠ k in atTop, (x ∘ φ) k ∈ K :=
    Eventually.of_forall fun k => ((hmem (φ k) (x (φ k))).1 (hfeas (φ k))).1
  have hxlim : xlim ∈ K := hK.isClosed.mem_of_tendsto hlim hsubK
  have hlimK : Tendsto (x ∘ φ) atTop (𝓝[K] xlim) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, hsubK⟩
  have hxlimG : ∀ i, G i xlim ≤ 0 := by
    intro i
    have hi : Tendsto (fun k => Gn (φ k) i (x (φ k))) atTop (𝓝 (G i xlim)) :=
      OMA.mo214596_tendsto_eval (hGn i) (hGc i) hxlim hφ hlimK
    exact le_of_tendsto' hi fun k => ((hmem (φ k) (x (φ k))).1 (hfeas (φ k))).2 i
  have hHlim : Tendsto (fun k => Hn (φ k) (x (φ k))) atTop (𝓝 (H xlim)) :=
    OMA.mo214596_tendsto_eval hHn hHc hxlim hφ hlimK
  have hStrict (w : E n) (hw : w ∈ K) (hwG : ∀ i, G i w < 0) : H xlim ≤ H w := by
    have hwEst : ∀ᶠ k in atTop, ∀ i, Gn (φ k) i w ≤ 0 := by
      refine Filter.eventually_all.2 ?_
      intro i
      have hi : Tendsto (fun k => Gn (φ k) i w) atTop (𝓝 (G i w)) :=
        ((hGn i).tendsto_at hw).comp hφ
      have hiNeg : ∀ᶠ k in atTop, Gn (φ k) i w < 0 :=
        hi.eventually (show ∀ᶠ r in 𝓝 (G i w), r < 0 from Iio_mem_nhds (hwG i))
      exact hiNeg.mono fun _ hk => hk.le
    have hwLim : Tendsto (fun k => Hn (φ k) w) atTop (𝓝 (H w)) :=
      (hHn.tendsto_at hw).comp hφ
    refine le_of_tendsto_of_tendsto hHlim hwLim ?_
    filter_upwards [hwEst] with k hk
    exact hmin (φ k) w ((hmem (φ k) w).2 ⟨hw, hk⟩)
  obtain ⟨y, hy, hyG⟩ := hSlater
  refine ⟨hxlim, hxlimG, ?_⟩
  intro z hz hzG
  let L : ℝ → ℝ := fun t => (1 - t) * H z + t * H y
  have hL : Continuous L := by
    dsimp only [L]
    fun_prop
  have hLlim : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (H z)) := by
    have hL0 : ContinuousWithinAt L (Set.Ioi (0 : ℝ)) 0 := hL.continuousWithinAt
    have hL0' : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (L 0)) := hL0
    simpa [L] using hL0'
  refine ge_of_tendsto hLlim ?_
  have hinterval : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  filter_upwards [hinterval] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hab : 1 - t + t = 1 := sub_add_cancel 1 t
  let w : E n := (1 - t) • z + t • y
  have hw : w ∈ K := hKconv hz hy ha ht0.le hab
  have hwG : ∀ i, G i w < 0 := by
    intro i
    have hi : G i w ≤ (1 - t) * G i z + t * G i y := by
      simpa only [w, smul_eq_mul] using (hGconv i).2 hz hy ha ht0.le hab
    have hneg : (1 - t) * G i z + t * G i y < 0 := by
      simpa only [add_zero] using
        add_lt_add_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha (hzG i))
          (mul_neg_of_pos_of_neg ht0 (hyG i))
    exact hi.trans_lt hneg
  have hwH : H w ≤ L t := by
    simpa only [w, L, smul_eq_mul] using hHconv.2 hz hy ha ht0.le hab
  exact (hStrict w hw hwG).trans hwH
