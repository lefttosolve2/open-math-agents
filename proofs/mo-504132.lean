import OMAStatements.S_mo_504132

open Set Filter Metric
open scoped Topology ENNReal

private lemma infEDist_closure_eq {Y : Type*} [PseudoEMetricSpace Y] (y : Y) (T : Set Y) :
    infEDist y (closure T) = infEDist y T := by
  refine le_antisymm (le_infEDist.mpr fun z hz => infEDist_le_edist_of_mem (subset_closure hz)) ?_
  rw [le_infEDist]
  intro z hz
  have hcont : Continuous (fun w : Y => edist y w) := continuous_const.edist continuous_id
  have hcl : closure T ⊆ {w : Y | infEDist y T ≤ edist y w} :=
    (isClosed_le continuous_const hcont).closure_subset_iff.mpr fun w hw => infEDist_le_edist_of_mem hw
  exact hcl hz

private lemma infEDist_pos_of_isClosed_notMem {X : Type*} [MetricSpace X]
    {S : Set X} (hS : IsClosed S) {x : X} (hx : x ∉ S) : 0 < infEDist x S := by
  rw [pos_iff_ne_zero]
  intro h0
  have hmem : x ∈ closure S := by
    rw [EMetric.mem_closure_iff]
    intro ε hε
    rcases infEDist_lt_iff.mp (h0 ▸ hε) with ⟨y, hyS, hxy⟩
    exact ⟨y, hyS, by simpa [edist_comm] using hxy⟩
  rw [hS.closure_eq] at hmem
  exact hx hmem

private lemma half_min_lt {a : ℝ≥0∞} (ha : 0 < a) :
    0 < min (1 : ℝ≥0∞) (a / 2) ∧ min (1 : ℝ≥0∞) (a / 2) < a := by
  by_cases htop : a = ⊤
  · subst htop; simp
  · have hpos2 : 0 < a / 2 := ENNReal.div_pos ha.ne' (by norm_num)
    have hlt : a / 2 < a := ENNReal.half_lt_self ha.ne' htop
    exact ⟨lt_min zero_lt_one hpos2, (min_le_right _ _).trans_lt hlt⟩

private lemma part1_proof :
    ∀ (X Y ι : Type*) [MetricSpace X] [MetricSpace Y] (l : Filter ι)
      (A : ι → Set X) (S : Set X) (f : X → Y),
      IsClosed S → Continuous f →
      (∀ (z : Y) (r : ℝ≥0∞), r ≠ ∞ → IsCompact (f ⁻¹' Metric.closedEBall z r)) →
      (∀ x : X, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S))) →
      ∀ y : Y, Tendsto (fun i => infEDist y (closure (f '' A i))) l
        (𝓝 (infEDist y (closure (f '' S)))) := by
  intro X Y ι _ _ l A S f hS hf hcomp hconv y
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases exists_between hr with ⟨r', hrr', hr'd⟩
    have hr'top : r' ≠ ⊤ := hr'd.ne_top
    let K : Set X := f ⁻¹' Metric.closedEBall y r'
    have hKcomp : IsCompact K := hcomp y r' hr'top
    have hKS : ∀ x ∈ K, 0 < infEDist x S := by
      intro x hx
      refine infEDist_pos_of_isClosed_notMem hS fun hxS => ?_
      have h1 : infEDist y (closure (f '' S)) ≤ edist y (f x) :=
        infEDist_le_edist_of_mem (subset_closure ⟨x, hxS, rfl⟩)
      have h2 : edist y (f x) ≤ r' := by
        simpa [K, Metric.mem_closedEBall, edist_comm] using hx
      exact absurd (h1.trans h2) hr'd.not_ge
    let η : X → ℝ≥0∞ := fun x => min 1 (infEDist x S / 2)
    have hcov : K ⊆ ⋃ x ∈ K, Metric.eball x (η x) := fun x hx =>
      Set.mem_biUnion hx (Metric.mem_eball_self (half_min_lt (hKS x hx)).1)
    rcases hKcomp.elim_finite_subcover_image (fun x _ => Metric.isOpen_eball) hcov with
      ⟨t, htK, htfin, htsub⟩
    have hev : ∀ᶠ i in l, ∀ x ∈ t, η x < infEDist x (A i) := by
      refine htfin.eventually_all.mpr fun x hx => ?_
      have hxK : x ∈ K := htK hx
      have hlt : η x < infEDist x S := (half_min_lt (hKS x hxK)).2
      exact (tendsto_order.mp (hconv x)).1 (η x) hlt
    refine hev.mono fun i hi => ?_
    by_contra hnot
    have hle : infEDist y (closure (f '' A i)) ≤ r := not_lt.mp hnot
    rw [infEDist_closure_eq] at hle
    have hlt_r' : infEDist y (f '' A i) < r' := hle.trans_lt hrr'
    rcases infEDist_lt_iff.mp hlt_r' with ⟨z, ⟨a, haA, rfl⟩, hza⟩
    have haK : a ∈ K := by
      simpa [K, Metric.mem_closedEBall, edist_comm] using hza.le
    rcases Set.mem_iUnion₂.mp (htsub haK) with ⟨x, hxt, hax⟩
    have hax' : edist x a < η x := by
      simpa [Metric.mem_eball, edist_comm] using hax
    have hcontra : infEDist x (A i) < η x := (infEDist_le_edist_of_mem haA).trans_lt hax'
    exact absurd hcontra (not_lt_of_gt (hi x hxt))
  · intro b hb
    rw [infEDist_closure_eq] at hb
    rcases infEDist_lt_iff.mp hb with ⟨z, ⟨s, hsS, rfl⟩, hzb⟩
    have hcont : ContinuousAt (fun x : X => edist y (f x)) s :=
      (continuous_const.edist hf).continuousAt
    have hopen : {x : X | edist y (f x) < b} ∈ 𝓝 s :=
      hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hzb)
    rcases EMetric.mem_nhds_iff.mp hopen with ⟨δ, hδpos, hδsub⟩
    have hs0 : infEDist s S = 0 := infEDist_zero_of_mem hsS
    have hev : ∀ᶠ i in l, infEDist s (A i) < δ :=
      (tendsto_order.mp (hconv s)).2 δ (hs0 ▸ hδpos)
    refine hev.mono fun i hi => ?_
    rcases infEDist_lt_iff.mp hi with ⟨a, haA, hsa⟩
    have hfa : edist y (f a) < b := hδsub (by simpa [Metric.mem_eball, edist_comm] using hsa)
    rw [infEDist_closure_eq]
    exact (infEDist_le_edist_of_mem (Set.mem_image_of_mem f haA)).trans_lt hfa

theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  refine ⟨part1_proof, ?_⟩
  let f : ℝ → ℝ := fun x => max 0 (1 - |x|)
  let A : ℕ → Set ℝ := fun n => {0} ∪ {(n + 1 : ℝ)}
  let S : Set ℝ := {0}
  refine ⟨f, A, S, ?_, ?_, isClosed_singleton, ?_, ?_⟩
  · exact continuous_const.max (continuous_const.sub continuous_abs)
  · intro n
    exact isClosed_singleton.union isClosed_singleton
  · intro x
    have hev : ∀ᶠ n : ℕ in atTop, infEDist x (A n) = infEDist x S := by
      rcases exists_nat_gt (2 * |x|) with ⟨N, hN⟩
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hle : edist x 0 ≤ edist x (n + 1 : ℝ) := by
        rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
        have hn' : 2 * |x| < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have h1 : dist x 0 = |x| := by simp
        have h2 : (n : ℝ) + 1 - |x| ≤ dist x ((n : ℝ) + 1) := by
          rw [Real.dist_eq, abs_sub_comm]
          have : (n : ℝ) + 1 - |x| ≤ (n : ℝ) + 1 - x := by linarith [le_abs_self x]
          exact this.trans (le_abs_self _)
        linarith
      refine le_antisymm ?_ (le_infEDist.mpr fun z hz => ?_)
      · have h0mem : (0 : ℝ) ∈ A n := Or.inl rfl
        exact (infEDist_le_edist_of_mem h0mem).trans_eq (by simp [S, infEDist_singleton])
      · rcases hz with rfl | rfl
        · exact infEDist_le_edist_of_mem (Set.mem_singleton (0 : ℝ))
        · exact (infEDist_le_edist_of_mem (Set.mem_singleton (0 : ℝ))).trans hle
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  · intro hbad
    have h0 : Tendsto (fun n : ℕ => infEDist (0 : ℝ) (closure (f '' A n))) atTop
        (𝓝 (infEDist (0 : ℝ) (closure (f '' S)))) := hbad 0
    have hlhs : ∀ n : ℕ, infEDist (0 : ℝ) (closure (f '' A n)) = 0 := by
      intro n
      have hfn : f (n + 1 : ℝ) = 0 := by
        have habs : |(n + 1 : ℝ)| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
        have hle : 1 - |(n + 1 : ℝ)| ≤ 0 := by rw [habs]; linarith
        exact max_eq_left hle
      have hmem : (0 : ℝ) ∈ closure (f '' A n) := by
        apply subset_closure
        refine ⟨(n + 1 : ℝ), ?_, hfn⟩
        exact Or.inr rfl
      exact infEDist_zero_of_mem hmem
    have hrhs : infEDist (0 : ℝ) (closure (f '' S)) = 1 := by
      have hfS : f '' S = {1} := by
        ext y
        simp [S, f]
      rw [hfS, isClosed_singleton.closure_eq, infEDist_singleton]
      simp [edist_dist]
    simp_rw [hlhs] at h0
    rw [hrhs] at h0
    have h01 : (0 : ℝ≥0∞) = 1 :=
      tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) h0
    exact zero_ne_one h01
