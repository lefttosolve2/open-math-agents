import OMAStatements.S_mo_504132
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set Metric
open scoped Topology ENNReal

private theorem eventually_avoids_compact {X ι : Type*} [MetricSpace X]
    {l : Filter ι} {A : ι → Set X} {S K : Set X}
    (hS : IsClosed S) (hK : IsCompact K) (hKS : ∀ x ∈ K, x ∉ S)
    (hA : ∀ x, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S))) :
    ∀ᶠ i in l, ∀ x ∈ K, x ∉ A i := by
  classical
  have hpos (x : K) : 0 < infEDist (x : X) S := by
    apply infEDist_pos_iff_notMem_closure.mpr
    rw [hS.closure_eq]
    exact hKS x x.property
  choose r hrpos hrlt using fun x : K => exists_between (hpos x)
  let U (x : K) := eball (x : X) (r x)
  have hcover : K ⊆ ⋃ x, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_eball_self (hrpos ⟨x, hx⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun _ => isOpen_eball) hcover
  have hfar : ∀ᶠ i in l, ∀ x ∈ F, r x < infEDist (x : X) (A i) :=
    (eventually_all_finset F).mpr (fun x _ => (hA x).eventually (lt_mem_nhds (hrlt x)))
  filter_upwards [hfar] with i hi x hx hxi
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hcF, hxc⟩ := mem_iUnion.mp hc
  have hdist : edist x (c : X) < r c := hxc
  rw [edist_comm] at hdist
  exact (not_lt_of_ge (infEDist_le_edist_of_mem hxi)) (hdist.trans (hi c hcF))

private theorem pushforward_tendsto {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {l : Filter ι} {A : ι → Set X} {S : Set X} {f : X → Y}
    (hS : IsClosed S) (hf : Continuous f)
    (hcompact : ∀ (z : Y) (r : ℝ≥0∞), r ≠ ∞ →
      IsCompact (f ⁻¹' Metric.closedEBall z r))
    (hA : ∀ x, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S)))
    (y : Y) :
    Tendsto (fun i => infEDist y (closure (f '' A i))) l
      (𝓝 (infEDist y (closure (f '' S)))) := by
  simp only [infEDist_closure]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r, har, hr⟩ := exists_between ha
    let K := f ⁻¹' Metric.closedEBall y r
    have hK : IsCompact K := hcompact y r (ne_top_of_lt hr)
    have hKS : ∀ x ∈ K, x ∉ S := by
      intro x hx hxs
      have hd : edist y (f x) ≤ r := Metric.mem_closedEBall'.mp hx
      have hle : infEDist y (f '' S) ≤ edist y (f x) :=
        infEDist_le_edist_of_mem (mem_image_of_mem f hxs)
      exact (not_lt_of_ge (hle.trans hd)) hr
    filter_upwards [eventually_avoids_compact hS hK hKS hA] with i hi
    refine har.trans_le (le_infEDist.mpr ?_)
    rintro _ ⟨x, hxi, rfl⟩
    exact (lt_of_not_ge (fun h => hi x (Metric.mem_closedEBall'.mpr h) hxi)).le
  · intro b hb
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := infEDist_lt_iff.mp hb
    have hpre : f ⁻¹' eball y b ∈ 𝓝 x :=
      (isOpen_eball.preimage hf).mem_nhds (by
        change edist (f x) y < b
        rwa [edist_comm])
    obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.mp hpre
    have hx0 := infEDist_zero_of_mem hx
    have hev : ∀ᶠ i in l, infEDist x (A i) < ε :=
      (hA x).eventually (gt_mem_nhds (by rwa [hx0]))
    filter_upwards [hev] with i hi
    obtain ⟨z, hz, hdist⟩ := infEDist_lt_iff.mp hi
    have hzball : z ∈ eball x ε := by
      change edist z x < ε
      rwa [edist_comm]
    have hfz : edist (f z) y < b := hsub hzball
    exact infEDist_lt_iff.mpr ⟨f z, mem_image_of_mem f hz, by rwa [edist_comm]⟩

private theorem escaping_point :
    ∃ (f : ℝ → ℝ) (A : ℕ → Set ℝ) (S : Set ℝ),
      Continuous f ∧ (∀ n, IsClosed (A n)) ∧ IsClosed S ∧
      (∀ x : ℝ, Tendsto (fun n => infEDist x (A n)) atTop (𝓝 (infEDist x S))) ∧
      ¬ ∀ y : ℝ, Tendsto (fun n => infEDist y (closure (f '' A n))) atTop
        (𝓝 (infEDist y (closure (f '' S)))) := by
  let f (x : ℝ) := max (1 - x) 0
  let A (n : ℕ) : Set ℝ := {0} ∪ {(n : ℝ) + 1}
  have hf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
  refine ⟨f, A, {0}, hf, fun n => isClosed_singleton.union isClosed_singleton,
    isClosed_singleton, ?_, ?_⟩
  · intro x
    apply tendsto_const_nhds.congr'
    have hlarge : ∀ᶠ n : ℕ in atTop, x + |x| ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (x + |x|)
    filter_upwards [hlarge] with n hn
    simp only [A, infEDist_union, infEDist_singleton]
    symm
    apply inf_eq_left.mpr
    have hsign : x - ((n : ℝ) + 1) ≤ 0 := by
      have := abs_nonneg x
      linarith
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonpos hsign]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro h
    have hz (n : ℕ) : f ((n : ℝ) + 1) = 0 := by
      apply max_eq_right
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hzero (n : ℕ) : infEDist (0 : ℝ) (closure (f '' A n)) = 0 := by
      have hm : (0 : ℝ) ∈ closure (f '' A n) :=
        subset_closure ⟨(n : ℝ) + 1, Or.inr (mem_singleton _), hz n⟩
      exact infEDist_zero_of_mem hm
    have hlimit : infEDist (0 : ℝ) (closure (f '' ({0} : Set ℝ))) = 1 := by
      rw [infEDist_closure, image_singleton, infEDist_singleton]
      norm_num [f, edist_dist, Real.dist_eq]
    have hh := h 0
    simp only [hzero, hlimit] at hh
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hh)

theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  refine ⟨?_, escaping_point⟩
  intro X Y ι _ _ l A S f hS hf hcompact hA y
  exact pushforward_tendsto hS hf hcompact hA y
