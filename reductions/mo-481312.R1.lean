import OMAStatements.S_mo_481312

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

namespace OMA.R_mo_481312_R1

open MeasureTheory Filter Topology OMA.S_mo_481312

/-- The explicit sequence `m* = lim M_n` (blocks `P_0 = 00, Q_0 = 11, M_0 = 01`,
`P_(n+1) = P_n M_n Q_n P_n^(s_n)`, `Q_(n+1) = Q_n M_n P_n Q_n^(s_n)`,
`M_(n+1) = M_n (P_n Q_n)^((n+1) s_n)`, `s_n = 2^n |M_n|`) is uniformly recurrent and not
eventually periodic. -/
def H1 : Prop :=
  ∀ m : ℕ → Bool, m = (fun i : ℕ => (Nat.rec (motive := fun _ => List Bool × List Bool × List Bool)
      ([false, false], [true, true], [false, true])
      (fun j t => (t.1 ++ t.2.2 ++ t.2.1 ++ (List.replicate (2 ^ j * t.2.2.length) t.1).flatten,
        t.2.1 ++ t.2.2 ++ t.1 ++ (List.replicate (2 ^ j * t.2.2.length) t.2.1).flatten,
        t.2.2 ++ (List.replicate ((j + 1) * (2 ^ j * t.2.2.length)) (t.1 ++ t.2.1)).flatten))
      (i + 1)).2.2.getD i false) →
    (∀ N : ℕ, ∃ L : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j ≤ i + L ∧ ∀ k < N, m (j + k) = m k) ∧
    (∀ p q : ℕ, 0 < q → ∃ i, p ≤ i ∧ m (i + q) ≠ m i)

/-- Every finite word has a limiting frequency along `m*`. -/
def H2 : Prop :=
  ∀ m : ℕ → Bool, m = (fun i : ℕ => (Nat.rec (motive := fun _ => List Bool × List Bool × List Bool)
      ([false, false], [true, true], [false, true])
      (fun j t => (t.1 ++ t.2.2 ++ t.2.1 ++ (List.replicate (2 ^ j * t.2.2.length) t.1).flatten,
        t.2.1 ++ t.2.2 ++ t.1 ++ (List.replicate (2 ^ j * t.2.2.length) t.2.1).flatten,
        t.2.2 ++ (List.replicate ((j + 1) * (2 ^ j * t.2.2.length)) (t.1 ++ t.2.1)).flatten))
      (i + 1)).2.2.getD i false) →
    ∀ (N : ℕ) (w : ℕ → Bool), ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun i => ∀ k < N, m (i + k) = w k).card : ℝ) / n) atTop (𝓝 c)

/-- Rigidity: a point of the orbit closure of `m*` whose frequency of the symbol `true`
asymptotically agrees with that of `m*` has a tail equal to a tail of `m*`. -/
def H3 : Prop :=
  ∀ m : ℕ → Bool, m = (fun i : ℕ => (Nat.rec (motive := fun _ => List Bool × List Bool × List Bool)
      ([false, false], [true, true], [false, true])
      (fun j t => (t.1 ++ t.2.2 ++ t.2.1 ++ (List.replicate (2 ^ j * t.2.2.length) t.1).flatten,
        t.2.1 ++ t.2.2 ++ t.1 ++ (List.replicate (2 ^ j * t.2.2.length) t.2.1).flatten,
        t.2.2 ++ (List.replicate ((j + 1) * (2 ^ j * t.2.2.length)) (t.1 ++ t.2.1)).flatten))
      (i + 1)).2.2.getD i false) →
    ∀ y ∈ closure (Set.range fun n : ℕ => fun i : ℕ => m (i + n)),
      Tendsto (fun n : ℕ => ((((Finset.range n).filter fun i => y i = true).card : ℝ) -
        ((Finset.range n).filter fun i => m i = true).card) / n) atTop (𝓝 0) →
      ∃ e p : ℕ, ∀ i, y (i + e) = m (i + p)

/-- genericity is shift invariant -/
theorem gen_iff_T {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (x : X) :
    T x ∈ genericPoints T μ ↔ x ∈ genericPoints T μ := by
  have key : ∀ f : C(X, ℝ), Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => f y) N (T x)
      - birkhoffAverage ℝ T (fun y => f y) N x) atTop (𝓝 0) := by
    intro f
    apply tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ
    obtain ⟨C, hC⟩ := (isCompact_range f.continuous).isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0:ℝ)) (r := C)).subset ?_
    rintro _ ⟨n, rfl⟩
    exact hC ⟨_, rfl⟩
  constructor
  · intro h f
    have := (h f).sub (key f)
    simpa using this
  · intro h f
    have := (h f).add (key f)
    simpa using this

theorem integral_empirical {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (T : X → X) (x0 : X) (n : ℕ) (f : C(X, ℝ)) :
    ∫ y, f y ∂(((n + 1 : ENNReal)⁻¹) • ∑ i ∈ Finset.range (n + 1), Measure.dirac (T^[i] x0))
      = birkhoffAverage ℝ T (fun y => f y) (n + 1) x0 := by
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv]
    norm_cast
  · intro i _
    exact (BoundedContinuousFunction.mkOfCompact f).integrable _

theorem exists_measure {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (T : X → X) (hT : Continuous T) (x0 : X)
    (hconv : ∀ f : C(X, ℝ), ∃ L, Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => f y) N x0)
      atTop (𝓝 L)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.map T = μ ∧ x0 ∈ genericPoints T μ := by
  have hprob : ∀ n : ℕ, IsProbabilityMeasure
      (((n + 1 : ENNReal)⁻¹) • ∑ i ∈ Finset.range (n + 1), Measure.dirac (T^[i] x0)) := by
    intro n
    constructor
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
    push_cast
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  let ν : ℕ → ProbabilityMeasure X := fun n => ⟨_, hprob n⟩
  obtain ⟨μ0, hμ0⟩ := exists_clusterPt_of_compactSpace (Filter.map ν atTop)
  -- key: for every f, the limit equals the integral
  have hlim : ∀ f : C(X, ℝ), Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => f y) N x0)
      atTop (𝓝 (∫ y, f y ∂(μ0 : Measure X))) := by
    intro f
    obtain ⟨L, hL⟩ := hconv f
    let F := BoundedContinuousFunction.mkOfCompact f
    have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
    have h1 : Tendsto (fun ρ : ProbabilityMeasure X => ∫ y, F y ∂(ρ : Measure X))
        (Filter.map ν atTop) (𝓝 L) := by
      rw [tendsto_map'_iff]
      have : (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) (n + 1) x0) =
          ((fun ρ : ProbabilityMeasure X => ∫ y, F y ∂(ρ : Measure X)) ∘ ν) := by
        funext n
        simp only [Function.comp, ν, ProbabilityMeasure.coe_mk]
        rw [← integral_empirical T x0 n f]
        rfl
      rw [← this]
      exact (tendsto_add_atTop_iff_nat 1).2 hL
    have h2 := hμ0.map hcont.continuousAt h1
    have h3 : L = ∫ y, f y ∂(μ0 : Measure X) :=
      (eq_of_nhds_neBot (ClusterPt.neBot (h2.mono le_rfl))).symm
    rw [← h3]; exact hL
  refine ⟨μ0, inferInstance, ?_, hlim⟩
  -- invariance
  have hgen : x0 ∈ genericPoints T (μ0 : Measure X) := hlim
  have hgen' : T x0 ∈ genericPoints T (μ0 : Measure X) := (gen_iff_T T _ x0).2 hgen
  haveI : IsFiniteMeasure ((μ0 : Measure X).map T) := inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hT.aemeasurable g.continuous.aestronglyMeasurable]
  let gT : C(X, ℝ) := ⟨fun y => g (T y), g.continuous.comp hT⟩
  let g' : C(X, ℝ) := ⟨fun y => g y, g.continuous⟩
  have e1 := hlim gT
  have e2 := hgen' g'
  have : (fun N : ℕ => birkhoffAverage ℝ T (fun y => gT y) N x0) =
      (fun N : ℕ => birkhoffAverage ℝ T (fun y => g' y) N (T x0)) := by
    funext N
    simp only [birkhoffAverage, birkhoffSum, gT, g', ContinuousMap.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [this] at e1
  exact tendsto_nhds_unique e1 e2

theorem dense_of_inv {X : Type*} [TopologicalSpace X] (T : X → X) (hT : Continuous T)
    (hmin : IsMinimalSystem T) (S : Set X) (hne : S.Nonempty) (hS : ∀ x ∈ S, T x ∈ S) :
    Dense S := by
  have h := hmin (closure S) isClosed_closure (hne.mono subset_closure) ?_
  · exact dense_iff_closure_eq.mpr h
  · refine (image_closure_subset_closure_image hT).trans (closure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hS x hx

theorem fsigma_not_gdelta {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] (T : X → X) (hT : Continuous T) (hmin : IsMinimalSystem T)
    (μ : Measure X) (hc : (genericPoints T μ).Countable) (hne : (genericPoints T μ).Nonempty)
    (hnu : genericPoints T μ ≠ Set.univ) :
    IsFSigma (genericPoints T μ) ∧ ¬ IsGδ (genericPoints T μ) := by
  constructor
  · obtain ⟨g, hg⟩ := hc.exists_eq_range hne
    refine ⟨fun n => {g n}, fun n => isClosed_singleton, ?_⟩
    rw [hg]
    ext y
    simp [eq_comm]
  · intro hG
    have hd1 : Dense (genericPoints T μ) :=
      dense_of_inv T hT hmin _ hne (fun x hx => (gen_iff_T T μ x).2 hx)
    have hne2 : (genericPoints T μ)ᶜ.Nonempty := by
      by_contra h
      apply hnu
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      exact h
    have hd2 : Dense (genericPoints T μ)ᶜ :=
      dense_of_inv T hT hmin _ hne2 (fun x hx h => hx ((gen_iff_T T μ x).1 h))
    have := Dense.inter_of_Gδ hG hc.isGδ_compl hd1 hd2
    rw [Set.inter_compl_self] at this
    obtain ⟨x, -⟩ := hne
    have hx := this x
    rw [closure_empty] at hx
    exact hx

theorem iter_val (S : Set (ℕ → Bool)) (T : S → S) (hT : ∀ y, (T y).1 = fun i => y.1 (i + 1))
    (y : S) (n : ℕ) : (T^[n] y).1 = fun i => y.1 (i + n) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, hT]
    funext i
    simp only
    congr 1

theorem cyl_nhds (S : Set (ℕ → Bool)) (y : S) (V : Set S) (hV : V ∈ 𝓝 y) :
    ∃ n : ℕ, ∀ z : S, (∀ k < n, z.1 k = y.1 k) → z ∈ V := by
  rw [mem_nhds_subtype] at hV
  obtain ⟨u, hu, hsub⟩ := hV
  obtain ⟨t, ⟨x, n, rfl⟩, hyt, htu⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).mem_nhds_iff.1 hu
  refine ⟨n, fun z hz => hsub (htu ?_)⟩
  rw [PiNat.mem_cylinder_iff] at hyt ⊢
  intro i hi
  rw [hz i hi, hyt i hi]

theorem mem_closure_of_cyl (A : Set (ℕ → Bool)) (x : ℕ → Bool)
    (h : ∀ n : ℕ, ∃ a ∈ A, ∀ k < n, a k = x k) : x ∈ closure A := by
  rw [(PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).mem_closure_iff]
  rintro o ⟨y, n, rfl⟩ hx
  obtain ⟨a, ha, hak⟩ := h n
  refine ⟨a, ?_, ha⟩
  rw [PiNat.mem_cylinder_iff] at hx ⊢
  intro i hi
  rw [hak i hi, hx i hi]

theorem exists_of_mem_closure (A : Set (ℕ → Bool)) (x : ℕ → Bool) (hx : x ∈ closure A)
    (n : ℕ) : ∃ a ∈ A, ∀ k < n, a k = x k := by
  have := mem_closure_iff_nhds.1 hx (PiNat.cylinder x n)
    ((PiNat.isOpen_cylinder _ x n).mem_nhds (PiNat.self_mem_cylinder x n))
  obtain ⟨a, ha1, ha2⟩ := this
  exact ⟨a, ha2, PiNat.mem_cylinder_iff.1 ha1⟩

theorem unif_cyl (S : Set (ℕ → Bool)) [CompactSpace S] (f : C(S, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ y z : S, (∀ k < N, y.1 k = z.1 k) → |f y - f z| < ε := by
  have h1 : ∀ y : S, ∃ n : ℕ, ∀ z : S, (∀ k < n, z.1 k = y.1 k) → |f z - f y| < ε / 2 := by
    intro y
    have : f ⁻¹' Metric.ball (f y) (ε / 2) ∈ 𝓝 y :=
      f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith))
    obtain ⟨n, hn⟩ := cyl_nhds S y _ this
    exact ⟨n, fun z hz => by simpa [Real.dist_eq] using hn z hz⟩
  choose n hn using h1
  let U : S → Set S := fun y => Subtype.val ⁻¹' PiNat.cylinder y.1 (n y)
  have hUo : ∀ y, IsOpen (U y) := fun y =>
    (PiNat.isOpen_cylinder _ y.1 (n y)).preimage continuous_subtype_val
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => Set.mem_iUnion.2 ⟨y, PiNat.self_mem_cylinder _ _⟩)
  refine ⟨t.sup n, fun y z hyz => ?_⟩
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  have hyi' : ∀ k < n i, y.1 k = i.1 k := PiNat.mem_cylinder_iff.1 hyi
  have hle : n i ≤ t.sup n := Finset.le_sup hi
  have a1 := hn i y hyi'
  have a2 := hn i z (fun k hk => by rw [← hyz k (by omega)]; exact hyi' k hk)
  calc |f y - f z| = |(f y - f i) - (f z - f i)| := by ring_nf
    _ ≤ |f y - f i| + |f z - f i| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add a1 a2
    _ = ε := by ring


theorem avg_formula (S : Set (ℕ → Bool)) (T : S → S) (hT : ∀ y, (T y).1 = fun i => y.1 (i + 1))
    (x0 : S) (N : ℕ) (g : (Fin N → Bool) → ℝ) (n : ℕ) :
    (∑ w : Fin N → Bool, g w * ((((Finset.range n).filter fun i => ∀ k < N, x0.1 (i + k) =
        (fun k => if h : k < N then w ⟨k, h⟩ else false) k).card : ℝ) / n))
      = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (fun k : Fin N => (T^[i] x0).1 k) := by
  have e1 : ∀ i, g (fun k : Fin N => (T^[i] x0).1 k) =
      ∑ w : Fin N → Bool, if (fun k : Fin N => (T^[i] x0).1 k) = w then g w else 0 := by
    intro i
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfil : ((Finset.range n).filter fun i => (fun k : Fin N => (T^[i] x0).1 k) = w) =
      ((Finset.range n).filter fun i => ∀ k < N, x0.1 (i + k) =
        (fun k => if h : k < N then w ⟨k, h⟩ else false) k) := by
    apply Finset.filter_congr
    intro i _
    rw [iter_val S T hT]
    constructor
    · intro h k hk
      simp only [hk, dif_pos]
      rw [← h, add_comm]
    · intro h
      funext k
      have := h k.1 k.2
      simp only [k.2, dif_pos] at this
      simp only
      rw [add_comm, this]
  rw [hfil]
  ring

theorem avg_conv (S : Set (ℕ → Bool)) [CompactSpace S] (T : S → S)
    (hT : ∀ y, (T y).1 = fun i => y.1 (i + 1)) (x0 : S)
    (hF : ∀ (N : ℕ) (w : ℕ → Bool), ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun i => ∀ k < N, x0.1 (i + k) = w k).card : ℝ) / n) atTop (𝓝 c))
    (f : C(S, ℝ)) : ∃ L, Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) n x0) atTop (𝓝 L) := by
  classical
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := unif_cyl S f (ε / 4) (by linarith)
  let r : (Fin N → Bool) → S := fun w =>
    if h : ∃ z : S, ∀ k : Fin N, z.1 k = w k then h.choose else x0
  have hr : ∀ y : S, ∀ k < N, (r (fun k : Fin N => y.1 k)).1 k = y.1 k := by
    intro y k hk
    have h : ∃ z : S, ∀ k : Fin N, z.1 k = (fun k : Fin N => y.1 k) k := ⟨y, fun _ => rfl⟩
    simp only [r, dif_pos h]
    exact h.choose_spec ⟨k, hk⟩
  let W : (Fin N → Bool) → ℕ → Bool := fun w k => if h : k < N then w ⟨k, h⟩ else false
  choose c hc using fun w : Fin N → Bool => hF N (W w)
  let b : ℕ → ℝ := fun n => ∑ w : Fin N → Bool, f (r w) *
    ((((Finset.range n).filter fun i => ∀ k < N, x0.1 (i + k) = W w k).card : ℝ) / n)
  have hb : Tendsto b atTop (𝓝 (∑ w : Fin N → Bool, f (r w) * c w)) :=
    tendsto_finsetSum _ fun w _ => (hc w).const_mul _
  obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff'.1 hb.cauchySeq (ε / 2) (by linarith)
  have key : ∀ n, |birkhoffAverage ℝ T (fun y => f y) n x0 - b n| ≤ ε / 4 := by
    intro n
    have hbn : b n = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        f (r (fun k : Fin N => (T^[i] x0).1 k)) :=
      avg_formula S T hT x0 N (fun w => f (r w)) n
    rw [hbn]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp; linarith
    · have hle : |∑ i ∈ Finset.range n, (f (T^[i] x0) - f (r (fun k : Fin N => (T^[i] x0).1 k)))|
          ≤ n * (ε / 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ i ∈ Finset.range n,
            |f (T^[i] x0) - f (r (fun k : Fin N => (T^[i] x0).1 k))| ≤ ε / 4 := by
          intro i _
          exact (hN _ _ fun k hk => (hr _ k hk).symm).le
        refine (Finset.sum_le_sum this).trans ?_
        simp
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [abs_inv, abs_of_pos hnpos]
      calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
            (f (T^[i] x0) - f (r (fun k : Fin N => (T^[i] x0).1 k)))|
          ≤ (n : ℝ)⁻¹ * (n * (ε / 4)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ε / 4 := by field_simp
  refine ⟨N0, fun n hn => ?_⟩
  have h1 := key n
  have h2 := key N0
  have h3 := hN0 n hn
  rw [Real.dist_eq] at h3 ⊢
  calc |birkhoffAverage ℝ T (fun y => f y) n x0 - birkhoffAverage ℝ T (fun y => f y) N0 x0|
      = |(birkhoffAverage ℝ T (fun y => f y) n x0 - b n) + (b n - b N0)
          - (birkhoffAverage ℝ T (fun y => f y) N0 x0 - b N0)| := by ring_nf
    _ ≤ |birkhoffAverage ℝ T (fun y => f y) n x0 - b n| + |b n - b N0|
          + |birkhoffAverage ℝ T (fun y => f y) N0 x0 - b N0| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ < ε := by linarith

theorem reduction (m : ℕ → Bool)
    (hUR : ∀ N : ℕ, ∃ L : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j ≤ i + L ∧ ∀ k < N, m (j + k) = m k)
    (hNP : ∀ p q : ℕ, 0 < q → ∃ i, p ≤ i ∧ m (i + q) ≠ m i)
    (hF : ∀ (N : ℕ) (w : ℕ → Bool), ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun i => ∀ k < N, m (i + k) = w k).card : ℝ) / n) atTop (𝓝 c))
    (hR : ∀ y ∈ closure (Set.range fun n : ℕ => fun i : ℕ => m (i + n)),
      Tendsto (fun n : ℕ => ((((Finset.range n).filter fun i => y i = true).card : ℝ) -
        ((Finset.range n).filter fun i => m i = true).card) / n) atTop (𝓝 0) →
      ∃ e p : ℕ, ∀ i, y (i + e) = m (i + p)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (μ : Measure X), Continuous T ∧ IsMinimalSystem T ∧
        IsProbabilityMeasure μ ∧ μ.map T = μ ∧ IsFSigma (genericPoints T μ) ∧
          ¬ IsGδ (genericPoints T μ) := by
  classical
  set S := closure (Set.range fun n : ℕ => fun i : ℕ => m (i + n)) with hSdef
  have hmS : m ∈ S := subset_closure ⟨0, by funext i; simp⟩
  have hshS : ∀ y ∈ S, (fun i => y (i + 1)) ∈ S := by
    intro y hy
    have hc : Continuous (fun y : ℕ → Bool => fun i => y (i + 1)) :=
      continuous_pi fun i => continuous_apply _
    have := image_closure_subset_closure_image hc ⟨y, hy, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, by funext i; simp only; congr 1; omega⟩
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let T : S → S := fun y => ⟨fun i => y.1 (i + 1), hshS _ y.2⟩
  have hT : ∀ y, (T y).1 = fun i => y.1 (i + 1) := fun y => rfl
  have hTc : Continuous T := Continuous.subtype_mk
    ((continuous_pi fun i => continuous_apply _).comp continuous_subtype_val) _
  let x0 : S := ⟨m, hmS⟩
  have hdense : ∀ z : S, z ∈ closure (Set.range fun n => T^[n] x0) := by
    intro z
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    show z.1 ∈ closure _
    have : Subtype.val '' (Set.range fun n => T^[n] x0) =
        Set.range fun n : ℕ => fun i : ℕ => m (i + n) := by
      rw [← Set.range_comp]
      congr 1
      funext n
      exact iter_val S T hT x0 n
    rw [this]
    exact z.2
  have hAit : ∀ A : Set S, T '' A ⊆ A → ∀ n, ∀ a ∈ A, T^[n] a ∈ A := by
    intro A hTA n
    induction n with
    | zero => intro a ha; exact ha
    | succ n ih =>
      intro a ha
      rw [Function.iterate_succ_apply']
      exact hTA ⟨_, ih a ha, rfl⟩
  have hmin : IsMinimalSystem T := by
    intro A hA hAne hTA
    obtain ⟨y, hy⟩ := hAne
    have hx0 : x0 ∈ A := by
      rw [← hA.closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      apply mem_closure_of_cyl
      intro N
      obtain ⟨L, hL⟩ := hUR N
      obtain ⟨a, ⟨t, rfl⟩, ha⟩ := exists_of_mem_closure _ y.1 y.2 (L + N)
      obtain ⟨j, hj1, hj2, hj3⟩ := hL t
      refine ⟨(T^[j - t] y).1, ⟨_, hAit A hTA _ _ hy, rfl⟩, fun k hk => ?_⟩
      rw [iter_val S T hT]
      show y.1 (k + (j - t)) = m k
      have h1 : m (k + (j - t) + t) = y.1 (k + (j - t)) := ha (k + (j - t)) (by omega)
      rw [← h1, ← hj3 k hk]
      congr 1
      omega
    apply Set.eq_univ_of_forall
    intro z
    rw [← hA.closure_eq]
    exact closure_mono (by rintro _ ⟨n, rfl⟩; exact hAit A hTA n x0 hx0) (hdense z)
  letI : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  letI : MeasurableSpace S := borel S
  haveI : BorelSpace S := ⟨rfl⟩
  obtain ⟨μ, hμp, hμinv, hx0gen⟩ := exists_measure T hTc x0 (avg_conv S T hT x0 hF)
  have hsub : genericPoints T μ ⊆ {y : S | ∃ e p : ℕ, ∀ i, y.1 (i + e) = m (i + p)} := by
    intro y hy
    let f1 : C(S, ℝ) := ⟨fun z => if z.1 0 = true then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
        ((continuous_apply 0).comp continuous_subtype_val)⟩
    have h3 := (hy f1).sub (hx0gen f1)
    rw [sub_self] at h3
    apply hR y.1 y.2
    convert h3 using 1
    funext n
    simp only [birkhoffAverage, birkhoffSum, f1, ContinuousMap.coe_mk, iter_val S T hT,
      zero_add, smul_eq_mul, Finset.sum_boole]
    rw [← mul_sub, div_eq_inv_mul]
  have hC : {y : S | ∃ e p : ℕ, ∀ i, y.1 (i + e) = m (i + p)}.Countable := by
    have : {y : S | ∃ e p : ℕ, ∀ i, y.1 (i + e) = m (i + p)} =
        ⋃ e : ℕ, ⋃ p : ℕ, {y : S | ∀ i, y.1 (i + e) = m (i + p)} := by
      ext; simp
    rw [this]
    refine Set.countable_iUnion fun e => Set.countable_iUnion fun p => ?_
    apply Set.Finite.countable
    apply Set.Finite.of_finite_image (f := fun y : S => fun k : Fin e => y.1 k) (Set.toFinite _)
    intro y hy z hz hyz
    apply Subtype.ext
    funext k
    by_cases hk : k < e
    · exact congrFun hyz ⟨k, hk⟩
    · have h1 := hy (k - e)
      have h2 := hz (k - e)
      rw [show k - e + e = k by omega] at h1 h2
      rw [h1, h2]
  have hnu : genericPoints T μ ≠ Set.univ := by
    intro hU
    have hcu : (Set.univ : Set S).Countable := hU ▸ hC.mono hsub
    haveI : Countable S := Set.countable_univ_iff.mp hcu
    haveI : Nonempty S := ⟨x0⟩
    obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed (f := fun q : S => ({q} : Set S))
      (fun _ => isClosed_singleton) (by ext; simp)
    have hqo : IsOpen ({q} : Set S) := by
      have : interior ({q} : Set S) = {q} := by
        apply subset_antisymm interior_subset
        obtain ⟨z, hz⟩ := hq
        have := interior_subset hz
        rw [Set.mem_singleton_iff.1 this] at hz
        exact Set.singleton_subset_iff.2 hz
      rw [← this]
      exact isOpen_interior
    obtain ⟨w, hw1, ⟨a, ha⟩⟩ := mem_closure_iff.1 (hdense q) {q} hqo rfl
    have haq : T^[a] x0 = q := ha.trans hw1
    have hdq : Dense (Set.range fun n => T^[n] (T q)) := by
      apply dense_of_inv T hTc hmin _ (Set.range_nonempty _)
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, by simp only; rw [Function.iterate_succ_apply']⟩
    obtain ⟨w', hw'1, ⟨b, hb⟩⟩ := hdq.inter_open_nonempty {q} hqo ⟨q, rfl⟩
    have hper : T^[b + 1] q = q := by
      rw [Function.iterate_succ_apply]
      exact hb.trans hw'1
    obtain ⟨i, hi1, hi2⟩ := hNP a (b + 1) (Nat.succ_pos b)
    apply hi2
    have e1 : (T^[b + 1] (T^[a] x0)).1 (i - a) = (T^[a] x0).1 (i - a) := by
      rw [haq, hper]
    rw [iter_val S T hT, iter_val S T hT] at e1
    simp only [x0] at e1
    rw [show i - a + a = i by omega] at e1
    rw [← e1]
    congr 1
    omega
  obtain ⟨hFs, hG⟩ := fsigma_not_gdelta T hTc hmin μ (hC.mono hsub) ⟨x0, hx0gen⟩ hnu
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, T, μ, hTc, hmin, hμp,
    hμinv, hFs, hG⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_481312.main := by
  intro h1 h2 h3
  obtain ⟨hUR, hNP⟩ := h1 _ rfl
  exact reduction _ hUR hNP (h2 _ rfl) (h3 _ rfl)

end OMA.R_mo_481312_R1
