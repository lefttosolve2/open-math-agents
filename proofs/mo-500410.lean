import OMAStatements.S_mo_500410

open OMA.S_mo_500410

lemma comp_of_mem {X : Type*} [TopologicalSpace X] {e : Set X → Set X} (he : IsEnd e) {K : Set X}
    (hK : IsCompact K) {x : X} (hx : x ∈ e K) : e K = connectedComponentIn Kᶜ x := by
  obtain ⟨y, _, hy⟩ := he.1 K hK
  rw [hy] at hx ⊢
  exact connectedComponentIn_eq hx

lemma ray_key {X : Type*} [TopologicalSpace X] (r : ℝ → X) (hr : IsProperRay r) (K : Set X)
    (hK : IsCompact K) :
    ∃ T : ℝ, 0 ≤ T ∧ (∀ t ≥ T, r t ∈ Kᶜ) ∧
      ∀ s ≥ T, ∀ t ≥ T, r s ∈ connectedComponentIn Kᶜ (r t) := by
  have h : ∀ᶠ t in Filter.atTop, r t ∈ Kᶜ := hr.2 hK.compl_mem_cocompact
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 h
  refine ⟨max T0 0, le_max_right _ _, fun t ht => hT0 t ((le_max_left _ _).trans ht), ?_⟩
  intro s hs t ht
  have hcont : ContinuousOn r (Set.Ici (max T0 0)) :=
    hr.1.mono (Set.Ici_subset_Ici.2 (le_max_right _ _))
  have hpc : IsPreconnected (r '' Set.Ici (max T0 0)) := isPreconnected_Ici.image r hcont
  have hsub : r '' Set.Ici (max T0 0) ⊆ Kᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hT0 u ((le_max_left _ _).trans hu)
  exact hpc.subset_connectedComponentIn ⟨t, ht, rfl⟩ hsub ⟨s, hs, rfl⟩

lemma part_a {X : Type*} [TopologicalSpace X] (r : ℝ → X) (hr : IsProperRay r) :
    ∃ e : Set X → Set X, IsEnd e ∧ Represents r e := by
  have key : ∀ K : Set X, ∃ T : ℝ, IsCompact K → 0 ≤ T ∧ (∀ t ≥ T, r t ∈ Kᶜ) ∧
      ∀ s ≥ T, ∀ t ≥ T, r s ∈ connectedComponentIn Kᶜ (r t) := by
    intro K
    by_cases hK : IsCompact K
    · obtain ⟨T, h⟩ := ray_key r hr K hK
      exact ⟨T, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hK⟩
  choose T hT using key
  have rep : ∀ K, IsCompact K → ∀ t ≥ T K, r t ∈ connectedComponentIn Kᶜ (r (T K)) := by
    intro K hK t ht
    exact (hT K hK).2.2 t ht (T K) le_rfl
  refine ⟨fun K => connectedComponentIn Kᶜ (r (T K)),
    ⟨fun K hK => ⟨r (T K), (hT K hK).2.1 _ le_rfl, rfl⟩, ?_⟩, fun K hK => ⟨T K, rep K hK⟩⟩
  intro K L hK hL hKL
  obtain ⟨t, ht1, ht2⟩ : ∃ t, T K ≤ t ∧ T L ≤ t := ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  have h1 : r t ∈ connectedComponentIn Kᶜ (r (T K)) := rep K hK t ht1
  have h2 : r t ∈ connectedComponentIn Lᶜ (r (T L)) := rep L hL t ht2
  have h3 : connectedComponentIn Lᶜ (r (T L)) ⊆ connectedComponentIn Kᶜ (r t) :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn h2
      ((connectedComponentIn_subset _ _).trans (Set.compl_subset_compl.2 hKL))
  show connectedComponentIn Lᶜ (r (T L)) ⊆ connectedComponentIn Kᶜ (r (T K))
  rw [connectedComponentIn_eq h1]
  exact h3

lemma part_b {X : Type} [MetricSpace X] [ProperSpace X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (e : Set X → Set X) (he : IsEnd e) :
    ∃ r : ℝ → X, IsProperRay r ∧ Represents r e := by
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  let C : ℕ → Set X := fun n => e (Metric.closedBall x0 n)
  have hKc : ∀ n : ℕ, IsCompact (Metric.closedBall x0 (n:ℝ)) := fun n => isCompact_closedBall x0 n
  have hmono : ∀ n : ℕ, C (n+1) ⊆ C n := fun n =>
    he.2 _ _ (hKc n) (hKc (n+1)) (Metric.closedBall_subset_closedBall (by push_cast; linarith))
  have hanti : Antitone C := antitone_nat_of_succ_le hmono
  have hCsub : ∀ n, C n ⊆ (Metric.closedBall x0 (n:ℝ))ᶜ := by
    intro n
    obtain ⟨x, _, hx⟩ := he.1 _ (hKc n)
    show e _ ⊆ _
    rw [hx]
    exact connectedComponentIn_subset _ _
  have hCne : ∀ n, ∃ p, p ∈ C n := by
    intro n
    obtain ⟨x, hxK, hx⟩ := he.1 _ (hKc n)
    refine ⟨x, ?_⟩
    show x ∈ e _
    rw [hx]
    exact mem_connectedComponentIn hxK
  choose p hp using hCne
  have hCpc : ∀ n, IsPathConnected (C n) := by
    intro n
    obtain ⟨x, hxK, hx⟩ := he.1 _ (hKc n)
    have hopen : IsOpen (C n) := by
      show IsOpen (e _)
      rw [hx]
      exact Metric.isClosed_closedBall.isOpen_compl.connectedComponentIn
    have hconn : IsConnected (C n) := by
      show IsConnected (e _)
      rw [hx]
      exact isConnected_connectedComponentIn_iff.2 hxK
    exact (hopen.isConnected_iff_isPathConnected).1 hconn
  have hjoin : ∀ n, JoinedIn (C n) (p n) (p (n+1)) := fun n =>
    (hCpc n).joinedIn _ (hp n) _ (hmono n (hp (n+1)))
  let γ : ∀ n, Path (p n) (p (n+1)) := fun n => (hjoin n).somePath
  have hγ : ∀ n t, γ n t ∈ C n := fun n t => (hjoin n).somePath_mem t
  let r : ℝ → X := fun t => γ ⌊t⌋₊ (Set.projIcc (0:ℝ) 1 zero_le_one (t - ⌊t⌋₊))
  have hr_mem : ∀ t : ℝ, r t ∈ C ⌊t⌋₊ := fun t => hγ _ _
  have hr_big : ∀ (N : ℕ) (t : ℝ), (N : ℝ) ≤ t → r t ∈ C N := by
    intro N t ht
    have : N ≤ ⌊t⌋₊ := Nat.le_floor ht
    exact hanti this (hr_mem t)
  have hcont : ∀ n : ℕ, ContinuousOn r (Set.Icc (n:ℝ) (n+1)) := by
    intro n
    have hc : Continuous (fun t : ℝ => γ n (Set.projIcc (0:ℝ) 1 zero_le_one (t - n))) :=
      (γ n).continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
    refine hc.continuousOn.congr ?_
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    rcases h2.lt_or_eq with h2 | h2
    · have hf : ⌊t⌋₊ = n := by
        rw [Nat.floor_eq_iff (h1.trans' (Nat.cast_nonneg n))]
        exact ⟨h1, h2⟩
      change γ ⌊t⌋₊ (Set.projIcc (0:ℝ) 1 zero_le_one (t - ⌊t⌋₊)) = γ n (Set.projIcc (0:ℝ) 1 zero_le_one (t - n))
      rw [hf]
    · have hf : ⌊t⌋₊ = n + 1 := by
        rw [h2]
        have : ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      change γ ⌊t⌋₊ (Set.projIcc (0:ℝ) 1 zero_le_one (t - ⌊t⌋₊)) = γ n (Set.projIcc (0:ℝ) 1 zero_le_one (t - n))
      rw [hf]
      have e1 : t - ((n + 1 : ℕ) : ℝ) = 0 := by rw [h2]; push_cast; ring
      have e2 : t - (n : ℝ) = 1 := by rw [h2]; ring
      rw [e1, e2, Set.projIcc_left, Set.projIcc_right]
      have s1 := (γ (n+1)).source
      have s2 := (γ n).target
      exact s1.trans s2.symm
  have hlf : LocallyFinite (fun n : ℕ => Set.Icc (n:ℝ) (n+1)) := by
    intro x
    refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    refine (Set.finite_Iic (⌈x + 1⌉₊)).subset ?_
    intro n hn
    obtain ⟨y, ⟨hy3, _⟩, _, hy2⟩ := hn
    have : (n:ℝ) ≤ ⌈x + 1⌉₊ := hy3.trans (hy2.le.trans (Nat.le_ceil _))
    exact_mod_cast this
  have hcon : ContinuousOn r (Set.Ici 0) := by
    have h := hlf.continuousOn_iUnion (fun n => isClosed_Icc) hcont
    refine h.mono ?_
    intro t ht
    refine Set.mem_iUnion.2 ⟨⌊t⌋₊, Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  have hbd : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ Metric.closedBall x0 (N:ℝ) := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x0
    exact ⟨⌈R⌉₊, hR.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil R))⟩
  have hrep : Represents r e := by
    intro K hK
    obtain ⟨N, hN⟩ := hbd K hK
    exact ⟨N, fun t ht => he.2 K _ hK (hKc N) hN (hr_big N t ht)⟩
  refine ⟨r, ⟨hcon, ?_⟩, hrep⟩
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 hs
  obtain ⟨N, hN⟩ := hbd K hK
  refine Filter.eventually_atTop.2 ⟨N, fun t ht => hKs ?_⟩
  intro hmem
  exact hCsub N (hr_big N t ht) (hN hmem)

theorem OMA.solution : type_of% @OMA.S_mo_500410.main := by
  intro X _ _ _ _
  refine ⟨fun r hr => part_a r hr, fun e he => part_b e he, ?_, ?_⟩
  · intro r r' e _ _ he hre
    constructor
    · intro hre' K hK
      obtain ⟨T1, h1⟩ := hre K hK
      obtain ⟨T2, h2⟩ := hre' K hK
      refine ⟨max T1 T2, fun s hs t ht => ?_⟩
      rw [← comp_of_mem he hK (h2 t ((le_max_right _ _).trans ht))]
      exact h1 s ((le_max_left _ _).trans hs)
    · intro hq K hK
      obtain ⟨T1, h1⟩ := hre K hK
      obtain ⟨T2, h2⟩ := hq K hK
      refine ⟨max T1 T2, fun t ht => ?_⟩
      have hA := h1 t ((le_max_left _ _).trans ht)
      have hB := h2 t ((le_max_right _ _).trans ht) t ((le_max_right _ _).trans ht)
      have hmem : r' t ∈ Kᶜ := connectedComponentIn_nonempty_iff.mp ⟨_, hB⟩
      rw [comp_of_mem he hK hA, ← connectedComponentIn_eq hB]
      exact mem_connectedComponentIn hmem
  · intro r e e' he he' h h' K hK
    obtain ⟨T1, h1⟩ := h K hK
    obtain ⟨T2, h2⟩ := h' K hK
    have hA := h1 (max T1 T2) (le_max_left _ _)
    have hB := h2 (max T1 T2) (le_max_right _ _)
    rw [comp_of_mem he hK hA, comp_of_mem he' hK hB]
