import OMAStatements.S_mo_400841
import Mathlib


namespace OMA.W290
open MeasureTheory Set Filter

def D (k : ℕ) (n : ℕ → ℕ) : Set (ℕ → ℕ) := {α | ∀ i < k, α i ≤ n i}

theorem cpt400 {X : Type} [MetricSpace X] (g : (ℕ → ℕ) → X) (hg : Continuous g) (n : ℕ → ℕ)
    (x : X) (hx : x ∈ ⋂ k, closure (g '' D k n)) : x ∈ range g := by
  have h1 : ∀ k : ℕ, ∃ α ∈ D k n, dist (g α) x < 1 / ((k : ℝ) + 1) := by
    intro k
    have h := Set.mem_iInter.mp hx k
    rw [Metric.mem_closure_iff] at h
    obtain ⟨y, ⟨α, hα, rfl⟩, hd⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨α, hα, by rwa [dist_comm]⟩
  choose a ha hd using h1
  let M : ℕ → ℕ := fun i => n i + ∑ k ∈ Finset.range (i + 1), a k i
  have hM : ∀ k, a k ∈ Set.pi Set.univ (fun i => Set.Iic (M i)) := by
    intro k i _
    show a k i ≤ n i + ∑ k ∈ Finset.range (i + 1), a k i
    by_cases hki : k < i + 1
    · have := Finset.single_le_sum (f := fun k => a k i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hki)
      have this : a k i ≤ ∑ k ∈ Finset.range (i + 1), a k i := this
      omega
    · have := ha k i (by omega)
      omega
  have hc : IsCompact (Set.pi Set.univ (fun i => Set.Iic (M i))) :=
    isCompact_univ_pi (fun i => (Set.finite_Iic (M i)).isCompact)
  obtain ⟨α, -, φ, hφ, hlim⟩ := hc.tendsto_subseq hM
  have hg1 : Tendsto (fun j => g (a (φ j))) atTop (nhds (g α)) := (hg.tendsto α).comp hlim
  have hg2 : Tendsto (fun j => g (a (φ j))) atTop (nhds x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := hd (φ j)
    have h3 : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
    have h4 : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact ⟨α, tendsto_nhds_unique hg1 hg2⟩

theorem step400 {X : Type} [MeasurableSpace X] (μ : Measure X) (g : (ℕ → ℕ) → X) (c : ENNReal)
    (k : ℕ) (n : ℕ → ℕ) (h : c < μ (g '' D k n)) :
    ∃ m, c < μ (g '' D (k + 1) (Function.update n k m)) := by
  have hU : D k n = ⋃ m, D (k + 1) (Function.update n k m) := by
    ext α
    simp only [D, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hα
      refine ⟨α k, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik
        simp
      · rw [Function.update_of_ne hik]
        exact hα i (by omega)
    · rintro ⟨m, hm⟩ i hi
      have := hm i (by omega)
      rwa [Function.update_of_ne (by omega)] at this
  have hmono : Monotone (fun m => g '' D (k + 1) (Function.update n k m)) := by
    intro m m' hmm
    apply Set.image_mono
    intro α hα i hi
    have := hα i hi
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self] at this ⊢
      omega
    · rw [Function.update_of_ne hik] at this ⊢
      exact this
  rw [hU, Set.image_iUnion, hmono.measure_iUnion] at h
  exact lt_iSup_iff.mp h

theorem seq400 {X : Type} [MeasurableSpace X] (μ : Measure X) (g : (ℕ → ℕ) → X) (c : ENNReal)
    (h : c < μ (range g)) : ∃ N : ℕ → ℕ, ∀ k, c < μ (g '' D k N) := by
  have hstep : ∀ (k : ℕ) (n : ℕ → ℕ), ∃ m, c < μ (g '' D k n) →
      c < μ (g '' D (k + 1) (Function.update n k m)) := by
    intro k n
    by_cases hc : c < μ (g '' D k n)
    · obtain ⟨m, hm⟩ := step400 μ g c k n hc
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' hc⟩
  choose next hnext using hstep
  let seq : ℕ → (ℕ → ℕ) := fun k =>
    Nat.rec (fun _ => 0) (fun k s => Function.update s k (next k s)) k
  have hsucc : ∀ k, seq (k + 1) = Function.update (seq k) k (next k (seq k)) := fun k => rfl
  have hseq : ∀ k, c < μ (g '' D k (seq k)) := by
    intro k
    induction k with
    | zero =>
      have : D 0 (seq 0) = Set.univ := by
        ext α
        simp [D]
      rw [this, Set.image_univ]
      exact h
    | succ k ih =>
      rw [hsucc]
      exact hnext k (seq k) ih
  have hstab : ∀ i j, i + 1 ≤ j → seq j i = seq (i + 1) i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [hsucc, Function.update_of_ne (by omega)]
      exact ih
  refine ⟨fun i => seq (i + 1) i, fun k => ?_⟩
  have : D k (fun i => seq (i + 1) i) = D k (seq k) := by
    ext α
    simp only [D, Set.mem_setOf_eq]
    constructor
    · intro hα i hi
      rw [hstab i k (by omega)]
      exact hα i hi
    · intro hα i hi
      rw [← hstab i k (by omega)]
      exact hα i hi
  rw [this]
  exact hseq k

theorem closedE400 {X : Type} [TopologicalSpace X] (g : (ℕ → ℕ) → X) (k : ℕ) :
    IsClosed {p : X × (ℕ → ℕ) | p.1 ∈ closure (g '' D k p.2)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, n⟩ hp
  refine ⟨(closure (g '' D k n))ᶜ ×ˢ (Set.pi (Finset.range k : Set ℕ) (fun i => {n i})), ?_, ?_, ?_⟩
  · rintro ⟨x', n'⟩ ⟨h1, h2⟩
    have hD : D k n' = D k n := by
      ext α
      simp only [D, Set.mem_setOf_eq]
      have he : ∀ i < k, n' i = n i := by
        intro i hi
        have := h2 i (by simpa using hi)
        simpa using this
      constructor
      · intro hα i hi
        rw [← he i hi]
        exact hα i hi
      · intro hα i hi
        rw [he i hi]
        exact hα i hi
    show x' ∉ closure (g '' D k n')
    rw [hD]
    exact h1
  · exact isClosed_closure.isOpen_compl.prod
      (isOpen_set_pi (Finset.finite_toSet _) (fun i _ => isOpen_discrete _))
  · refine ⟨hp, ?_⟩
    intro i _
    simp

theorem arct400 (x : ℝ) : (Real.arctan x + 2) / 4 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  have h3 := Real.pi_lt_four
  have h4 := Real.pi_pos
  constructor
  · linarith
  · linarith

theorem emb400 : ∃ e : (ℕ → ℕ) → Set.Icc (0 : ℝ) 1, MeasurableEmbedding e := by
  let φ : ℝ → Set.Icc (0 : ℝ) 1 := fun x => ⟨(Real.arctan x + 2) / 4, arct400 x⟩
  have hφc : Continuous φ := by
    apply Continuous.subtype_mk
    exact (Real.continuous_arctan.add continuous_const).div_const 4
  have hφi : Function.Injective φ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [φ] at h
    apply Real.arctan_injective
    linarith
  exact ⟨φ ∘ MeasureTheory.embeddingReal (ℕ → ℕ),
    (hφc.measurableEmbedding hφi).comp (MeasureTheory.measurableEmbedding_embeddingReal _)⟩

theorem aux400 : type_of% @OMA.S_mo_400841.main := by
  intro A hA
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨g, hg, rfl⟩
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    intro μ _ _ h
    simp at h
  · obtain ⟨e, he⟩ := emb400
    let K : (ℕ → ℕ) → Set (Set.Icc (0 : ℝ) 1) := fun n => ⋂ k, closure (g '' D k n)
    have hKc : ∀ n, IsClosed (K n) := fun n => isClosed_iInter (fun k => isClosed_closure)
    let B' : Set (Set.Icc (0 : ℝ) 1 × (ℕ → ℕ)) := {p | p.1 ∈ K p.2}
    have hB' : MeasurableSet B' := by
      have : B' = ⋂ k, {p : Set.Icc (0 : ℝ) 1 × (ℕ → ℕ) | p.1 ∈ closure (g '' D k p.2)} := by
        ext p
        simp [B', K]
      rw [this]
      exact MeasurableSet.iInter (fun k => (closedE400 g k).measurableSet)
    have hpm : MeasurableEmbedding (Prod.map (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) e) :=
      MeasurableEmbedding.id.prodMap he
    have hmem : ∀ (x : Set.Icc (0 : ℝ) 1) (n : ℕ → ℕ),
        (x, e n) ∈ Prod.map (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) e '' B' ↔ x ∈ K n := by
      intro x n
      constructor
      · rintro ⟨⟨x', n'⟩, hp, heq⟩
        simp only [Prod.map, id, Prod.mk.injEq] at heq
        obtain ⟨rfl, h2⟩ := heq
        have := he.injective h2
        subst this
        exact hp
      · intro hx
        exact ⟨(x, n), hx, rfl⟩
    refine ⟨Prod.map id e '' B', hpm.measurableSet_image.mpr hB', ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨_, ⟨⟨x', n⟩, hp, rfl⟩, rfl⟩
        exact cpt400 g hg n x' hp
      · rintro ⟨α, rfl⟩
        refine ⟨(g α, e α), (hmem (g α) α).mpr ?_, rfl⟩
        apply Set.mem_iInter.mpr
        intro k
        exact subset_closure ⟨α, fun i _ => le_rfl, rfl⟩
    · intro μ _ _ hμ
      obtain ⟨N, hN⟩ := seq400 μ g (1 / 2) (by rw [hμ, one_div]; exact ENNReal.one_half_lt_one)
      refine ⟨e N, ?_⟩
      have hsl : (fun x => (Prod.map id e '' B').indicator (fun _ => (1 : ℝ)) (x, e N))
          = (K N).indicator (fun _ => (1 : ℝ)) := by
        funext x
        by_cases hx : x ∈ K N
        · rw [Set.indicator_of_mem ((hmem x N).mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (fun h => hx ((hmem x N).mp h)), Set.indicator_of_notMem hx]
      rw [hsl, integral_indicator_const _ (hKc N).measurableSet, smul_eq_mul, mul_one]
      have hanti : Antitone (fun k => closure (g '' D k N)) := by
        intro k k' hkk
        apply closure_mono
        apply Set.image_mono
        intro α hα i hi
        exact hα i (by omega)
      have hK : (1 / 2 : ENNReal) ≤ μ (K N) := by
        show (1 / 2 : ENNReal) ≤ μ (⋂ k, closure (g '' D k N))
        rw [hanti.measure_iInter (fun i => isClosed_closure.nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩]
        exact le_iInf (fun k => (hN k).le.trans (measure_mono subset_closure))
      have hpos : 0 < μ (K N) := lt_of_lt_of_le (by simp) hK
      exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end OMA.W290

theorem OMA.solution : type_of% @OMA.S_mo_400841.main := OMA.W290.aux400
