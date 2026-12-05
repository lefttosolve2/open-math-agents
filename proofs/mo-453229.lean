import OMAStatements.S_mo_453229

open MeasureTheory Set Filter Topology
open scoped ENNReal Cardinal Ordinal

namespace OMA.P_mo_453229

abbrev YSpace := (ℕ × ℕ) → Bool

lemma polishSpace_YSpace : PolishSpace YSpace := by
  have : TopologicalSpace.MetrizableSpace YSpace :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable YSpace
  let _ : MetricSpace YSpace := TopologicalSpace.metrizableSpaceMetric YSpace
  have : CompleteSpace YSpace := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  exact inferInstance

abbrev RelOf (R : YSpace) (a b : ℕ) : Prop := R (a, b) = true

def LO : Set YSpace :=
  { R | (∀ x, R (x, x) = false) ∧
        (∀ x y z, R (x, y) = true → R (y, z) = true → R (x, z) = true) ∧
        (∀ x y, x ≠ y → R (x, y) = true ∨ R (y, x) = true) }

def WO : Set YSpace :=
  { R | R ∈ LO ∧ WellFounded (RelOf R) }

lemma isClosed_LO : IsClosed LO := by
  have h1 : IsClosed { R : YSpace | ∀ x, R (x, x) = false } := by
    rw [show { R : YSpace | ∀ x, R (x, x) = false } = ⋂ x : ℕ, { R : YSpace | R (x, x) = false } by
      ext R; simp]
    exact isClosed_iInter fun x => isClosed_eq (continuous_apply (x, x)) continuous_const
  have h2 : IsClosed { R : YSpace | ∀ x y z, R (x, y) = true → R (y, z) = true → R (x, z) = true } := by
    have : { R : YSpace | ∀ x y z, R (x, y) = true → R (y, z) = true → R (x, z) = true } =
        ⋂ x : ℕ, ⋂ y : ℕ, ⋂ z : ℕ,
          ({ R : YSpace | R (x, y) = false } ∪ { R : YSpace | R (y, z) = false } ∪
            { R : YSpace | R (x, z) = true }) := by
      ext R
      simp only [mem_ofPred_eq, mem_iInter, mem_union]
      constructor
      · intro h x y z
        cases hxy : R (x, y)
        · left; left; rfl
        · cases hyz : R (y, z)
          · left; right; rfl
          · right; exact h x y z hxy hyz
      · intro h x y z hxy hyz
        rcases h x y z with (h1 | h2) | h3
        · rw [hxy] at h1; exact Bool.noConfusion h1
        · rw [hyz] at h2; exact Bool.noConfusion h2
        · exact h3
    rw [this]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    exact ((isClosed_eq (continuous_apply (x, y)) continuous_const).union
      (isClosed_eq (continuous_apply (y, z)) continuous_const)).union
      (isClosed_eq (continuous_apply (x, z)) continuous_const)
  have h3 : IsClosed { R : YSpace | ∀ x y, x ≠ y → R (x, y) = true ∨ R (y, x) = true } := by
    have : { R : YSpace | ∀ x y, x ≠ y → R (x, y) = true ∨ R (y, x) = true } =
        ⋂ x : ℕ, ⋂ y : ℕ, ⋂ (_ : x ≠ y),
          ({ R : YSpace | R (x, y) = true } ∪ { R : YSpace | R (y, x) = true }) := by
      ext R; simp
    rw [this]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact (isClosed_eq (continuous_apply (x, y)) continuous_const).union
      (isClosed_eq (continuous_apply (y, x)) continuous_const)
  exact h1.inter (h2.inter h3)

lemma isWellOrder_of_mem_WO {R : YSpace} (hR : R ∈ WO) :
    IsWellOrder ℕ (RelOf R) where
  trichotomous a b hab hba := by
    by_contra hne
    rcases hR.1.2.2 a b hne with h1 | h2
    · exact hab h1
    · exact hba h2
  wf := hR.2

/-! ### Part 1: Choquet capacitability for WOᶜ -/

def DescE : Set (YSpace × (ℕ → ℕ)) :=
  { p | ∀ n, p.1 (p.2 (n + 1), p.2 n) = true }

lemma WO_compl_eq : WOᶜ = LOᶜ ∪ Prod.fst '' DescE := by
  ext R
  simp only [mem_compl_iff, mem_union, mem_image, WO, mem_ofPred_eq, DescE]
  constructor
  · intro h
    by_cases hL : R ∈ LO
    · right
      have hwf : ¬ WellFounded (RelOf R) := fun hw => h ⟨hL, hw⟩
      rw [wellFounded_iff_isEmpty_descending_chain] at hwf
      rw [not_isEmpty_iff] at hwf
      obtain ⟨g, hg⟩ := hwf
      exact ⟨(R, g), hg, rfl⟩
    · exact Or.inl hL
  · rintro (hL | ⟨⟨R', g⟩, hg, rfl⟩)
    · exact fun h => hL h.1
    · rintro ⟨_, hwf⟩
      exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨g, hg⟩

lemma monotone_measure_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : ℕ → Set α} (hs : Monotone s) :
    μ (⋃ n, s n) = ⨆ n, μ (s n) := by
  apply le_antisymm
  · let H : ℕ → Set α := fun n => ⋂ k ≥ n, toMeasurable μ (s k)
    have hHmono : Monotone H := by
      intro a b hab x hx
      simp only [H, mem_iInter] at hx ⊢
      intro k hk
      exact hx k (hab.trans hk)
    have hsH : ∀ n, s n ⊆ H n := by
      intro n x hx
      simp only [H, mem_iInter]
      intro k hk
      exact subset_toMeasurable μ (s k) (hs hk hx)
    have hHle : ∀ n, μ (H n) ≤ μ (s n) := by
      intro n
      calc μ (H n) ≤ μ (toMeasurable μ (s n)) := measure_mono (by
              intro x hx; simp only [H, mem_iInter] at hx; exact hx n le_rfl)
        _ = μ (s n) := measure_toMeasurable (s n)
    calc μ (⋃ n, s n) ≤ μ (⋃ n, H n) := measure_mono (iUnion_mono hsH)
      _ = ⨆ n, μ (H n) := hHmono.measure_iUnion
      _ ≤ ⨆ n, μ (s n) := iSup_mono hHle
  · exact iSup_le fun n => measure_mono (subset_iUnion s n)

def CellE (u : List ℕ) : Set (YSpace × (ℕ → ℕ)) :=
  { p ∈ DescE | ∀ i (hi : i < u.length), p.2 i ≤ u[i] }

lemma cellE_nil : CellE [] = DescE := by
  ext p; simp [CellE]

lemma cellE_eq_iUnion (u : List ℕ) :
    CellE u = ⋃ k : ℕ, CellE (u ++ [k]) := by
  ext ⟨R, g⟩
  simp only [CellE, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hE, hle⟩
    refine ⟨g u.length, hE, fun i hi => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu]
      exact hle i hiu
    · have heq : i = u.length := by omega
      subst heq
      simp
  · rintro ⟨k, hE, hle⟩
    refine ⟨hE, fun i hi => ?_⟩
    have hi' : i < (u ++ [k]).length := by simp; omega
    have := hle i hi'
    rwa [List.getElem_append_left hi] at this

lemma cellE_mono (u : List ℕ) : Monotone (fun k => CellE (u ++ [k])) := by
  intro k₁ k₂ hk ⟨R, g⟩ ⟨hE, hle⟩
  refine ⟨hE, fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  by_cases hiu : i < u.length
  · have := hle i (by simp; omega)
    rwa [List.getElem_append_left hiu] at this ⊢
  · have heq : i = u.length := by omega
    subst heq
    have := hle u.length (by simp)
    simp at this ⊢
    exact this.trans hk

noncomputable def buildChoquet [MeasurableSpace YSpace] (μ : Measure YSpace) (t : ℝ≥0∞)
    (ht : t < μ (Prod.fst '' DescE))
    (hstep : ∀ u : List ℕ, t < μ (Prod.fst '' CellE u) →
      ∃ k : ℕ, t < μ (Prod.fst '' CellE (u ++ [k]))) :
    (n : ℕ) → { u : List ℕ // u.length = n ∧ t < μ (Prod.fst '' CellE u) }
  | 0 => ⟨[], rfl, by simpa [cellE_nil] using ht⟩
  | n + 1 =>
    let prev := buildChoquet μ t ht hstep n
    let k := Classical.choose (hstep prev.1 prev.2.2)
    let hk := Classical.choose_spec (hstep prev.1 prev.2.2)
    ⟨prev.1 ++ [k], by simp [prev.2.1], hk⟩

lemma choquet_proj_DescE [MeasurableSpace YSpace] [BorelSpace YSpace]
    (μ : Measure YSpace) [IsFiniteMeasure μ]
    (t : ℝ≥0∞) (ht : t < μ (Prod.fst '' DescE)) :
    ∃ K : Set YSpace, IsClosed K ∧ K ⊆ Prod.fst '' DescE ∧ t ≤ μ K := by
  have hstep : ∀ u : List ℕ, t < μ (Prod.fst '' CellE u) →
      ∃ k : ℕ, t < μ (Prod.fst '' CellE (u ++ [k])) := by
    intro u hu
    have hEq : Prod.fst '' CellE u = ⋃ k : ℕ, Prod.fst '' CellE (u ++ [k]) := by
      rw [cellE_eq_iUnion, image_iUnion]
    have hmono : Monotone (fun k => Prod.fst '' CellE (u ++ [k])) :=
      fun a b hab => image_mono (cellE_mono u hab)
    rw [hEq, monotone_measure_iUnion μ hmono] at hu
    exact lt_iSup_iff.mp hu
  let build := buildChoquet μ t ht hstep
  have hpref : ∀ m n, m ≤ n → (build m).1 <+: (build n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step n' _ ih =>
      exact ih.trans (List.prefix_append (build n').1 _)
  let bound : ℕ → ℕ := fun i => (build (i + 1)).1[i]'(by rw [(build (i + 1)).2.1]; omega)
  have hbuild_get : ∀ n i (hi : i < (build n).1.length), (build n).1[i] = bound i := by
    intro n i hi
    have hin : i + 1 ≤ n := by rw [(build n).2.1] at hi; omega
    have hp := hpref (i + 1) n hin
    exact (List.IsPrefix.getElem hp (by rw [(build (i + 1)).2.1]; omega)).symm
  let F : ℕ → Set YSpace := fun n => closure (Prod.fst '' CellE (build n).1)
  let K : Set YSpace := ⋂ n, F n
  have hF_closed : ∀ n, IsClosed (F n) := fun _ => isClosed_closure
  have hF_anti : Antitone F := by
    intro m n hmn
    apply closure_mono
    apply image_mono
    intro ⟨R, g⟩ ⟨hE, hle⟩
    refine ⟨hE, fun i hi => ?_⟩
    have hi' : i < (build n).1.length := by
      rw [(build m).2.1] at hi; rw [(build n).2.1]; omega
    have h1 := hle i hi'
    rw [hbuild_get n i hi'] at h1
    rwa [hbuild_get m i hi]
  have hK_closed : IsClosed K := isClosed_iInter hF_closed
  have hK_sub : K ⊆ Prod.fst '' DescE := by
    intro y hy
    have happrox : ∀ n : ℕ, ∃ p ∈ CellE (build n).1,
        ∀ a ≤ n, ∀ b ≤ n, p.1 (a, b) = y (a, b) := by
      intro n
      let Sfin : Finset (ℕ × ℕ) := Finset.Iic n ×ˢ Finset.Iic n
      let U : Set YSpace := { R | ∀ q ∈ Sfin, R q = y q }
      have hUopen : IsOpen U := by
        have : U = ⋂ q ∈ (Sfin : Set (ℕ × ℕ)), (fun R : YSpace => R q) ⁻¹' {y q} := by
          ext R; simp [U]
        rw [this]
        exact Sfin.finite_toSet.isOpen_biInter fun q _ =>
          (isOpen_discrete {y q}).preimage (continuous_apply q)
      have hyU : y ∈ U := fun _ _ => rfl
      have hyF : y ∈ F n := mem_iInter.mp hy n
      rcases mem_closure_iff.mp hyF U hUopen hyU with ⟨R, hRU, ⟨p, hp, rfl⟩⟩
      refine ⟨p, hp, fun a ha b hb => hRU (a, b) ?_⟩
      simp [Sfin, ha, hb]
    choose p hp hpag using happrox
    let Box := Set.pi Set.univ (fun i : ℕ => Set.Iic (bound i))
    have hBox_cpt : IsCompact Box :=
      isCompact_univ_pi fun i => (Set.finite_Iic (bound i)).isCompact
    let τ : ℕ → (ℕ → ℕ) := fun n i => if i < n then (p n).2 i else 0
    have hτBox : ∀ n, τ n ∈ Box := by
      intro n i _
      simp only [τ, mem_Iic]
      split_ifs with hin
      · have hi' : i < (build n).1.length := by rw [(build n).2.1]; exact hin
        have := (hp n).2 i hi'
        rwa [hbuild_get n i hi'] at this
      · exact Nat.zero_le _
    obtain ⟨g, _, φ, hφmono, hφtend⟩ := hBox_cpt.tendsto_subseq hτBox
    refine ⟨(y, g), fun m => ?_, rfl⟩
    have hcoord : ∀ i, ∀ᶠ j in atTop, τ (φ j) i = g i := by
      intro i
      have hi := (tendsto_pi_nhds.mp hφtend) i
      rw [nhds_discrete, tendsto_pure] at hi
      exact hi
    have h1 := hcoord m
    have h2 := hcoord (m + 1)
    have h3 : ∀ᶠ j in atTop, max (max (g m) (g (m + 1))) (m + 2) ≤ φ j :=
      hφmono.tendsto_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨j, hj1, hj2, hj3⟩ := (h1.and (h2.and h3)).exists
    have hgm : (p (φ j)).2 m = g m := by
      have hmφ : m < φ j := by omega
      simpa [τ, hmφ] using hj1
    have hgm1 : (p (φ j)).2 (m + 1) = g (m + 1) := by
      have hm1φ : m + 1 < φ j := by omega
      simpa [τ, hm1φ] using hj2
    have hE := (hp (φ j)).1 m
    rw [hgm, hgm1] at hE
    have hagree := hpag (φ j) (g (m + 1)) (by omega) (g m) (by omega)
    dsimp only
    rw [← hagree]
    exact hE
  have hK_meas : t ≤ μ K := by
    have hne : μ (F 0) ≠ ⊤ := measure_ne_top μ (F 0)
    have hEq : μ K = ⨅ n, μ (F n) :=
      hF_anti.measure_iInter (fun n => (hF_closed n).nullMeasurableSet) ⟨0, hne⟩
    rw [hEq]
    refine le_iInf fun n => le_trans (le_of_lt (build n).2.2) (measure_mono subset_closure)
  exact ⟨K, hK_closed, hK_sub, hK_meas⟩

lemma tendsto_sub_inv_nat (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Tendsto (fun n : ℕ => c - (1 : ℝ≥0∞) / (n + 1)) atTop (nhds c) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) / (n + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) := by
      rw [← ENNReal.inv_top]
      exact tendsto_inv_iff.mpr
        (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1))
    simpa [one_div, Nat.cast_add] using h1
  have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := c)) hinv (Or.inl hc)
  simpa using hsub

lemma nullMeasurableSet_of_inner_approx {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A : Set α)
    (h : ∀ t < μ A, ∃ K, MeasurableSet K ∧ K ⊆ A ∧ t ≤ μ K) :
    NullMeasurableSet A μ := by
  by_cases h0 : μ A = 0
  · exact NullMeasurableSet.of_null h0
  · have hne : μ A ≠ ⊤ := measure_ne_top μ A
    have hstep : ∀ n : ℕ, ∃ K, MeasurableSet K ∧ K ⊆ A ∧ μ A - (1 : ℝ≥0∞) / (n + 1) ≤ μ K := by
      intro n
      have hlt : μ A - (1 : ℝ≥0∞) / (n + 1) < μ A := by
        apply ENNReal.sub_lt_self hne h0
        simp
      exact h _ hlt
    choose K hKm hKsub hKge using hstep
    let B := ⋃ n, K n
    have hBm : MeasurableSet B := MeasurableSet.iUnion hKm
    have hBsub : B ⊆ A := iUnion_subset hKsub
    have hB_eq : μ B = μ A := by
      apply le_antisymm (measure_mono hBsub)
      have hle : ∀ n : ℕ, μ A - (1 : ℝ≥0∞) / (n + 1) ≤ μ B := fun n =>
        (hKge n).trans (measure_mono (subset_iUnion K n))
      exact le_of_tendsto (tendsto_sub_inv_nat (μ A) hne) (Eventually.of_forall hle)
    let H := toMeasurable μ A
    have hAH : A ⊆ H := subset_toMeasurable μ A
    have hH_eq : μ H = μ A := measure_toMeasurable A
    have hdiff : μ (H \ B) = 0 := by
      rw [measure_sdiff (hBsub.trans hAH) hBm.nullMeasurableSet (measure_ne_top μ B), hH_eq, hB_eq,
        tsub_self]
    refine ⟨B, hBm, ?_⟩
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hdiff
      intro x hx
      exact ⟨hAH hx.1, hx.2⟩
    · have hempty : (B \ A : Set α) = ∅ := by
        ext x
        exact ⟨fun ⟨hxB, hxA⟩ => hxA (hBsub hxB), False.elim⟩
      rw [hempty, measure_empty]

lemma nullMeasurableSet_WO [MeasurableSpace YSpace] [BorelSpace YSpace]
    (μ : Measure YSpace) [IsFiniteMeasure μ] :
    NullMeasurableSet WO μ := by
  have h1 : NullMeasurableSet (Prod.fst '' DescE) μ :=
    nullMeasurableSet_of_inner_approx μ _ fun t ht => by
      obtain ⟨K, hKc, hKsub, hKge⟩ := choquet_proj_DescE μ t ht
      exact ⟨K, hKc.measurableSet, hKsub, hKge⟩
  have h2 : NullMeasurableSet LOᶜ μ := isClosed_LO.isOpen_compl.measurableSet.nullMeasurableSet
  have h3 : NullMeasurableSet WOᶜ μ := by
    rw [WO_compl_eq]
    exact h2.union h1
  simpa using h3.compl

/-! ### Part 2: Boundedness of closed subsets of WO -/

abbrev TreeNode (K : Set YSpace) : Type :=
  { p : List Bool × List ℕ //
      ∃ R ∈ K, (∀ k (hk : k < p.1.length), R (Nat.unpair k) = p.1[k]) ∧
        p.2.IsChain (fun a b => R (b, a) = true) }

def TreeChild {K : Set YSpace} (p' p : TreeNode K) : Prop :=
  p.1.1 <+: p'.1.1 ∧ p.1.1.length < p'.1.1.length ∧
    ∃ y : ℕ, p'.1.2 = p.1.2 ++ [y] ∧
      (∀ x, p.1.2.getLast? = some x → Nat.pair y x < p'.1.1.length)

lemma wf_treeChild {K : Set YSpace} (hKc : IsClosed K) (hKW : K ⊆ WO) :
    WellFounded (@TreeChild K) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f, hstep⟩
  have hlen : ∀ n, n ≤ (f n).1.1.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := (hstep n).2.1
      omega
  have hpref : ∀ m n, m ≤ n → (f m).1.1 <+: (f n).1.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step n' _ ih => exact ih.trans (hstep n').1
  let R : YSpace := fun q =>
    (f (Nat.pair q.1 q.2 + 1)).1.1[Nat.pair q.1 q.2]'(by have := hlen (Nat.pair q.1 q.2 + 1); omega)
  have hR_agree : ∀ n k (hk : k < (f n).1.1.length), (f n).1.1[k] = R (Nat.unpair k) := by
    intro n k hk
    simp only [R, Nat.pair_unpair]
    by_cases hkn : n ≤ k + 1
    · exact List.IsPrefix.getElem (hpref n (k + 1) hkn) hk
    · exact (List.IsPrefix.getElem (hpref (k + 1) n (by omega)) (by have := hlen (k + 1); omega)).symm
  have hR_mem : R ∈ K := by
    choose Rn hRnK hRnP _ using fun n => (f n).2
    have htend : Tendsto Rn atTop (nhds R) := by
      rw [tendsto_pi_nhds]
      intro q
      rw [nhds_discrete, tendsto_pure]
      filter_upwards [eventually_ge_atTop (Nat.pair q.1 q.2 + 1)] with n hn
      have hk : Nat.pair q.1 q.2 < (f n).1.1.length := by have := hlen n; omega
      have h1 := hRnP n (Nat.pair q.1 q.2) hk
      rw [Nat.unpair_pair] at h1
      rw [h1, hR_agree n _ hk, Nat.unpair_pair]
    exact hKc.mem_of_tendsto htend (Eventually.of_forall hRnK)
  have hR_WO : R ∈ WO := hKW hR_mem
  choose y hy_eq hy_pair using fun n => (hstep n).2.2
  have hlast : ∀ n, (f (n + 1)).1.2.getLast? = some (y n) := by
    intro n
    rw [hy_eq n, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hdesc : ∀ n, RelOf R (y (n + 1)) (y n) := by
    intro n
    obtain ⟨Rn, _, hRnP, hRnC⟩ := (f (n + 2)).2
    have hpair : Nat.pair (y (n + 1)) (y n) < (f (n + 2)).1.1.length :=
      hy_pair (n + 1) (y n) (hlast n)
    have hlist : (f (n + 2)).1.2 = (f n).1.2 ++ [y n, y (n + 1)] := by
      rw [hy_eq (n + 1), hy_eq n, List.append_assoc]
      rfl
    rw [hlist] at hRnC
    have hrelRn : Rn (y (n + 1), y n) = true := by
      have := List.isChain_append.mp hRnC
      exact List.isChain_cons_cons.mp this.2.1 |>.1
    have h1 := hRnP (Nat.pair (y (n + 1)) (y n)) hpair
    rw [Nat.unpair_pair] at h1
    have h2 := hR_agree (n + 2) (Nat.pair (y (n + 1)) (y n)) hpair
    rw [Nat.unpair_pair] at h2
    simp only [RelOf]
    rw [← h2, ← h1, hrelRn]
  exact (wellFounded_iff_isEmpty_descending_chain.mp hR_WO.2).false ⟨y, hdesc⟩

lemma rank_lt_omega1_of_countable {α : Type} [Countable α] {r : α → α → Prop}
    (hr : WellFounded r) :
    ∃ ρ : Ordinal.{0}, ρ < (Cardinal.aleph 1).ord ∧
      ∀ a : α, @IsWellFounded.rank α r ⟨hr⟩ a < ρ := by
  let _ : IsWellFounded α r := ⟨hr⟩
  have hlim : Order.IsSuccLimit (Cardinal.aleph 1).ord :=
    Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have hlt : ∀ a : α, IsWellFounded.rank r a < (Cardinal.aleph 1).ord := by
    intro a
    induction a using hr.induction with
    | h x ih =>
      rw [IsWellFounded.rank_eq]
      have hcard : Cardinal.mk { y // r y x } < (Cardinal.aleph 1).ord.cof := by
        rw [Cardinal.isRegular_aleph_one.cof_ord]
        exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (by simp)
      refine Ordinal.iSup_lt_of_lt_cof (a := (Cardinal.aleph 1).ord) hcard fun y => ?_
      exact hlim.succ_lt (ih y.1 y.2)
  have hcardAll : Cardinal.mk α < (Cardinal.aleph 1).ord.cof := by
    rw [Cardinal.isRegular_aleph_one.cof_ord]
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (by simp)
  refine ⟨⨆ a : α, Order.succ (IsWellFounded.rank r a), ?_, fun a => ?_⟩
  · exact Ordinal.iSup_lt_of_lt_cof hcardAll fun a => hlim.succ_lt (hlt a)
  · exact lt_of_lt_of_le (Order.lt_succ _) (le_ciSup Ordinal.bddAbove_of_small a)

lemma boundedness_closed_WO {K : Set YSpace} (hKc : IsClosed K) (hKW : K ⊆ WO) :
    ∃ ρ : Ordinal.{0}, ρ < (Cardinal.aleph 1).ord ∧
      ∀ R (hRK : R ∈ K), @Ordinal.type ℕ (RelOf R) (isWellOrder_of_mem_WO (hKW hRK)) ≤ ρ := by
  have hwf : WellFounded (@TreeChild K) := wf_treeChild hKc hKW
  have : Countable (TreeNode K) := Subtype.countable
  obtain ⟨ρ, hρlt, hρbound⟩ := rank_lt_omega1_of_countable hwf
  refine ⟨ρ, hρlt, fun R hRK => ?_⟩
  have hR_WO : R ∈ WO := hKW hRK
  let _ : IsWellOrder ℕ (RelOf R) := isWellOrder_of_mem_WO hR_WO
  let _ : IsWellFounded (TreeNode K) (@TreeChild K) := ⟨hwf⟩
  have hRwf : WellFounded (RelOf R) := hR_WO.2
  have hle_node : ∀ x : ℕ, ∀ p : TreeNode K,
      (∀ k (hk : k < p.1.1.length), R (Nat.unpair k) = p.1.1[k]) →
      p.1.2.IsChain (fun a b => R (b, a) = true) →
      p.1.2.getLast? = some x →
      IsWellFounded.rank (RelOf R) x ≤ IsWellFounded.rank (@TreeChild K) p := by
    intro x
    induction x using hRwf.induction with
    | h x ih =>
      intro p hp1 hp2 hplast
      rw [IsWellFounded.rank_eq]
      by_cases hne : Nonempty { y // RelOf R y x }
      · refine ciSup_le fun ⟨y, hyx⟩ => ?_
        let m := max (p.1.1.length + 1) (Nat.pair y x + 1)
        let s' : List Bool := List.ofFn (fun i : Fin m => R (Nat.unpair i.1))
        have hs'len : s'.length = m := List.length_ofFn
        have hp'1 : ∀ k (hk : k < s'.length), R (Nat.unpair k) = s'[k] := by
          intro k hk
          simp [s']
        have hp'2 : (p.1.2 ++ [y]).IsChain (fun a b => R (b, a) = true) := by
          rw [List.isChain_append]
          refine ⟨hp2, List.isChain_singleton y, fun a ha b hb => ?_⟩
          rw [hplast] at ha
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
          subst ha; subst hb
          exact hyx
        let p' : TreeNode K := ⟨(s', p.1.2 ++ [y]), R, hRK, hp'1, hp'2⟩
        have hchild : TreeChild p' p := by
          refine ⟨?_, ?_, y, rfl, fun z hz => ?_⟩
          · rw [List.prefix_iff_eq_take]
            apply List.ext_getElem
            · change p.1.1.length = (s'.take p.1.1.length).length
              rw [List.length_take, hs'len]
              omega
            · intro k hk1 hk2
              simp only [List.getElem_take]
              rw [← hp1 k hk1, hp'1 k (by rw [hs'len]; omega)]
          · rw [hs'len]; omega
          · rw [hplast] at hz
            cases hz
            rw [hs'len]; omega
        have hlast' : p'.1.2.getLast? = some y := by
          simp [p']
        have hy_le : IsWellFounded.rank (RelOf R) y ≤ IsWellFounded.rank (@TreeChild K) p' :=
          ih y hyx p' hp'1 hp'2 hlast'
        exact Order.succ_le_of_lt (lt_of_le_of_lt hy_le (IsWellFounded.rank_lt_of_rel hchild))
      · have : IsEmpty { y // RelOf R y x } := not_nonempty_iff.mp hne
        rw [show (⨆ b : { y // RelOf R y x }, Order.succ (IsWellFounded.rank (RelOf R) b.1)) = 0 from
          ciSup_of_empty _]
        exact zero_le
  have hrank_lt : ∀ x : ℕ, IsWellFounded.rank (RelOf R) x < ρ := by
    intro x
    let px : TreeNode K :=
      ⟨([], [x]), ⟨R, hRK, ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), List.isChain_singleton x⟩⟩⟩
    have := hle_node x px (fun _ hk => absurd hk (Nat.not_lt_zero _)) (List.isChain_singleton x) rfl
    exact lt_of_le_of_lt this (hρbound px)
  by_contra hlt
  rw [not_le] at hlt
  let x : ℕ := Ordinal.enum (RelOf R) ⟨ρ, hlt⟩
  have hx := hrank_lt x
  rw [IsWellFounded.rank_eq_typein (RelOf R)] at hx
  have hxe : Ordinal.typein (RelOf R) x = ρ := Ordinal.typein_enum (RelOf R) hlt
  rw [hxe] at hx
  exact lt_irrefl ρ hx

/-! ### Part 3: Uncountable universally null set U ⊆ YSpace -/

lemma card_le_aleph0_of_lt_ord_aleph1 {α : Ordinal.{0}} (h : α < (Cardinal.aleph 1).ord) :
    α.card ≤ Cardinal.aleph0 :=
  Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp h)

noncomputable def equivOfCountableOrd (α : Ordinal.{0}) (h1 : Ordinal.omega0 ≤ α)
    (h2 : α < (Cardinal.aleph 1).ord) : ℕ ≃ α.ToType := by
  have hcard : Cardinal.mk α.ToType = Cardinal.aleph0 := by
    rw [Cardinal.mk_toType]
    apply le_antisymm (card_le_aleph0_of_lt_ord_aleph1 h2)
    have hle := Ordinal.card_le_card h1
    simpa using hle
  exact (Cardinal.eq.mp (by simpa using hcard.symm)).some

noncomputable def repOfOrd (α : Ordinal.{0}) (h1 : Ordinal.omega0 ≤ α)
    (h2 : α < (Cardinal.aleph 1).ord) : YSpace :=
  fun p => decide (equivOfCountableOrd α h1 h2 p.1 < equivOfCountableOrd α h1 h2 p.2)

lemma repOfOrd_mem_WO (α : Ordinal.{0}) (h1 : Ordinal.omega0 ≤ α)
    (h2 : α < (Cardinal.aleph 1).ord) :
    repOfOrd α h1 h2 ∈ WO := by
  let e := equivOfCountableOrd α h1 h2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x; simp [repOfOrd]
  · intro x y z hxy hyz
    simp only [repOfOrd, decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  · intro x y hne
    simp only [repOfOrd, decide_eq_true_eq]
    exact lt_or_gt_of_ne (e.injective.ne hne)
  · have hwf : WellFounded (InvImage (· < ·) e) := InvImage.wf e wellFounded_lt
    convert hwf using 1
    ext a b
    simp [RelOf, repOfOrd, e, InvImage]

lemma type_repOfOrd (α : Ordinal.{0}) (h1 : Ordinal.omega0 ≤ α)
    (h2 : α < (Cardinal.aleph 1).ord) :
    @Ordinal.type ℕ (RelOf (repOfOrd α h1 h2)) (isWellOrder_of_mem_WO (repOfOrd_mem_WO α h1 h2)) = α := by
  let _ : IsWellOrder ℕ (RelOf (repOfOrd α h1 h2)) := isWellOrder_of_mem_WO (repOfOrd_mem_WO α h1 h2)
  let e := equivOfCountableOrd α h1 h2
  let iso : RelIso (RelOf (repOfOrd α h1 h2)) ((· < ·) : α.ToType → α.ToType → Prop) :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [RelOf, repOfOrd, e] }
  rw [Ordinal.type_eq.mpr ⟨iso⟩, Ordinal.type_toType]

def encodeOrd (α : Ordinal.{0}) (b : Bool) : Ordinal.{0} :=
  Ordinal.omega0 * (1 + α) + (if b then 1 else 0)

lemma omega0_le_encodeOrd (α : Ordinal.{0}) (b : Bool) :
    Ordinal.omega0 ≤ encodeOrd α b := by
  unfold encodeOrd
  calc Ordinal.omega0 = Ordinal.omega0 * 1 := (mul_one _).symm
    _ ≤ Ordinal.omega0 * (1 + α) := by
          gcongr
          exact le_self_add
    _ ≤ Ordinal.omega0 * (1 + α) + (if b then 1 else 0) := le_self_add

lemma encodeOrd_lt_omega1 {α : Ordinal.{0}} (hα : α < (Cardinal.aleph 1).ord) (b : Bool) :
    encodeOrd α b < (Cardinal.aleph 1).ord := by
  rw [Cardinal.lt_ord]
  unfold encodeOrd
  have h1 : α.card ≤ Cardinal.aleph0 := card_le_aleph0_of_lt_ord_aleph1 hα
  have h2 : (Ordinal.omega0 * (1 + α) + (if b then 1 else 0)).card ≤ Cardinal.aleph0 := by
    calc (Ordinal.omega0 * (1 + α) + (if b then 1 else 0)).card
        = Cardinal.aleph0 * (1 + α.card) + (if b then (1 : Cardinal) else 0) := by
            simp [Ordinal.card_add, Ordinal.card_mul]
            split_ifs <;> simp
      _ ≤ Cardinal.aleph0 * (1 + Cardinal.aleph0) + 1 := by
            gcongr
            split_ifs <;> simp
      _ ≤ Cardinal.aleph0 := by simp
  exact lt_of_le_of_lt h2 (by simp)

lemma encodeOrd_injective : Function.Injective (fun p : Ordinal.{0} × Bool => encodeOrd p.1 p.2) := by
  rintro ⟨α₁, b₁⟩ ⟨α₂, b₂⟩ h
  have hlt : ∀ a c d₁ d₂, a < c → encodeOrd a d₁ < encodeOrd c d₂ := by
    intro a c d₁ d₂ hac
    unfold encodeOrd
    have hstep1 : Ordinal.omega0 * (1 + a) + (if d₁ then 1 else 0) ≤ Ordinal.omega0 * (1 + a) + 1 := by
      gcongr; split_ifs <;> simp
    have hstep2 : Ordinal.omega0 * (1 + a) + 1 < Ordinal.omega0 * (1 + a) + Ordinal.omega0 :=
      add_lt_add_right Ordinal.one_lt_omega0 _
    have hstep3 : Ordinal.omega0 * (1 + a) + Ordinal.omega0 = Ordinal.omega0 * ((1 + a) + 1) := by
      symm; rw [mul_add, mul_one]
    have hstep4 : Ordinal.omega0 * ((1 + a) + 1) ≤ Ordinal.omega0 * (1 + c) := by
      have hle : (1 + a) + 1 ≤ 1 + c := by
        rw [add_assoc]
        gcongr
        rw [← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt hac
      gcongr
    exact (hstep1.trans_lt hstep2).trans_le (hstep3.le.trans (hstep4.trans le_self_add))
  have hα : α₁ = α₂ := by
    rcases lt_trichotomy α₁ α₂ with h1 | h1 | h1
    · exact absurd h (ne_of_lt (hlt α₁ α₂ b₁ b₂ h1))
    · exact h1
    · exact absurd h.symm (ne_of_lt (hlt α₂ α₁ b₂ b₁ h1))
  subst hα
  dsimp only [encodeOrd] at h
  have hb : (if b₁ then (1 : Ordinal.{0}) else 0) = (if b₂ then 1 else 0) :=
    add_left_cancel h
  cases b₁ <;> cases b₂ <;> simp at hb ⊢

noncomputable def fU (p : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } × Bool) : YSpace :=
  repOfOrd (encodeOrd p.1.1 p.2) (omega0_le_encodeOrd p.1.1 p.2) (encodeOrd_lt_omega1 p.1.2 p.2)

lemma fU_mem_WO (p : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } × Bool) : fU p ∈ WO :=
  repOfOrd_mem_WO _ _ _

lemma type_fU (p : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } × Bool) :
    @Ordinal.type ℕ (RelOf (fU p)) (isWellOrder_of_mem_WO (fU_mem_WO p)) = encodeOrd p.1.1 p.2 :=
  type_repOfOrd _ _ _

lemma fU_injective : Function.Injective fU := by
  intro p q hpq
  have h1 : @Ordinal.type ℕ (RelOf (fU p)) (isWellOrder_of_mem_WO (fU_mem_WO p)) =
      @Ordinal.type ℕ (RelOf (fU q)) (isWellOrder_of_mem_WO (fU_mem_WO q)) := by
    congr 1
    exact congrArg RelOf hpq
  rw [type_fU p, type_fU q] at h1
  have hpair := encodeOrd_injective (a₁ := (p.1.1, p.2)) (a₂ := (q.1.1, q.2)) h1
  cases p; cases q
  simp only [Prod.mk.injEq] at hpair ⊢
  exact ⟨Subtype.ext hpair.1, hpair.2⟩

def USet : Set YSpace := Set.range fU

lemma USet_sub_WO : USet ⊆ WO := by
  rintro _ ⟨p, rfl⟩
  exact fU_mem_WO p

lemma countable_Iic_lt_omega1 (ρ : Ordinal.{0}) (hρ : ρ < (Cardinal.aleph 1).ord) :
    ({ a : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } | a.1 ≤ ρ }).Countable := by
  let e : Set.Iio (Order.succ ρ) ≃o (Order.succ ρ).ToType := Ordinal.ToType.mk
  have hcnt : Countable (Order.succ ρ).ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact card_le_aleph0_of_lt_ord_aleph1
      ((Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hρ)
  let g : { a : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } // a.1 ≤ ρ } → (Order.succ ρ).ToType :=
    fun x => e ⟨x.1.1, Order.lt_succ_of_le x.2⟩
  have hg : Function.Injective g := fun a b h => by
    have h1 : (⟨a.1.1, Order.lt_succ_of_le a.2⟩ : Set.Iio (Order.succ ρ)) =
        ⟨b.1.1, Order.lt_succ_of_le b.2⟩ := e.injective h
    have h2 : a.1.1 = b.1.1 := congrArg (fun z : Set.Iio (Order.succ ρ) => z.1) h1
    exact Subtype.ext (Subtype.ext h2)
  exact Set.countable_coe_iff.mp hg.countable

lemma USet_inter_closed_countable {K : Set YSpace} (hKc : IsClosed K) (hKW : K ⊆ WO) :
    (USet ∩ K).Countable := by
  obtain ⟨ρ, hρlt, hρbound⟩ := boundedness_closed_WO hKc hKW
  let S : Set { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } := { a | a.1 ≤ ρ }
  have hS_cnt : S.Countable := countable_Iic_lt_omega1 ρ hρlt
  have hsub : USet ∩ K ⊆ fU '' (S ×ˢ Set.univ) := by
    rintro y ⟨⟨⟨a, b⟩, rfl⟩, hyK⟩
    refine ⟨(a, b), ⟨?_, trivial⟩, rfl⟩
    have htype : @Ordinal.type ℕ (RelOf (fU (a, b))) (isWellOrder_of_mem_WO (hKW hyK)) =
        encodeOrd a.1 b := type_fU (a, b)
    have hle : encodeOrd a.1 b ≤ ρ := htype ▸ hρbound _ hyK
    have ha_le : a.1 ≤ encodeOrd a.1 b := by
      unfold encodeOrd
      calc a.1 ≤ 1 + a.1 := le_add_self
        _ = 1 * (1 + a.1) := (one_mul _).symm
        _ ≤ Ordinal.omega0 * (1 + a.1) := by
              gcongr
              exact le_of_lt Ordinal.one_lt_omega0
        _ ≤ Ordinal.omega0 * (1 + a.1) + (if b then 1 else 0) := le_self_add
    exact ha_le.trans hle
  exact ((hS_cnt.prod Set.countable_univ).image fU).mono hsub

lemma USet_universally_null [MeasurableSpace YSpace] [BorelSpace YSpace]
    (μ : Measure YSpace) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    μ USet = 0 := by
  have : PolishSpace YSpace := polishSpace_YSpace
  have hWO : NullMeasurableSet WO μ := nullMeasurableSet_WO μ
  obtain ⟨M', hM'm, hM'ae⟩ := hWO
  let N := toMeasurable μ (M' \ WO)
  have hNm : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN0 : μ N = 0 := by
    rw [measure_toMeasurable]
    exact (ae_eq_set.mp hM'ae).2
  let M := M' \ N
  have hMm : MeasurableSet M := hM'm.diff hNm
  have hMsub : M ⊆ WO := fun x ⟨hxM', hxN⟩ => by
    by_contra hxWO
    exact hxN (subset_toMeasurable μ (M' \ WO) ⟨hxM', hxWO⟩)
  have hWOdiff : μ (WO \ M) = 0 := by
    have hsub : WO \ M ⊆ (WO \ M') ∪ N := by
      intro x ⟨hxW, hxM⟩
      by_cases hxM' : x ∈ M'
      · right
        by_contra hxN
        exact hxM ⟨hxM', hxN⟩
      · left; exact ⟨hxW, hxM'⟩
    exact measure_mono_null hsub (measure_union_null (ae_eq_set.mp hM'ae).1 hN0)
  have hstep : ∀ n : ℕ, ∃ K, IsCompact K ∧ K ⊆ M ∧ μ M - (1 : ℝ≥0∞) / (n + 1) ≤ μ K := by
    intro n
    by_cases hM0 : μ M = 0
    · exact ⟨∅, isCompact_empty, empty_subset _, by simp [hM0]⟩
    · have hne : μ M ≠ ⊤ := measure_ne_top μ M
      have hlt : μ M - (1 : ℝ≥0∞) / (n + 1) < μ M := by
        apply ENNReal.sub_lt_self hne hM0; simp
      obtain ⟨K, hKM, hKcpt, hKgt⟩ :=
        hMm.exists_lt_isCompact_of_ne_top hne hlt
      exact ⟨K, hKcpt, hKM, le_of_lt hKgt⟩
  choose K hKcpt hKM hKge using hstep
  let C := ⋃ n, K n
  have hCsub : C ⊆ M := iUnion_subset hKM
  have hCm : MeasurableSet C := MeasurableSet.iUnion fun n => (hKcpt n).isClosed.measurableSet
  have hMC : μ (M \ C) = 0 := by
    have hCeq : μ C = μ M := by
      apply le_antisymm (measure_mono hCsub)
      have hle : ∀ n : ℕ, μ M - (1 : ℝ≥0∞) / (n + 1) ≤ μ C := fun n =>
        (hKge n).trans (measure_mono (subset_iUnion K n))
      exact le_of_tendsto (tendsto_sub_inv_nat (μ M) (measure_ne_top μ M)) (Eventually.of_forall hle)
    rw [measure_sdiff hCsub hCm.nullMeasurableSet (measure_ne_top μ C), hCeq, tsub_self]
  have hUC_cnt : (USet ∩ C).Countable := by
    rw [show USet ∩ C = ⋃ n, USet ∩ K n by simp [C, inter_iUnion]]
    exact countable_iUnion fun n =>
      USet_inter_closed_countable (hKcpt n).isClosed ((hKM n).trans hMsub)
  have hUC0 : μ (USet ∩ C) = 0 := hUC_cnt.measure_zero μ
  have hUsub : USet ⊆ (USet ∩ C) ∪ (M \ C) ∪ (WO \ M) := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inl (Or.inl ⟨hx, hxC⟩)
    · by_cases hxM : x ∈ M
      · exact Or.inl (Or.inr ⟨hxM, hxC⟩)
      · exact Or.inr ⟨USet_sub_WO hx, hxM⟩
  exact measure_mono_null hUsub (measure_union_null (measure_union_null hUC0 hMC) hWOdiff)

/-! ### Part 4: Constructing X, mX, s and finishing mo-453229 -/

abbrev XSpace : Type := USet

def mXSpace : MeasurableSpace XSpace where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl s hs := by
    rcases hs with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  measurableSet_iUnion f hf := by
    by_cases h : ∀ n, (f n).Countable
    · exact Or.inl (countable_iUnion h)
    · push Not at h
      obtain ⟨n, hn⟩ := h
      have hnc : (f n)ᶜ.Countable := (hf n).resolve_left hn
      refine Or.inr (hnc.mono ?_)
      intro x hx
      simp only [mem_compl_iff, mem_iUnion] at hx ⊢
      exact fun hfx => hx ⟨n, hfx⟩

def ASet : Set XSpace :=
  { x | ∃ α : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord }, fU (α, true) = x.1 }

lemma uncountable_omega1 : ¬ Countable { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } := by
  intro hc
  let e : Set.Iio (Cardinal.aleph 1).ord ≃o ((Cardinal.aleph 1).ord).ToType := Ordinal.ToType.mk
  have hcIio : Countable (Set.Iio (Cardinal.aleph 1).ord) := hc
  have hcnt : Countable ((Cardinal.aleph 1).ord).ToType := e.symm.injective.countable
  have hle : Cardinal.mk ((Cardinal.aleph 1).ord).ToType ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact not_le_of_gt (by simp : Cardinal.aleph0 < Cardinal.aleph 1) hle

lemma ASet_not_countable : ¬ ASet.Countable := by
  intro hc
  apply uncountable_omega1
  let g : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } → ASet :=
    fun α => ⟨⟨fU (α, true), ⟨(α, true), rfl⟩⟩, ⟨α, rfl⟩⟩
  have hg : Function.Injective g := fun a b hab => by
    have h1 : fU (a, true) = fU (b, true) := congrArg (fun z => z.1.1) hab
    exact (Prod.mk.inj (fU_injective h1)).1
  have : Countable ASet := hc.to_subtype
  exact hg.countable

lemma ASet_compl_not_countable : ¬ ASetᶜ.Countable := by
  intro hc
  apply uncountable_omega1
  let g : { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord } → (ASetᶜ : Set XSpace) :=
    fun α => ⟨⟨fU (α, false), ⟨(α, false), rfl⟩⟩, by
      rintro ⟨β, hβ⟩
      have hβ' : fU (β, true) = fU (α, false) := hβ
      have := (Prod.mk.inj (fU_injective hβ')).2
      exact Bool.noConfusion this⟩
  have hg : Function.Injective g := fun a b hab => by
    have h1 : fU (a, false) = fU (b, false) := congrArg (fun z => z.1.1) hab
    exact (Prod.mk.inj (fU_injective h1)).1
  have : Countable (ASetᶜ : Set XSpace) := hc.to_subtype
  exact hg.countable

lemma nu0_iUnion :
    ∀ ⦃f : ℕ → Set XSpace⦄, (∀ i, @MeasurableSet XSpace mXSpace (f i)) →
      Pairwise (Function.onFun Disjoint f) →
      @ite ℝ≥0∞ (⋃ i, f i).Countable (Classical.propDecidable _) 0 1 =
        ∑' i, @ite ℝ≥0∞ (f i).Countable (Classical.propDecidable _) 0 1 := by
  intro f hfm hdisj
  by_cases hall : ∀ n, (f n).Countable
  · have hu : (⋃ n, f n).Countable := countable_iUnion hall
    simp [hu, hall]
  · push Not at hall
    obtain ⟨n₀, hn₀⟩ := hall
    have hother : ∀ n, n ≠ n₀ → (f n).Countable := by
      intro n hne
      have hc0 : (f n₀)ᶜ.Countable := (hfm n₀).resolve_left hn₀
      exact hc0.mono (fun x hx hxn0 => (Set.disjoint_left.mp (hdisj hne) hx) hxn0)
    have hu : ¬ (⋃ n, f n).Countable := fun h => hn₀ (h.mono (subset_iUnion f n₀))
    simp only [hu, ↓reduceIte]
    rw [tsum_eq_single n₀]
    · simp [hn₀]
    · intro n hne; simp [hother n hne]

noncomputable def nu0 : @Measure XSpace mXSpace :=
  @Measure.ofMeasurable XSpace mXSpace
    (fun s _ => @ite ℝ≥0∞ s.Countable (Classical.propDecidable _) 0 1)
    (by simp)
    nu0_iUnion

lemma nu0_apply (s : Set XSpace) (hs : @MeasurableSet XSpace mXSpace s) :
    @Measure.toOuterMeasure XSpace mXSpace nu0 s =
      @ite ℝ≥0∞ s.Countable (Classical.propDecidable _) 0 1 :=
  @Measure.ofMeasurable_apply XSpace mXSpace
    (fun s _ => @ite ℝ≥0∞ s.Countable (Classical.propDecidable _) 0 1)
    (by simp) nu0_iUnion s hs

lemma isFiniteMeasure_nu0 : @IsFiniteMeasure XSpace mXSpace nu0 := by
  let _ : MeasurableSpace XSpace := mXSpace
  constructor
  have h1 := nu0_apply Set.univ MeasurableSet.univ
  change nu0 Set.univ < ⊤
  rw [show nu0 Set.univ = @ite ℝ≥0∞ (Set.univ : Set XSpace).Countable (Classical.propDecidable _) 0 1 from h1]
  split_ifs <;> simp

lemma not_nullMeasurable_ASet : ¬ @NullMeasurableSet XSpace mXSpace ASet nu0 := by
  let _ : MeasurableSpace XSpace := mXSpace
  rintro ⟨B, hBm, hBae⟩
  let N := toMeasurable nu0 (ASet \ B) ∪ toMeasurable nu0 (B \ ASet)
  have hNm : MeasurableSet N :=
    (measurableSet_toMeasurable nu0 _).union (measurableSet_toMeasurable nu0 _)
  have hN0 : nu0 N = 0 := by
    have h1 : nu0 (toMeasurable nu0 (ASet \ B)) = 0 := by
      rw [measure_toMeasurable]; exact (ae_eq_set.mp hBae).1
    have h2 : nu0 (toMeasurable nu0 (B \ ASet)) = 0 := by
      rw [measure_toMeasurable]; exact (ae_eq_set.mp hBae).2
    exact measure_union_null h1 h2
  have hNcnt : N.Countable := by
    by_contra hNc
    have hval := nu0_apply N hNm
    change nu0 N = _ at hval
    rw [hval, if_neg hNc] at hN0
    exact one_ne_zero hN0
  rcases hBm with hBcnt | hBccnt
  · apply ASet_not_countable
    refine (hBcnt.union hNcnt).mono fun x hx => ?_
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (Or.inl (subset_toMeasurable nu0 (ASet \ B) ⟨hx, hxB⟩))
  · apply ASet_compl_not_countable
    refine (hBccnt.union hNcnt).mono fun x hx => ?_
    by_cases hxB : x ∈ B
    · exact Or.inr (Or.inr (subset_toMeasurable nu0 (B \ ASet) ⟨hxB, hx⟩))
    · exact Or.inl hxB

def SSet : Set (XSpace × YSpace) := { p | p.1.1 = p.2 ∧ p.1 ∈ ASet }

lemma fst_image_SSet : Prod.fst '' SSet = ASet := by
  ext x
  simp only [mem_image, SSet, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x', y⟩, ⟨_, hx'⟩, rfl⟩; exact hx'
  · intro hx; exact ⟨(x, x.1), ⟨rfl, hx⟩, rfl⟩

lemma countable_of_disjoint_pos_measure {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : ι → Set α)
    (hSm : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (Function.onFun Disjoint S)) :
    { i : ι | 0 < μ (S i) }.Countable := by
  have hsub : { i : ι | 0 < μ (S i) } =
      ⋃ n : ℕ, { i : ι | (1 : ℝ≥0∞) / (n + 1) ≤ μ (S i) } := by
    ext i
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hi
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hi)
      refine ⟨n, le_of_lt (lt_of_le_of_lt ?_ hn)⟩
      rw [one_div]
      exact ENNReal.inv_le_inv.mpr (by norm_cast; omega)
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1) := by
        rw [one_div]
        exact ENNReal.inv_pos.mpr (by simp)
      exact lt_of_lt_of_le hpos hn
  rw [hsub]
  refine countable_iUnion fun n => ?_
  by_contra hinf
  have hinf' : { i : ι | (1 : ℝ≥0∞) / (n + 1) ≤ μ (S i) }.Infinite :=
    fun hfin => hinf hfin.countable
  obtain ⟨M, hMlt⟩ := ENNReal.exists_nat_gt (measure_ne_top μ Set.univ)
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq (M * (n + 1))
  have hFdisj : Set.PairwiseDisjoint (F : Set ι) S :=
    fun a _ b _ hab => hdisj hab
  have hsum : ∑ i ∈ F, μ (S i) ≤ μ Set.univ := by
    rw [← measure_biUnion_finset hFdisj fun i _ => hSm i]
    exact measure_mono (subset_univ _)
  have hcancel : ((n : ℝ≥0∞) + 1) * ((1 : ℝ≥0∞) / (n + 1)) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp)
  have hlower : (M : ℝ≥0∞) ≤ ∑ i ∈ F, μ (S i) := by
    calc (M : ℝ≥0∞) = (M * (n + 1) : ℕ) * ((1 : ℝ≥0∞) / (n + 1)) := by
            push_cast
            rw [mul_assoc, hcancel, mul_one]
      _ = ∑ _i ∈ F, ((1 : ℝ≥0∞) / (n + 1)) := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, μ (S i) := Finset.sum_le_sum fun i hi => hFsub hi
  exact not_lt_of_ge (hlower.trans hsum) hMlt

lemma nullMeasurableSet_SSet :
    letI : MeasurableSpace XSpace := mXSpace
    letI : MeasurableSpace YSpace := borel YSpace
    ∀ μ : Measure (XSpace × YSpace), IsFiniteMeasure μ → NullMeasurableSet SSet μ := by
  let _ : MeasurableSpace XSpace := mXSpace
  let _ : MeasurableSpace YSpace := borel YSpace
  have : BorelSpace YSpace := ⟨rfl⟩
  intro μ hμ
  have hsingleX : ∀ x : XSpace, MeasurableSet ({x} : Set XSpace) := fun x =>
    Or.inl (countable_singleton x)
  let C : Set XSpace := { x | 0 < μ ({x} ×ˢ Set.univ) }
  have hCcnt : C.Countable :=
    countable_of_disjoint_pos_measure μ (fun x : XSpace => ({x} : Set XSpace) ×ˢ Set.univ)
      (fun x => (hsingleX x).prod MeasurableSet.univ)
      (fun a b hab => by
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨u, v⟩ ⟨ha, _⟩ ⟨hb, _⟩
        exact hab (ha.symm.trans hb))
  let s1 : Set (XSpace × YSpace) := SSet ∩ (C ×ˢ Set.univ)
  let s2 : Set (XSpace × YSpace) := SSet ∩ (Cᶜ ×ˢ Set.univ)
  have hs_eq : SSet = s1 ∪ s2 := by
    ext ⟨x, y⟩
    constructor
    · intro h
      by_cases hx : x ∈ C
      · exact Or.inl ⟨h, hx, trivial⟩
      · exact Or.inr ⟨h, hx, trivial⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hs1 : NullMeasurableSet s1 μ := by
    have hs1_cnt : s1.Countable := by
      have hsub : s1 ⊆ (fun x : XSpace => (x, x.1)) '' C := by
        rintro ⟨x, y⟩ ⟨⟨hxy, _⟩, hxC, _⟩
        exact ⟨x, hxC, Prod.ext rfl hxy⟩
      exact (hCcnt.image _).mono hsub
    have hs1_m : MeasurableSet s1 := by
      rw [← biUnion_of_singleton s1]
      refine MeasurableSet.biUnion hs1_cnt fun p _ => ?_
      have heq : ({p} : Set (XSpace × YSpace)) = {p.1} ×ˢ {p.2} := by
        ext ⟨a, b⟩
        exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
          fun ⟨h1, h2⟩ => Prod.ext h1 h2⟩
      rw [heq]
      exact (hsingleX p.1).prod (measurableSet_singleton p.2)
    exact hs1_m.nullMeasurableSet
  have hs2 : NullMeasurableSet s2 μ := by
    let μ' : Measure (XSpace × YSpace) := μ.restrict (Cᶜ ×ˢ Set.univ)
    let lam : Measure YSpace := μ'.map Prod.snd
    have : IsFiniteMeasure μ' := inferInstance
    have : IsFiniteMeasure lam := Measure.isFiniteMeasure_map μ' Prod.snd
    let K : Set YSpace := { y | 0 < lam {y} }
    have hKcnt : K.Countable :=
      countable_of_disjoint_pos_measure lam (fun y : YSpace => ({y} : Set YSpace))
        (fun y => measurableSet_singleton y)
        (fun a b hab => disjoint_singleton.mpr hab)
    let lamc : Measure YSpace := lam.restrict Kᶜ
    have : IsFiniteMeasure lamc := inferInstance
    have : NullSingletonClass lamc := by
      constructor
      intro y
      rw [Measure.restrict_apply (measurableSet_singleton y)]
      by_cases hyK : y ∈ K
      · have hempty : ({y} ∩ Kᶜ : Set YSpace) = ∅ := by
          ext z
          exact ⟨fun ⟨hz1, hz2⟩ => hz2 (hz1 ▸ hyK), False.elim⟩
        rw [hempty, measure_empty]
      · have h0 : lam {y} = 0 := by
          by_contra hne
          exact hyK (pos_iff_ne_zero.mpr hne)
        exact measure_mono_null inter_subset_left h0
    have hU0 : lamc USet = 0 := USet_universally_null lamc
    obtain ⟨N, hUN, hNm, hN0⟩ := exists_measurable_superset_of_null hU0
    have hKm : MeasurableSet K := hKcnt.measurableSet
    have hNK_zero : lam (N \ K) = 0 := by
      rw [Measure.restrict_apply hNm] at hN0
      simpa [Set.sdiff_eq] using hN0
    have hprod1 : μ (Cᶜ ×ˢ (N \ K)) = 0 := by
      have h1 : lam (N \ K) = μ' (Prod.snd ⁻¹' (N \ K)) :=
        Measure.map_apply measurable_snd (hNm.diff hKm)
      rw [h1, Measure.restrict_apply (measurable_snd (hNm.diff hKm))] at hNK_zero
      have heq : Prod.snd ⁻¹' (N \ K) ∩ (Cᶜ ×ˢ Set.univ) = Cᶜ ×ˢ (N \ K) := by
        ext ⟨a, b⟩
        exact ⟨fun ⟨hb, ha, _⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨hb, ha, trivial⟩⟩
      rwa [heq] at hNK_zero
    let K' : Set XSpace := { x | x.1 ∈ K } \ C
    have hK'cnt : K'.Countable :=
      (hKcnt.preimage Subtype.val_injective).mono sdiff_subset
    have hprod2 : μ (K' ×ˢ Set.univ) = 0 := by
      have heq : K' ×ˢ (Set.univ : Set YSpace) = ⋃ x ∈ K', ({x} : Set XSpace) ×ˢ (Set.univ : Set YSpace) := by
        ext ⟨a, b⟩
        exact ⟨fun ⟨ha, _⟩ => mem_biUnion ha ⟨rfl, trivial⟩,
          fun h => by
            rcases mem_iUnion₂.mp h with ⟨x, hx, ha, _⟩
            exact ⟨ha ▸ hx, trivial⟩⟩
      rw [heq]
      refine (measure_biUnion_null_iff hK'cnt).mpr fun x hx => ?_
      have hxC : x ∉ C := hx.2
      by_contra hne
      exact hxC (pos_iff_ne_zero.mpr hne)
    have hs2_sub : s2 ⊆ (Cᶜ ×ˢ (N \ K)) ∪ (K' ×ˢ Set.univ) := by
      rintro ⟨x, y⟩ ⟨⟨hxy, _⟩, hxCc, _⟩
      dsimp only at hxy hxCc
      by_cases hyK : y ∈ K
      · right
        exact ⟨⟨hxy.symm ▸ hyK, hxCc⟩, trivial⟩
      · left
        exact ⟨hxCc, hUN (hxy ▸ x.2), hyK⟩
    exact NullMeasurableSet.of_null (measure_mono_null hs2_sub (measure_union_null hprod1 hprod2))
  rw [hs_eq]
  exact hs1.union hs2

end OMA.P_mo_453229

theorem OMA.solution : type_of% @OMA.S_mo_453229.main := by
  refine ⟨OMA.P_mo_453229.XSpace, OMA.P_mo_453229.YSpace, OMA.P_mo_453229.mXSpace,
    inferInstance, OMA.P_mo_453229.polishSpace_YSpace, OMA.P_mo_453229.SSet,
    OMA.P_mo_453229.nullMeasurableSet_SSet, ?_⟩
  intro h
  have := h OMA.P_mo_453229.nu0 OMA.P_mo_453229.isFiniteMeasure_nu0
  rw [OMA.P_mo_453229.fst_image_SSet] at this
  exact OMA.P_mo_453229.not_nullMeasurable_ASet this
