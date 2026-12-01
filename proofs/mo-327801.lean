import OMAStatements.S_mo_327801

/-!
Let `X = ℝ ∪ {∞}`, where a set is open when it is the whole space, or it avoids `∞` and is empty
or has countable complement in `ℝ`. The only open set containing `∞` is `X`, so `X` is compact.
Every set `{∞} ∪ S` with `S` countable is closed, and no singleton `{y}` with `y` real is open.

Let `q : K → X` be continuous with `K` compact Hausdorff; we show that `q ⁻¹' {y}` is open, so `q`
is not a quotient map. Let `x` be a point with `q x = y`. The preimage of `X ∖ {∞}` is open, so `x`
has a compact neighbourhood `C` inside it.

* `q '' C` is finite. Otherwise choose distinct points `e 0, e 1, …` in `q '' C`. The sets
  `C ∩ q ⁻¹' ({∞} ∪ {e n | n ≥ N})` are closed, nonempty and decreasing, so by compactness they
  have a common point `z`. Since `q z ≠ ∞`, for every `N` the point `q z` is some `e n` with
  `n ≥ N`, which contradicts injectivity of `e`.
* Hence `B = {∞} ∪ (q '' C ∖ {y})` is closed, `x ∉ q ⁻¹' B`, and every point of `C` outside
  `q ⁻¹' B` is mapped to `y`. So `q ⁻¹' {y}` is a neighbourhood of `x`.
-/

namespace MO327801

universe u

/-- The real line with an extra point `inf`. -/
inductive X : Type
  | inf : X
  | of : ℝ → X

instance : TopologicalSpace X where
  IsOpen U := (X.inf ∈ U → U = Set.univ) ∧ (U.Nonempty → {y : ℝ | X.of y ∉ U}.Countable)
  isOpen_univ := ⟨fun _ => rfl, fun _ =>
    Set.Countable.mono (fun y hy => absurd (Set.mem_univ (X.of y)) hy) Set.countable_empty⟩
  isOpen_inter := by
    rintro U V ⟨hU1, hU2⟩ ⟨hV1, hV2⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hU1 h.1, hV1 h.2, Set.inter_self]
    · obtain ⟨z, hzU, hzV⟩ := h
      refine Set.Countable.mono (fun y hy => ?_) ((hU2 ⟨z, hzU⟩).union (hV2 ⟨z, hzV⟩))
      by_contra hcon
      exact hy ⟨not_not.mp fun h1 => hcon (Or.inl h1), not_not.mp fun h2 => hcon (Or.inr h2)⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨U, hUS, hU⟩ := h
      have hUu : U = Set.univ := (hS U hUS).1 hU
      refine Set.eq_univ_of_univ_subset fun z hz => ?_
      rw [← hUu] at hz
      exact ⟨U, hUS, hz⟩
    · obtain ⟨z, U, hUS, hzU⟩ := h
      refine Set.Countable.mono (fun y hy => ?_) ((hS U hUS).2 ⟨z, hzU⟩)
      exact fun hyU => hy ⟨U, hUS, hyU⟩

theorem isOpen_iff (U : Set X) :
    IsOpen U ↔ (X.inf ∈ U → U = Set.univ) ∧ (U.Nonempty → {y : ℝ | X.of y ∉ U}.Countable) :=
  Iff.rfl

instance : CompactSpace X := ⟨by
  refine isCompact_of_finite_subcover fun U hU hcov => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ X.inf))
  have hi' : U i = Set.univ := ((isOpen_iff (U i)).mp (hU i)).1 hi
  refine ⟨{i}, fun x _ => ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, ?_⟩
  rw [hi']
  exact Set.mem_univ x⟩

theorem of_injective : Function.Injective X.of := fun _ _ h => X.of.inj h

theorem isClosed_insert_inf {S : Set X} (hS : S.Countable) : IsClosed (insert X.inf S) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  refine ⟨fun h => absurd (Set.mem_insert X.inf S) h, fun _ => ?_⟩
  refine Set.Countable.mono (fun y hy => ?_) (hS.preimage of_injective)
  have h : X.of y ∈ insert X.inf S := not_not.mp hy
  rcases h with h | h
  · cases h
  · exact h

theorem isOpen_ne_inf : IsOpen {z : X | z ≠ X.inf} := by
  have h : IsClosed (insert X.inf (∅ : Set X)) := isClosed_insert_inf Set.countable_empty
  have e : {z : X | z ≠ X.inf} = (insert X.inf (∅ : Set X))ᶜ := by
    ext z
    constructor
    · intro hz hmem
      rcases hmem with hmem | hmem
      · exact hz hmem
      · exact hmem
    · intro hz hmem
      exact hz (Or.inl hmem)
  rw [e]
  exact h.isOpen_compl

theorem not_isOpen_singleton : ¬ IsOpen ({X.of 0} : Set X) := by
  intro h
  have hc : {y : ℝ | X.of y ∉ ({X.of 0} : Set X)}.Countable :=
    ((isOpen_iff _).mp h).2 ⟨X.of 0, rfl⟩
  refine Cardinal.not_countable_real
    (Set.Countable.mono (fun y _ => ?_) ((Set.countable_singleton (0 : ℝ)).union hc))
  by_cases hy : y = 0
  · exact Or.inl hy
  · exact Or.inr fun hmem => hy (X.of.inj hmem)

theorem finite_image {K : Type u} [TopologicalSpace K] [T2Space K] (q : K → X)
    (hq : Continuous q) (C : Set K) (hC : IsCompact C) (hCG : ∀ c ∈ C, q c ≠ X.inf) :
    (q '' C).Finite := by
  by_contra hinf
  have hinf' : (q '' C).Infinite := hinf
  have hB : ∀ N : ℕ, IsClosed
      (insert X.inf (Set.range fun n : ℕ => ((hinf'.natEmbedding (q '' C)) (n + N) : X))) :=
    fun N => isClosed_insert_inf (Set.countable_range _)
  have hne : (⋂ N : ℕ, C ∩ q ⁻¹' (insert X.inf
      (Set.range fun n : ℕ => ((hinf'.natEmbedding (q '' C)) (n + N) : X)))).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
    · intro N z hz
      refine ⟨hz.1, ?_⟩
      rcases hz.2 with h | ⟨n, hn⟩
      · exact Or.inl h
      · refine Or.inr ⟨n + 1, ?_⟩
        show ((hinf'.natEmbedding (q '' C)) (n + 1 + N) : X) = q z
        rw [← hn]
        show ((hinf'.natEmbedding (q '' C)) (n + 1 + N) : X)
          = ((hinf'.natEmbedding (q '' C)) (n + (N + 1)) : X)
        rw [Nat.add_assoc, Nat.add_comm 1 N]
    · intro N
      obtain ⟨c, hcC, hc⟩ := ((hinf'.natEmbedding (q '' C)) (0 + N)).2
      exact ⟨c, hcC, Or.inr ⟨0, hc.symm⟩⟩
    · exact hC.inter_right ((hB 0).preimage hq)
    · intro N
      exact hC.isClosed.inter ((hB N).preimage hq)
  obtain ⟨z, hz⟩ := hne
  rw [Set.mem_iInter] at hz
  have hzC : z ∈ C := (hz 0).1
  have key : ∀ N : ℕ, ∃ n : ℕ, ((hinf'.natEmbedding (q '' C)) (n + N) : X) = q z := by
    intro N
    rcases (hz N).2 with h | ⟨n, hn⟩
    · exact absurd h (hCG z hzC)
    · exact ⟨n, hn⟩
  obtain ⟨n0, h0⟩ := key 0
  obtain ⟨n1, h1⟩ := key (n0 + 0 + 1)
  have heq : (hinf'.natEmbedding (q '' C)) (n1 + (n0 + 0 + 1))
      = (hinf'.natEmbedding (q '' C)) (n0 + 0) := Subtype.ext (h1.trans h0.symm)
  have hidx := (hinf'.natEmbedding (q '' C)).injective heq
  omega

theorem not_quotient {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (q : K → X) : ¬ Topology.IsQuotientMap q := by
  intro hq
  have hcont : Continuous q := hq.continuous
  apply not_isOpen_singleton
  rw [← hq.isOpen_preimage, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : q x = X.of 0 := hx
  have hG : IsOpen (q ⁻¹' {z : X | z ≠ X.inf}) := isOpen_ne_inf.preimage hcont
  have hxG : x ∈ q ⁻¹' {z : X | z ≠ X.inf} := by
    show q x ≠ X.inf
    rw [hx']
    exact fun h => X.noConfusion h
  obtain ⟨C, hCcomp, hxC, hCG⟩ := exists_compact_subset hG hxG
  have hfin : (q '' C).Finite := finite_image q hcont C hCcomp fun c hc => hCG hc
  have hB : IsClosed (insert X.inf ((q '' C) \ {X.of 0})) :=
    isClosed_insert_inf (hfin.subset Set.sdiff_subset).countable
  have hBpre : IsClosed (q ⁻¹' insert X.inf ((q '' C) \ {X.of 0})) := hB.preimage hcont
  have hxB : x ∉ q ⁻¹' insert X.inf ((q '' C) \ {X.of 0}) := by
    intro h
    have h2 : q x ∈ insert X.inf ((q '' C) \ {X.of 0}) := h
    rw [hx'] at h2
    rcases h2 with h2 | h2
    · exact X.noConfusion h2
    · exact h2.2 rfl
  filter_upwards [mem_interior_iff_mem_nhds.mp hxC, hBpre.isOpen_compl.mem_nhds hxB]
    with w hwC hwB
  by_contra hne
  exact hwB (Or.inr ⟨⟨w, hwC, rfl⟩, hne⟩)

end MO327801

theorem OMA.solution : type_of% @OMA.S_mo_327801.main :=
  ⟨MO327801.X, inferInstance, inferInstance, fun _ _ _ _ q => MO327801.not_quotient q⟩
