import OMAStatements.S_mo_327801

-- Problem: Is there any quasi-compact space which is not a quotient of any compact Hausdorff space?
-- Upstream: formal-conjectures statements/mo-327801.lean:0 (declaration OMA.S_mo_327801.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

universe u

private abbrev Y := ℕ → Bool
private abbrev X := Option Y

private def cocountableOpen (U : Set X) : Prop :=
  U = Set.univ ∨ (none ∉ U ∧ (U = ∅ ∨ ((Option.some ⁻¹' U)ᶜ : Set Y).Countable))

private abbrev topX : TopologicalSpace X where
  IsOpen := cocountableOpen
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | ⟨hs_none, rfl | hs_cnt⟩
    · simpa using ht
    · right; exact ⟨by simp, Or.inl (Set.empty_inter _)⟩
    · rcases ht with rfl | ⟨ht_none, rfl | ht_cnt⟩
      · exact (Set.inter_univ s).symm ▸ Or.inr ⟨hs_none, Or.inr hs_cnt⟩
      · right; exact ⟨by simp, Or.inl (Set.inter_empty _)⟩
      · right
        refine ⟨fun h => hs_none h.1, Or.inr ?_⟩
        have heq : (Option.some ⁻¹' (s ∩ t))ᶜ = (Option.some ⁻¹' s)ᶜ ∪ (Option.some ⁻¹' t)ᶜ := by
          ext y
          simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_union]
          tauto
        rw [heq]
        exact hs_cnt.union ht_cnt
  isOpen_sUnion S hS := by
    by_cases huniv : ∃ s ∈ S, s = Set.univ
    · rcases huniv with ⟨s, hsS, rfl⟩
      left
      ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      exact ⟨Set.univ, hsS, trivial⟩
    · right
      have hnone : none ∉ ⋃₀ S := by
        rintro ⟨s, hsS, hs_none⟩
        rcases hS s hsS with rfl | ⟨hno, _⟩
        · exact huniv ⟨Set.univ, hsS, rfl⟩
        · exact hno hs_none
      refine ⟨hnone, ?_⟩
      by_cases hempty : ⋃₀ S = ∅
      · exact Or.inl hempty
      · right
        obtain ⟨x, s, hsS, hxs⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        rcases hS s hsS with rfl | ⟨_, hs_emp | hs_cnt⟩
        · exact False.elim (huniv ⟨Set.univ, hsS, rfl⟩)
        · rw [hs_emp] at hxs; exact False.elim hxs
        · refine hs_cnt.mono ?_
          intro y hy hyU
          exact hy ⟨s, hsS, hyU⟩

theorem OMA.solution : type_of% @OMA.S_mo_327801.main := by
  letI : TopologicalSpace X := topX
  refine ⟨X, topX, ?_, ?_⟩
  · refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
    intro ι U hU hcov
    have hmem : (none : X) ∈ ⋃ i, U i := hcov (Set.mem_univ none)
    rcases Set.mem_iUnion.mp hmem with ⟨i₀, hi₀⟩
    have hU₀ : U i₀ = Set.univ := by
      rcases hU i₀ with h | ⟨hno, _⟩
      · exact h
      · exact False.elim (hno hi₀)
    refine ⟨{i₀}, ?_⟩
    intro x _
    simp only [Finset.mem_singleton, Set.mem_iUnion, exists_prop, exists_eq_left]
    rw [hU₀]
    trivial
  · intro K _ _ _ q hq
    have hY_uncountable : ¬ (Set.univ : Set Y).Countable := by
      intro hcnt
      have : Countable (Set.univ : Set Y) := hcnt.to_subtype
      have : Countable Y := Countable.of_equiv (Set.univ : Set Y) (Equiv.Set.univ Y)
      have hsurj : ∃ f : ℕ → Y, Function.Surjective f :=
        exists_surjective_nat Y
      rcases hsurj with ⟨f, hf⟩
      let d : Y := fun n => !(f n n)
      rcases hf d with ⟨m, hm⟩
      have h1 := congrFun hm m
      simp only [d] at h1
      cases h2 : f m m <;> simp [h2] at h1
    -- U0 = range some is open in X
    let U₀ : Set X := Set.range Option.some
    have hU₀_open : IsOpen U₀ := by
      right
      refine ⟨?_, Or.inr ?_⟩
      · rintro ⟨y, hy⟩; exact Option.some_ne_none y hy
      · have heq : (Option.some ⁻¹' U₀)ᶜ = (∅ : Set Y) := by
          ext y; simp [U₀]
        rw [heq]
        exact Set.countable_empty
    -- Every compact subset of U₀ is finite
    have hcompact_finite : ∀ C : Set X, IsCompact C → C ⊆ U₀ → C.Finite := by
      intro C hC hCU
      by_contra hinf
      have hC_inf : C.Infinite := hinf
      let f : ℕ ↪ C := hC_inf.natEmbedding
      let g : ℕ → Y := fun n => Classical.choose (hCU (f n).2)
      have hg_spec : ∀ n, Option.some (g n) = (f n).1 := fun n =>
        Classical.choose_spec (hCU (f n).2)
      have hg_inj : Function.Injective g := by
        intro n m hnm
        apply f.injective
        apply Subtype.ext
        rw [← hg_spec n, ← hg_spec m, hnm]
      let O : ℕ → Set X := fun n => Option.some '' (Set.range (fun k : ℕ => g (k + n)))ᶜ
      have hO_open : ∀ n, IsOpen (O n) := by
        intro n
        right
        refine ⟨?_, Or.inr ?_⟩
        · rintro ⟨y, _, hy⟩; exact Option.some_ne_none y hy
        · have heq : (Option.some ⁻¹' O n)ᶜ = Set.range (fun k : ℕ => g (k + n)) := by
            ext y
            simp only [Set.mem_compl_iff, Set.mem_preimage, O, Set.mem_image, Option.some.injEq,
              exists_eq_right, not_not]
          rw [heq]
          exact Set.countable_range _
      have hcov : C ⊆ ⋃ n, O n := by
        intro x hx
        rcases hCU hx with ⟨y, rfl⟩
        by_cases hy : ∃ m : ℕ, g m = y
        · rcases hy with ⟨m, rfl⟩
          refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
          refine ⟨g m, ?_, rfl⟩
          rintro ⟨k, hk⟩
          have := hg_inj hk
          omega
        · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
          refine ⟨y, ?_, rfl⟩
          rintro ⟨k, hk⟩
          exact hy ⟨k, hk⟩
      rcases hC.elim_finite_subcover O hO_open hcov with ⟨t, ht⟩
      let N := t.sup id + 1
      have hmem : (f N).1 ∈ ⋃ n ∈ t, O n := ht (f N).2
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨n, hnt, y, hy, hyeq⟩
      rw [← hg_spec N] at hyeq
      have hyN : y = g N := Option.some.inj hyeq
      rw [hyN] at hy
      have hnN : n ≤ N := le_trans (Finset.le_sup (f := id) hnt) (Nat.le_succ _)
      exact hy ⟨N - n, by dsimp; rw [Nat.sub_add_cancel hnN]⟩
    -- Now show q ⁻¹' {some y₀} is open in K!
    let y₀ : Y := fun _ => false
    have hV_open : IsOpen (q ⁻¹' U₀) := hq.continuous.isOpen_preimage U₀ hU₀_open
    have hpre_open : IsOpen (q ⁻¹' {Option.some y₀}) := by
      rw [isOpen_iff_mem_nhds]
      intro v hv
      have hv_V : v ∈ q ⁻¹' U₀ := by
        change q v ∈ U₀
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hv
        rw [hv]
        exact ⟨y₀, rfl⟩
      have hV_nhds : q ⁻¹' U₀ ∈ nhds v := hV_open.mem_nhds hv_V
      rcases (closed_nhds_basis v).mem_iff.mp hV_nhds with ⟨D, ⟨hD_nhds, hD_closed⟩, hDV⟩
      have hD_compact : IsCompact D := hD_closed.isCompact
      have hqD_compact : IsCompact (q '' D) := hD_compact.image hq.continuous
      have hqD_sub : q '' D ⊆ U₀ := Set.image_subset_iff.mpr hDV
      have hqD_fin : (q '' D).Finite := hcompact_finite (q '' D) hqD_compact hqD_sub
      let F : Set X := (q '' D) \ {Option.some y₀}
      have hF_fin : F.Finite := hqD_fin.diff
      have hF_closed : IsClosed (F ∪ {none}) := by
        rw [← isOpen_compl_iff]
        right
        refine ⟨by simp, Or.inr ?_⟩
        have hsub : (Option.some ⁻¹' (F ∪ {none})ᶜ : Set Y)ᶜ ⊆ Option.some ⁻¹' F := by
          intro y hy
          simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff,
            not_not] at hy
          rcases hy with h | h
          · exact h
          · exact False.elim (Option.some_ne_none y h)
        have hF_pre_cnt : (Option.some ⁻¹' F).Countable :=
          (hF_fin.preimage fun _ _ _ _ h => Option.some.inj h).countable
        exact hF_pre_cnt.mono hsub
      have hqF_closed : IsClosed (q ⁻¹' (F ∪ {none})) :=
        hF_closed.preimage hq.continuous
      have hv_not : v ∉ q ⁻¹' (F ∪ {none}) := by
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, F, Set.mem_diff,
          not_or]
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hv
        rw [hv]
        exact ⟨fun h => h.2 rfl, Option.some_ne_none y₀⟩
      have hmem1 : D ∩ (q ⁻¹' (F ∪ {none}))ᶜ ∈ nhds v :=
        Filter.inter_mem hD_nhds (hqF_closed.isOpen_compl.mem_nhds hv_not)
      refine Filter.mem_of_superset hmem1 ?_
      intro w hw
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      have hqw_in : q w ∈ q '' D := ⟨w, hw.1, rfl⟩
      have hqw_not : q w ∉ F ∪ {none} := hw.2
      by_contra hne
      exact hqw_not (Or.inl ⟨hqw_in, hne⟩)
    -- By quotient map, {some y₀} is open in X
    have hsing_open : IsOpen ({Option.some y₀} : Set X) :=
      hq.isOpen_preimage.mp hpre_open
    rcases hsing_open with huniv | ⟨_, hemp | hcnt⟩
    · have hnone : (none : X) ∈ ({Option.some y₀} : Set X) := by rw [huniv]; trivial
      exact Option.some_ne_none y₀ hnone.symm
    · exact Set.singleton_ne_empty _ hemp
    · have huniv_eq : (Set.univ : Set Y) = (Option.some ⁻¹' {Option.some y₀})ᶜ ∪ {y₀} := by
        ext y
        simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
          Set.mem_singleton_iff, Option.some.injEq, true_iff]
        tauto
      rw [huniv_eq] at hY_uncountable
      exact hY_uncountable (hcnt.union (Set.countable_singleton y₀))
