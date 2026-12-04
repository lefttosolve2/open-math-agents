import OMAStatements.S_mo_268857
import Mathlib

/-!
A continuous map from a preirreducible space to a Hausdorff space is constant, so maps
`Z × X → Y` are maps `Z → Y`, and the projection `Y × X → Y` is an exponential. The cocountable
real line is irreducible (two nonempty open sets have countable complements), but not core
compact: inside any nonempty open set pick distinct points `a k`, and the increasing open cover by
the sets `W n` avoiding all `a k` with `k ≥ n` has no member containing that open set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  have hne : ∀ s : Set ℝ, sᶜ.Countable → s.Nonempty := by
    intro s hs
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.compl_empty] at hs
    exact Set.not_countable_univ hs
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ Y _ _
    obtain ⟨x₀⟩ : Nonempty X := inferInstance
    have hpre : IsPreirreducible (Set.univ : Set X) := (IrreducibleSpace.isIrreducible_univ X).2
    refine ⟨ContinuousMap.fst, fun Z _ f => ?_⟩
    have hconst : ∀ z x, f (z, x) = f (z, x₀) := by
      intro z x
      by_contra hne
      obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := t2_separation hne
      have h1 : Continuous fun x => f (z, x) := f.continuous.comp (Continuous.prodMk_right z)
      obtain ⟨w, -, hwu, hwv⟩ :=
        hpre _ _ (hu.preimage h1) (hv.preimage h1) ⟨x, trivial, hxu⟩ ⟨x₀, trivial, hxv⟩
      exact Set.disjoint_left.mp huv hwu hwv
    refine ⟨⟨fun z => f (z, x₀), f.continuous.comp (Continuous.prodMk_left x₀)⟩,
      fun z x => (hconst z x).symm, ?_⟩
    intro g hg
    ext z
    exact hg z x₀
  · let _ : TopologicalSpace ℝ := OMA.S_mo_268857.cocountable ℝ
    have hpre : IsPreirreducible (Set.univ : Set ℝ) := by
      rintro u v hu hv ⟨a, -, ha⟩ ⟨b, -, hb⟩
      have hu' : uᶜ.Countable := (show u = ∅ ∨ uᶜ.Countable from hu).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨a, ha⟩)
      have hv' : vᶜ.Countable := (show v = ∅ ∨ vᶜ.Countable from hv).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨b, hb⟩)
      rw [Set.univ_inter]
      exact hne _ (by rw [Set.compl_inter]; exact hu'.union hv')
    intro Y _ _
    refine ⟨ContinuousMap.fst, fun Z _ f => ?_⟩
    have hconst : ∀ z x, f (z, x) = f (z, 0) := by
      intro z x
      by_contra hne
      obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := t2_separation hne
      have h1 : Continuous fun x => f (z, x) := f.continuous.comp (Continuous.prodMk_right z)
      obtain ⟨w, -, hwu, hwv⟩ :=
        hpre _ _ (hu.preimage h1) (hv.preimage h1) ⟨x, trivial, hxu⟩ ⟨0, trivial, hxv⟩
      exact Set.disjoint_left.mp huv hwu hwv
    refine ⟨⟨fun z => f (z, 0), f.continuous.comp (Continuous.prodMk_left 0)⟩,
      fun z x => (hconst z x).symm, ?_⟩
    intro g hg
    ext z
    exact hg z 0
  · intro h
    obtain ⟨V, hV, h0, hV'⟩ := h Set.univ (@isOpen_univ ℝ (OMA.S_mo_268857.cocountable ℝ)) 0 trivial
    have hVc : Vᶜ.Countable := (show V = ∅ ∨ Vᶜ.Countable from hV).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    have hVinf : V.Infinite := fun hfin => Set.not_countable_univ
      (by rw [← Set.union_compl_self V]; exact hfin.countable.union hVc)
    let e := hVinf.natEmbedding
    let a : ℕ → ℝ := fun n => (e n : ℝ)
    have ainj : Function.Injective a := fun m n hmn => e.injective (Subtype.ext hmn)
    let W : ℕ → Set ℝ := fun n => {x | ∀ k, n ≤ k → x ≠ a k}
    have hmono : Monotone W := fun m n hmn x hx k hk => hx k (hmn.trans hk)
    have hopen : ∀ n, @IsOpen ℝ (OMA.S_mo_268857.cocountable ℝ) (W n) := fun n =>
      Or.inr ((Set.countable_range a).mono (fun x hx => by
        by_contra hr
        exact hx (show x ∈ W n from fun k _ hk => hr ⟨k, hk.symm⟩)))
    have hcov : Set.univ ⊆ ⋃ n, W n := by
      intro x _
      by_cases hx : ∃ k, a k = x
      · obtain ⟨k, rfl⟩ := hx
        exact Set.mem_iUnion.2 ⟨k + 1, fun j hj hjk => by have := ainj hjk; omega⟩
      · exact Set.mem_iUnion.2 ⟨0, fun j _ hj => hx ⟨j, hj.symm⟩⟩
    obtain ⟨n, hn⟩ := hV' ℕ W hmono.directed_le hopen hcov
    exact hn (e n).2 n le_rfl rfl
