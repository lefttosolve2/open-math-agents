import OMAStatements.S_arxiv_2606_26802

-- Problem: arxiv-2606.26802
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hu hnd
  have hne : ∀ a : Fin r, (Finset.univ.filter fun i => u i = a).Nonempty := by
    intro a
    obtain ⟨i, hi⟩ := hu a
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  let g : Fin r → Fin (r + d) := fun a => (Finset.univ.filter fun i => u i = a).min' (hne a)
  have hg1 : ∀ a, u (g a) = a := fun a =>
    (Finset.mem_filter.1 (Finset.min'_mem _ (hne a))).2
  have hg2 : ∀ a i, u i = a → g a ≤ i := fun a i hi =>
    Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have hginj : Function.Injective g := by
    intro a b h
    have h' := congrArg u h
    rwa [hg1, hg1] at h'
  let rk : Fin r → ℕ := fun a => (Finset.univ.filter fun b => g b < g a).card
  have hrk_lt : ∀ a, rk a < r := by
    intro a
    have hsub : (Finset.univ.filter fun b => g b < g a) ⊆ Finset.univ.erase a := by
      intro b hb
      have hb' := (Finset.mem_filter.1 hb).2
      refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
      rw [h] at hb'
      exact lt_irrefl _ hb'
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
    have hr : 0 < r := Fin.pos a
    show (Finset.univ.filter fun b => g b < g a).card < r
    omega
  have hrk_mono : ∀ a a', g a < g a' → rk a < rk a' := by
    intro a a' h
    have hsub : (Finset.univ.filter fun b => g b < g a) ⊆ (Finset.univ.filter fun b => g b < g a') := by
      intro b hb
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.1 hb).2 h⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        fun ha => lt_irrefl _ (Finset.mem_filter.1 ha).2⟩)
  let s : Fin r → Fin r := fun a => ⟨rk a, hrk_lt a⟩
  have hs_inj : Function.Injective s := by
    intro a a' h
    have h' : rk a = rk a' := congrArg Fin.val h
    by_contra hne'
    rcases lt_or_gt_of_ne (fun h0 => hne' (hginj h0)) with h1 | h1
    · have h2 := hrk_mono a a' h1
      omega
    · have h2 := hrk_mono a' a h1
      omega
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs_inj)
  have hσ_mono : ∀ a a', g a < g a' → σ a < σ a' := fun a a' h =>
    Fin.lt_def.2 (hrk_mono a a' h)
  have hmonoσ : StrictMono (fun k => g (σ.symm k)) := by
    intro k k' hkk
    by_contra hcon
    have hle : g (σ.symm k') ≤ g (σ.symm k) := not_lt.1 hcon
    rcases eq_or_lt_of_le hle with h | h
    · have h1 := hginj h
      have h2 : k' = k := σ.symm.injective h1
      rw [h2] at hkk
      exact lt_irrefl _ hkk
    · have h1 := hσ_mono _ _ h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      exact lt_asymm hkk h1
  have key : ∀ τ : Equiv.Perm (Fin r),
      OMA.S_arxiv_2606_26802.Planar (τ ∘ u) ↔ StrictMono (fun k => g (τ.symm k)) := by
    intro τ
    unfold OMA.S_arxiv_2606_26802.Planar
    constructor
    · rintro ⟨first, hmono, h1, h2⟩
      have hfirst : first = fun k => g (τ.symm k) := by
        funext k
        apply le_antisymm
        · apply h2 k
          show τ (u (g (τ.symm k))) = k
          rw [hg1, Equiv.apply_symm_apply]
        · apply hg2
          have h3 : τ (u (first k)) = k := h1 k
          rw [Equiv.eq_symm_apply]
          exact h3
      rw [← hfirst]
      exact hmono
    · intro hmono
      refine ⟨fun k => g (τ.symm k), hmono, ?_, ?_⟩
      · intro k
        show τ (u (g (τ.symm k))) = k
        rw [hg1, Equiv.apply_symm_apply]
      · intro k i hi
        apply hg2
        have hi' : τ (u i) = k := hi
        rw [Equiv.eq_symm_apply]
        exact hi'
  have hndσ : ∀ τ : Equiv.Perm (Fin r), OMA.S_arxiv_2606_26802.Nondegenerate (τ ∘ u) := by
    intro τ i j hij h
    exact hnd i j hij (τ.injective h)
  refine ⟨σ, ⟨(key σ).2 hmonoσ, hndσ σ⟩, ?_⟩
  rintro τ ⟨hτ, -⟩
  have hmτ := (key τ).1 hτ
  have hrange : Set.range (fun k => g (τ.symm k)) = Set.range (fun k => g (σ.symm k)) := by
    have e1 : (fun k => g (τ.symm k)) = g ∘ τ.symm := rfl
    have e2 : (fun k => g (σ.symm k)) = g ∘ σ.symm := rfl
    rw [e1, e2, τ.symm.surjective.range_comp, σ.symm.surjective.range_comp]
  have heq := (StrictMono.range_inj hmτ hmonoσ).1 hrange
  have h3 : τ.symm = σ.symm := Equiv.ext (fun k => hginj (congrFun heq k))
  have h4 := congrArg Equiv.symm h3
  simpa using h4
