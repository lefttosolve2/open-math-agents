import OMAReductions.R_arxiv_2607_04903_R1
import Mathlib

/-! The finitely generated subgroup of characters decomposes as a finite product of
cyclic groups. The coordinate generators give the independent family used in
Azevedo and Moreira, arXiv:2607.04903, Lemma 3.1. -/

open scoped BigOperators

private theorem coordinateFamily {ι : Type} [Fintype ι] {D : ι → Type}
    [∀ i, CommGroup (D i)] (base : ∀ i, D i)
    (cyclic : ∀ i (x : D i), ∃ k : ℤ, base i ^ k = x) :
    ∃ u : ι → (∀ i, D i),
      (∀ s : ι → ℤ, (∏ j, u j ^ s j) = 1 → ∀ j, u j ^ s j = 1) ∧
      (∀ x : ∀ i, D i, ∃ s : ι → ℤ, (∏ j, u j ^ s j) = x) := by
  classical
  let u (j : ι) : ∀ i, D i := Pi.mulSingle j (base j)
  have coord (s : ι → ℤ) (i : ι) : (∏ j, u j ^ s j) i = base i ^ s i := by
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · simp [u]
    · intro j _ hj
      simp [u, Pi.mulSingle_eq_of_ne hj.symm]
    · simp
  refine ⟨u, ?_, ?_⟩
  · intro s hs j
    have hb : base j ^ s j = 1 := (coord s j).symm.trans (congrFun hs j)
    funext i
    by_cases h : i = j
    · subst i
      simpa [u] using hb
    · simp [u, Pi.mulSingle_eq_of_ne h]
  · intro x
    choose s hs using fun i => cyclic i (x i)
    exact ⟨s, funext fun i => (coord s i).trans (hs i)⟩

private theorem groupFamily {G : Type} [CommGroup G] [Group.FG G] :
    ∃ (e : ℕ) (g : Fin e → G),
      (∀ s : Fin e → ℤ, (∏ j, g j ^ s j) = 1 → ∀ j, g j ^ s j = 1) ∧
      (∀ x : G, ∃ s : Fin e → ℤ, (∏ j, g j ^ s j) = x) := by
  classical
  obtain ⟨I, J, _, _, p, prime, power, ⟨split⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let D : J ⊕ I → Type := Sum.elim (fun _ => Multiplicative ℤ)
    (fun i => Multiplicative (ZMod (p i ^ power i)))
  let : ∀ i, CommGroup (D i) := fun i => by cases i <;> dsimp [D] <;> infer_instance
  let join : ((j : J) → Multiplicative ℤ) ×
      ((i : I) → Multiplicative (ZMod (p i ^ power i))) ≃* (∀ i, D i) :=
    { (Equiv.sumPiEquivProdPi D).symm with
      map_mul' := by intro a b; funext i; cases i <;> rfl }
  let iso := split.trans join
  let base (i : J ⊕ I) : D i := by
    cases i with
    | inl _ => exact Multiplicative.ofAdd (1 : ℤ)
    | inr i => exact Multiplicative.ofAdd (1 : ZMod (p i ^ power i))
  have cyclic (i : J ⊕ I) (x : D i) : ∃ k : ℤ, base i ^ k = x := by
    cases i with
    | inl j =>
      let a : ℤ := Multiplicative.toAdd x
      refine ⟨a, ?_⟩
      change (Multiplicative.ofAdd (1 : ℤ)) ^ a = x
      exact Multiplicative.toAdd.injective (by simp [a])
    | inr i =>
      let : NeZero (p i ^ power i) := ⟨pow_ne_zero _ (prime i).ne_zero⟩
      let a : ZMod (p i ^ power i) := Multiplicative.toAdd x
      refine ⟨(a.val : ℤ), ?_⟩
      change (Multiplicative.ofAdd (1 : ZMod (p i ^ power i))) ^ (a.val : ℤ) = x
      apply Multiplicative.toAdd.injective
      change (a.val : ℤ) • (1 : ZMod (p i ^ power i)) = a
      rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨u, hi, hg⟩ := coordinateFamily base cyclic
  let reindex := Fintype.equivFin (J ⊕ I)
  let g (j : Fin (Fintype.card (J ⊕ I))) : G := iso.symm (u (reindex.symm j))
  have product (s : Fin (Fintype.card (J ⊕ I)) → ℤ) :
      iso (∏ j, g j ^ s j) = ∏ i : J ⊕ I, u i ^ s (reindex i) := by
    simp only [map_prod, map_zpow, g, MulEquiv.apply_symm_apply]
    exact (Equiv.prod_comp reindex (fun j => u (reindex.symm j) ^ s j)).symm.trans (by simp)
  refine ⟨Fintype.card (J ⊕ I), g, ?_, ?_⟩
  · intro s hs j
    have hu : (∏ i : J ⊕ I, u i ^ s (reindex i)) = 1 := by rw [← product, hs, map_one]
    have hj := hi (fun i => s (reindex i)) hu (reindex.symm j)
    apply iso.injective
    simpa [g] using hj
  · intro x
    obtain ⟨s, hs⟩ := hg (iso x)
    refine ⟨fun j => s (reindex.symm j), iso.injective ?_⟩
    rw [product]
    simpa using hs

theorem OMA.solution : OMA.R_arxiv_2607_04903_R1.H1 := by
  intro d f
  let H := Subgroup.closure (Set.range f)
  let : Group.FG H := (Group.fg_iff_subgroup_fg H).2
    ⟨(Set.finite_range f).toFinset, by simp [H]⟩
  obtain ⟨e, g, hi, hg⟩ := groupFamily (G := H)
  refine ⟨e, fun i => (g i).val, ?_, ?_⟩
  · intro s hs j
    have hu : (∏ i, g i ^ s i) = 1 := H.subtype_injective (by simpa using hs)
    exact congrArg Subtype.val (hi s hu j)
  · intro i
    have hf : f i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
    obtain ⟨s, hs⟩ := hg ⟨f i, hf⟩
    have hh : (∏ j, (g j).val ^ s j) = f i := by
      simpa using congrArg Subtype.val hs
    rw [← hh]
    refine Subgroup.prod_mem _ fun j _ => Subgroup.zpow_mem _ ?_ _
    exact Subgroup.subset_closure (Set.mem_range_self j)
