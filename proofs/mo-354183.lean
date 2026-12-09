import OMAStatements.S_mo_354183

open OMA.S_mo_354183
open scoped Topology

namespace MO354183

section
variable {X G : Type} [TopologicalSpace X] [Group G] [MulAction G X]

def orb (S : Set X) : Set X := {y | ∃ x ∈ S, ∃ g : G, g • x = y}

lemma fin_hit (hprop : ∀ K : Set X, IsCompact K →
    {g : G | ((fun x => g • x) '' K ∩ K).Nonempty}.Finite)
    {N : Set X} (hN : IsCompact N) (x : X) : {g : G | g • x ∈ N}.Finite := by
  have hK : IsCompact (N ∪ {x}) := hN.union isCompact_singleton
  refine (hprop _ hK).subset ?_
  intro g hg
  exact ⟨g • x, ⟨x, Or.inr rfl, rfl⟩, Or.inl hg⟩

lemma orb_inter_finite (hprop : ∀ K : Set X, IsCompact K →
    {g : G | ((fun x => g • x) '' K ∩ K).Nonempty}.Finite)
    {S : Set X} (hS : S.Finite) {N : Set X} (hN : IsCompact N) :
    (orb (G := G) S ∩ N).Finite := by
  have hsub : orb (G := G) S ∩ N ⊆ ⋃ s ∈ S, (fun g : G => g • s) '' {g | g • s ∈ N} := by
    rintro y ⟨⟨s, hs, g, rfl⟩, hy⟩
    exact Set.mem_iUnion₂.2 ⟨s, hs, g, hy, rfl⟩
  exact (hS.biUnion fun s _ => (fin_hit hprop hN s).image _).subset hsub

end

lemma std_nonempty (n : ℕ) : Nonempty (stdSimplex ℝ (Fin (n + 1))) := by
  refine ⟨⟨Pi.single 0 1, ?_, ?_⟩⟩
  · intro i
    by_cases h : i = 0
    · subst h; simp
    · simp [h]
  · simp

lemma exists_not_orb {X G : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [PreconnectedSpace X] [Group G] [MulAction G X]
    (hprop : ∀ K : Set X, IsCompact K →
      {g : G | ((fun x => g • x) '' K ∩ K).Nonempty}.Finite)
    (hnc : ¬ CompactSpace X) {S : Set X} (hS : S.Finite) {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ y ∈ U, y ∉ orb (G := G) S := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨N, hNc, hNn⟩ := exists_compact_mem_nhds x
  have hE : ((orb (G := G) S ∩ N) \ {x}).Finite :=
    (orb_inter_finite hprop hS hNc).subset Set.sdiff_subset
  have hVo : IsOpen (interior N ∩ U ∩ ((orb (G := G) S ∩ N) \ {x})ᶜ) :=
    (isOpen_interior.inter hU).inter hE.isClosed.isOpen_compl
  have hxV : x ∈ interior N ∩ U ∩ ((orb (G := G) S ∩ N) \ {x})ᶜ :=
    ⟨⟨mem_interior_iff_mem_nhds.2 hNn, hx⟩, fun hh => hh.2 rfl⟩
  have hVs : interior N ∩ U ∩ ((orb (G := G) S ∩ N) \ {x})ᶜ = {x} := by
    apply Set.Subset.antisymm
    · rintro y ⟨⟨hyN, hyU⟩, hyE⟩
      by_contra hyx
      exact hyE ⟨⟨h y hyU, interior_subset hyN⟩, hyx⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hxV
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hVs ▸ hVo⟩
  have huniv : ({x} : Set X) = Set.univ := hclopen.eq_univ ⟨x, rfl⟩
  exact hnc ⟨by rw [← huniv]; exact isCompact_singleton⟩

end MO354183

open MO354183 in
theorem OMA.solution : type_of% @OMA.S_mo_354183.main := by
  classical
  intro X _ _ _ _ _ G _ _ _ _hfree hprop _hcoc n
  constructor
  · intro H
    by_contra hnc
    let Kx : CompactExhaustion X := CompactExhaustion.choice X
    have key : ∀ (j : ℕ) (S : Finset X), ∃ y, y ∉ Kx j ∧ y ∉ orb (G := G) (S : Set X) := by
      intro j S
      have hne : (Kx j)ᶜ.Nonempty := by
        by_contra hh
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hh
        exact hnc ⟨by rw [← hh]; exact Kx.isCompact j⟩
      obtain ⟨y, hy, hyo⟩ :=
        exists_not_orb hprop hnc S.finite_toSet (Kx.isCompact j).isClosed.isOpen_compl hne
      exact ⟨y, hy, hyo⟩
    choose h hh using key
    let s : ℕ → Finset X := fun j => Nat.rec ∅ (fun i si => insert (h i si) si) j
    let p : ℕ → X := fun j => h j (s j)
    have hs_succ : ∀ j, s (j + 1) = insert (p j) (s j) := fun j => rfl
    have hmem : ∀ j i, i < j → p i ∈ s j := by
      intro j
      induction j with
      | zero => intro i hi; omega
      | succ j ih =>
        intro i hi
        rw [hs_succ]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hij | hij
        · exact Finset.mem_insert_of_mem (ih i hij)
        · subst hij; exact Finset.mem_insert_self _ _
    have hpK : ∀ j, p j ∉ Kx j := fun j => (hh j (s j)).1
    have hdist : ∀ i j, i < j → ∀ g : G, g • p i ≠ p j := by
      intro i j hij g hg
      exact (hh j (s j)).2 ⟨p i, hmem j i hij, g, hg⟩
    have hf := H (fun σ => if ∃ j, ∀ t, σ t = p j then (1 : ℤ) else 0) ?_
    · obtain ⟨C, hCc, hCs⟩ := hf
      obtain ⟨j, hj⟩ := Kx.exists_superset_of_isCompact hCc
      have := hCs (ContinuousMap.const _ (p j)) (by
        rw [Set.disjoint_left]
        rintro x ⟨t, rfl⟩ hx
        exact hpK j (hj hx))
      beta_reduce at this
      rw [if_pos ⟨j, fun t => rfl⟩] at this
      exact one_ne_zero this
    · intro σ
      obtain ⟨t0⟩ := std_nonempty n
      set q := σ t0 with hq
      by_cases hemp : {g : G | (fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
          if ∃ j, ∀ t, σ t = p j then (1 : ℤ) else 0)
          (ContinuousMap.comp ⟨fun x => g • x, continuous_const_smul g⟩ σ) ≠ 0} = ∅
      · rw [hemp]; exact Set.finite_empty
      obtain ⟨g0, hg0⟩ := Set.nonempty_iff_ne_empty.2 hemp
      have hex : ∀ g : G, g ∈ {g : G | (fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
          if ∃ j, ∀ t, σ t = p j then (1 : ℤ) else 0)
          (ContinuousMap.comp ⟨fun x => g • x, continuous_const_smul g⟩ σ) ≠ 0} →
          ∃ j, g • q = p j := by
        intro g hg
        by_cases hc : ∃ j, ∀ t, (ContinuousMap.comp ⟨fun x => g • x, continuous_const_smul g⟩ σ) t
            = p j
        · obtain ⟨j, hj⟩ := hc
          exact ⟨j, hj t0⟩
        · exact absurd (if_neg hc) hg
      obtain ⟨j0, hj0⟩ := hex g0 hg0
      refine (fin_hit hprop (isCompact_singleton (x := p j0)) q).subset ?_
      intro g hg
      obtain ⟨j, hj⟩ := hex g hg
      have hjj : j = j0 := by
        rcases lt_trichotomy j j0 with hlt | heq | hgt
        · exfalso
          apply hdist j j0 hlt (g0 * g⁻¹)
          rw [mul_smul, ← hj, inv_smul_smul, hj0]
        · exact heq
        · exfalso
          apply hdist j0 j hgt (g * g0⁻¹)
          rw [mul_smul, ← hj0, inv_smul_smul, hj]
      show g • q = p j0
      rw [hj, hjj]
  · intro hc f _
    refine ⟨Set.univ, isCompact_univ, fun σ hσ => ?_⟩
    exfalso
    obtain ⟨t0⟩ := std_nonempty n
    exact (Set.disjoint_left.1 hσ) ⟨t0, rfl⟩ (Set.mem_univ _)
