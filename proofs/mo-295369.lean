import OMAStatements.S_mo_295369
import Mathlib

open Filter Topology Set
open scoped ContinuousMap

namespace OMA_mo_295369_proof

private lemma exists_compact_subset_interior {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] (C : Set X) (hC : IsCompact C) :
    ∃ K : Set X, IsCompact K ∧ C ⊆ interior K := by
  choose N hN_comp hN_nhds using fun x : X => exists_compact_mem_nhds x
  have hcov : C ⊆ ⋃ x : X, interior (N x) := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hN_nhds x)⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : X => interior (N x))
    (fun _ => isOpen_interior) hcov
  refine ⟨⋃ x ∈ t, N x, t.isCompact_biUnion fun x _ => hN_comp x, ?_⟩
  refine ht.trans ?_
  refine interior_maximal ?_ (isOpen_biUnion fun _ _ => isOpen_interior)
  exact iUnion₂_mono fun _ _ => interior_subset

private lemma exists_compact_exhaustion (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
      (⋃ n, K n) = univ := by
  let step : {C : Set X // IsCompact C} → ℕ → {C : Set X // IsCompact C} := fun C n =>
    let h := exists_compact_subset_interior (C.1 ∪ compactCovering X (n + 1))
      (C.2.union (isCompact_compactCovering X (n + 1)))
    ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → {C : Set X // IsCompact C} :=
    Nat.rec ⟨compactCovering X 0, isCompact_compactCovering X 0⟩ fun n prev => step prev n
  refine ⟨fun n => (seq n).1, fun n => (seq n).2, fun n => ?_, ?_⟩
  · have hspec := (exists_compact_subset_interior
      ((seq n).1 ∪ compactCovering X (n + 1))
      ((seq n).2.union (isCompact_compactCovering X (n + 1)))).choose_spec.2
    exact subset_union_left.trans hspec
  · apply eq_univ_of_subset _ (iUnion_compactCovering X)
    refine iUnion_subset fun n => ?_
    cases n with
    | zero => exact subset_iUnion (fun k => (seq k).1) 0
    | succ m =>
        have hspec := (exists_compact_subset_interior
          ((seq m).1 ∪ compactCovering X (m + 1))
          ((seq m).2.union (isCompact_compactCovering X (m + 1)))).choose_spec.2
        exact (subset_union_right.trans (hspec.trans interior_subset)).trans
          (subset_iUnion (fun k => (seq k).1) (m + 1))

private lemma isOpen_eqOn_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (f : C(X, Bool)) :
    IsOpen {g : C(X, Bool) | Set.EqOn g f K} := by
  have hKt : IsCompact (K ∩ f ⁻¹' {true}) :=
    hK.inter_right ((isClosed_discrete {true}).preimage f.continuous)
  have hKf : IsCompact (K ∩ f ⁻¹' {false}) :=
    hK.inter_right ((isClosed_discrete {false}).preimage f.continuous)
  have heq : {g : C(X, Bool) | Set.EqOn g f K} =
      {g : C(X, Bool) | MapsTo g (K ∩ f ⁻¹' {true}) {true}} ∩
      {g : C(X, Bool) | MapsTo g (K ∩ f ⁻¹' {false}) {false}} := by
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, MapsTo, mem_preimage, mem_singleton_iff, Set.EqOn]
    constructor
    · intro h
      exact ⟨fun x ⟨hxK, hfx⟩ => (h hxK).trans hfx, fun x ⟨hxK, hfx⟩ => (h hxK).trans hfx⟩
    · rintro ⟨ht, hf⟩ x hxK
      cases hfx : f x
      · exact hf ⟨hxK, hfx⟩
      · exact ht ⟨hxK, hfx⟩
  rw [heq]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hKt (isOpen_discrete _)).inter
    (ContinuousMap.isOpen_setOfPred_mapsTo hKf (isOpen_discrete _))

end OMA_mo_295369_proof

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  obtain ⟨K, hK_comp, hK_int, hK_univ⟩ := OMA_mo_295369_proof.exists_compact_exhaustion X
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun n => (hK_int n).trans interior_subset
  have hcomp_sub : ∀ C : Set X, IsCompact C → ∃ m : ℕ, C ⊆ K m := by
    intro C hC
    have hcov : C ⊆ ⋃ n : ℕ, interior (K (n + 1)) := by
      intro x _
      have hx : x ∈ ⋃ n, K n := hK_univ ▸ mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n, hK_int n hn⟩
    obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun n => interior (K (n + 1)))
      (fun _ => isOpen_interior) hcov
    refine ⟨t.sup id + 1, ht.trans ?_⟩
    refine iUnion₂_subset fun n hn => interior_subset.trans ?_
    exact hK_mono (Nat.add_le_add_right (Finset.le_sup (f := id) hn) 1)
  have hnhds_basis : ∀ (f : C(X, Bool)) (U : Set C(X, Bool)), IsOpen U → f ∈ U →
      ∃ m : ℕ, {g : C(X, Bool) | Set.EqOn g f (K m)} ⊆ U := by
    intro f U hU hfU
    obtain ⟨S, hS_fin, hS_prop, hS_sub⟩ := ContinuousMap.mem_nhds_iff.mp (hU.mem_nhds hfU)
    let Call : Set X := ⋃ p ∈ hS_fin.toFinset, p.1
    have hCall_comp : IsCompact Call :=
      hS_fin.toFinset.isCompact_biUnion fun p hp => (hS_prop p.1 p.2 (hS_fin.mem_toFinset.mp hp)).1
    obtain ⟨m, hm⟩ := hcomp_sub Call hCall_comp
    refine ⟨m, fun g hg => hS_sub fun C W hCW x hx => ?_⟩
    have hxK : x ∈ K m := hm (mem_biUnion (hS_fin.mem_toFinset.mpr hCW) hx)
    rw [hg hxK]
    exact (hS_prop C W hCW).2.2 hx
  refine ⟨fun D hD_open hD_dense => ?_⟩
  rw [dense_iff_inter_open]
  intro U hU_open ⟨f0, hf0U⟩
  obtain ⟨m0, hm0⟩ := hnhds_basis f0 U hU_open hf0U
  have hstep_ex : ∀ (n : ℕ) (p : {p : C(X, Bool) × ℕ //
      {g : C(X, Bool) | Set.EqOn g p.1 (K p.2)} ⊆ U ∩ ⋂ i < n, D i}),
      ∃ q : {p : C(X, Bool) × ℕ //
        {g : C(X, Bool) | Set.EqOn g p.1 (K p.2)} ⊆ U ∩ ⋂ i < n + 1, D i},
        p.1.2 < q.1.2 ∧ Set.EqOn q.1.1 p.1.1 (K p.1.2) := by
    intro n ⟨⟨fn, mn⟩, hsub⟩
    let Vn : Set C(X, Bool) := {g | Set.EqOn g fn (K mn)}
    have hVn_open : IsOpen Vn := OMA_mo_295369_proof.isOpen_eqOn_compact (hK_comp mn) fn
    have hVn_ne : Vn.Nonempty := ⟨fn, fun _ _ => rfl⟩
    obtain ⟨f', hf'Vn, hf'D⟩ := dense_iff_inter_open.mp (hD_dense n) Vn hVn_open hVn_ne
    obtain ⟨m', hm'⟩ := hnhds_basis f' (Vn ∩ D n) (hVn_open.inter (hD_open n)) ⟨hf'Vn, hf'D⟩
    refine ⟨⟨⟨f', max (mn + 1) m'⟩, fun g hg => ?_⟩, ?_, hf'Vn⟩
    · have hg' : Set.EqOn g f' (K m') := hg.mono (hK_mono (le_max_right _ _))
      have ⟨hgVn, hgDn⟩ := hm' hg'
      have ⟨hgU, hgprev⟩ := hsub hgVn
      refine ⟨hgU, mem_iInter₂.mpr fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact mem_iInter₂.mp hgprev i hlt
      · exact hgDn
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self mn) (le_max_left _ _)
  let base : {p : C(X, Bool) × ℕ //
      {g : C(X, Bool) | Set.EqOn g p.1 (K p.2)} ⊆ U ∩ ⋂ i < 0, D i} :=
    ⟨⟨f0, m0⟩, fun g hg => ⟨hm0 hg, by simp⟩⟩
  let seq : ∀ n : ℕ, {p : C(X, Bool) × ℕ //
      {g : C(X, Bool) | Set.EqOn g p.1 (K p.2)} ⊆ U ∩ ⋂ i < n, D i} :=
    Nat.rec base fun n prev => (hstep_ex n prev).choose
  have hmn_lt : ∀ n, (seq n).1.2 < (seq (n + 1)).1.2 := fun n =>
    (hstep_ex n (seq n)).choose_spec.1
  have hmn_mono : Monotone (fun n => (seq n).1.2) :=
    monotone_nat_of_le_succ fun n => (hmn_lt n).le
  have hmn_ge : ∀ n, n ≤ (seq n).1.2 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hmn_lt k; omega
  have hfn_step : ∀ n, Set.EqOn (seq (n + 1)).1.1 (seq n).1.1 (K (seq n).1.2) := fun n =>
    (hstep_ex n (seq n)).choose_spec.2
  have hfn_agree : ∀ {n k}, n ≤ k → Set.EqOn (seq k).1.1 (seq n).1.1 (K (seq n).1.2) := by
    intro n k hnk
    induction k with
    | zero =>
        have : n = 0 := Nat.le_zero.mp hnk
        subst this
        exact fun _ _ => rfl
    | succ j ih =>
        rcases Nat.le_succ_iff.mp hnk with hle | rfl
        · intro x hx
          have hx' : x ∈ K (seq j).1.2 := hK_mono (hmn_mono hle) hx
          exact (hfn_step j hx').trans (ih hle hx)
        · exact fun _ _ => rfl
  have hex_n : ∀ x : X, ∃ n : ℕ, x ∈ K (seq n).1.2 := by
    intro x
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hK_univ ▸ mem_univ x)
    exact ⟨m, hK_mono (hmn_ge m) hm⟩
  let gfun : X → Bool := fun x => (seq (hex_n x).choose).1.1 x
  have hg_eqOn : ∀ n, Set.EqOn gfun (seq n).1.1 (K (seq n).1.2) := by
    intro n x hx
    set k := (hex_n x).choose
    have hxk : x ∈ K (seq k).1.2 := (hex_n x).choose_spec
    dsimp only [gfun]
    rcases le_total n k with hnk | hkn
    · exact hfn_agree hnk hx
    · exact (hfn_agree hkn hxk).symm
  have hg_cont : Continuous gfun := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨n, hxn⟩ := hex_n x
    have hx_int : x ∈ interior (K (seq (n + 1)).1.2) := by
      have h1 : K (seq n).1.2 ⊆ interior (K ((seq n).1.2 + 1)) := hK_int (seq n).1.2
      have h2 : interior (K ((seq n).1.2 + 1)) ⊆ interior (K (seq (n + 1)).1.2) :=
        interior_mono (hK_mono (hmn_lt n))
      exact h2 (h1 hxn)
    have hev : gfun =ᶠ[𝓝 x] (seq (n + 1)).1.1 := by
      filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
      exact hg_eqOn (n + 1) (interior_subset hy)
    exact ((seq (n + 1)).1.1.continuous.continuousAt).congr hev.symm
  let g : C(X, Bool) := ⟨gfun, hg_cont⟩
  refine ⟨g, ((seq 0).2 (hg_eqOn 0)).1, mem_iInter.mpr fun n => ?_⟩
  have hmem : g ∈ U ∩ ⋂ i < n + 1, D i := (seq (n + 1)).2 (hg_eqOn (n + 1))
  exact mem_iInter₂.mp hmem.2 n (Nat.lt_succ_self n)
