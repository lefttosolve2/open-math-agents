import OMAStatements.S_mo_319170
import Mathlib

-- Problem: mo-319170
-- Upstream: https://mathoverflow.net/questions/319170
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_319170

open OMA.S_mo_319170 Set Topology
open scoped BigOperators

variable {X : Type*} [TopologicalSpace X]

theorem closed_diff {s : Set X} (h : IsLocallyClosed s) :
    ∃ Y Z : Set X, IsClosed Y ∧ IsClosed Z ∧ Z ⊆ Y ∧ s = Y \ Z := by
  obtain ⟨U, Y, hU, hY, rfl⟩ := h
  refine ⟨Y, Y ∩ Uᶜ, hY, hY.inter hU.isClosed_compl, inter_subset_left, ?_⟩
  ext x
  simp
  tauto

theorem lc_diff {Y Z : Set X} (hY : IsClosed Y) (hZ : IsClosed Z) :
    IsLocallyClosed (Y \ Z) :=
  hY.isLocallyClosed.inter hZ.isOpen_compl.isLocallyClosed

theorem lc_constructible [TopologicalSpace.NoetherianSpace X] {s : Set X} (h : IsLocallyClosed s) :
    IsConstructible s := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := h
  have hZc : IsConstructible Zᶜ := (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible hZ.isOpen_compl
  exact ((TopologicalSpace.NoetherianSpace.isCompact U).isConstructible hU).inter hZc.of_compl

variable {G : Type*} [AddCommGroup G]

def Cut (χ : LocallyClosedSet X → G) : Prop :=
  ∀ (V : LocallyClosedSet X) (F : Set X) (hF : IsClosed F),
    χ V = χ ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩ +
      χ ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩

noncomputable def val (χ : LocallyClosedSet X → G) (s : Set X) : G :=
  by classical exact if h : IsLocallyClosed s then χ ⟨s,h⟩ else 0

theorem val_lc (χ : LocallyClosedSet X → G) {s : Set X} (h : IsLocallyClosed s) :
    val χ s = χ ⟨s,h⟩ := by
  simp [val, h]

theorem val_empty {χ : LocallyClosedSet X → G} (hχ : Cut χ) :
    val χ ∅ = 0 := by
  have h := hχ ⟨∅, isClosed_empty.isLocallyClosed⟩ ∅ isClosed_empty
  have h' : χ ⟨∅, isClosed_empty.isLocallyClosed⟩ =
      χ ⟨∅, isClosed_empty.isLocallyClosed⟩ + χ ⟨∅, isClosed_empty.isLocallyClosed⟩ := by
    simpa only [empty_inter, empty_sdiff] using h
  rw [val_lc _ isClosed_empty.isLocallyClosed]
  exact add_right_cancel (show χ ⟨∅, isClosed_empty.isLocallyClosed⟩ + χ ⟨∅, isClosed_empty.isLocallyClosed⟩ = 0 + χ ⟨∅, isClosed_empty.isLocallyClosed⟩ by simpa using h'.symm)

theorem val_cut {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    {s F : Set X} (hs : IsLocallyClosed s) (hF : IsClosed F) :
    val χ s = val χ (s ∩ F) + val χ (s \ F) := by
  rw [val_lc _ hs, val_lc _ (hs.inter hF.isLocallyClosed),
    val_lc _ (show IsLocallyClosed (s \ F) from hs.inter hF.isOpen_compl.isLocallyClosed)]
  exact hχ ⟨s,hs⟩ F hF

theorem val_three {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    {s Y Z : Set X} (hs : IsLocallyClosed s) (hY : IsClosed Y) (hZ : IsClosed Z) :
    val χ s = val χ (s ∩ (Y \ Z)) + val χ (s \ Y) + val χ (s ∩ Y ∩ Z) := by
  rw [val_cut hχ hs hY, val_cut hχ (hs.inter hY.isLocallyClosed) hZ]
  have e : (s ∩ Y) \ Z = s ∩ (Y \ Z) := by ext; simp; tauto
  rw [e]
  abel

theorem val_sum_cover {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    {ι : Type*} (t : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ t, IsLocallyClosed (A i))
    (hd : (↑t : Set ι).PairwiseDisjoint A)
    (s : Set X) (hs : IsLocallyClosed s) (hc : s ⊆ ⋃ i ∈ t, A i) :
    val χ s = ∑ i ∈ t, val χ (s ∩ A i) := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have : s = ∅ := by simpa using hc
    simp [this, val_empty hχ]
  | @insert a t ha ih =>
    have hat : ∀ i ∈ t, IsLocallyClosed (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hdt : (↑t : Set ι).PairwiseDisjoint A := fun i hi j hj hij =>
      hd (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    obtain ⟨Y,Z,hY,hZ,_,e⟩ := closed_diff (hA a (Finset.mem_insert_self _ _))
    have hc₁ : s \ Y ⊆ ⋃ i ∈ t, A i := by
      intro x hx
      have h := hc hx.1
      simp only [Finset.mem_insert, mem_iUnion, exists_prop] at h ⊢
      obtain ⟨i, hi, hxi⟩ := h
      rcases hi with rfl | hi
      · rw [e] at hxi
        exact (hx.2 hxi.1).elim
      · exact ⟨i,hi,hxi⟩
    have hc₂ : s ∩ Y ∩ Z ⊆ ⋃ i ∈ t, A i := by
      intro x hx
      have h := hc hx.1.1
      simp only [Finset.mem_insert, mem_iUnion, exists_prop] at h ⊢
      obtain ⟨i, hi, hxi⟩ := h
      rcases hi with rfl | hi
      · rw [e] at hxi
        exact (hxi.2 hx.2).elim
      · exact ⟨i,hi,hxi⟩
    rw [Finset.sum_insert ha, val_three hχ hs hY hZ, ← e,
      ih hat hdt (s \ Y) (hs.inter hY.isOpen_compl.isLocallyClosed) hc₁,
      ih hat hdt _ ((hs.inter hY.isLocallyClosed).inter hZ.isLocallyClosed) hc₂,
      add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hei : s ∩ A i ∩ (Y \ Z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := hd (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a t)
        (fun eq => ha (eq ▸ hi))
      exact Set.disjoint_left.mp hh hx.1.2 (e.symm ▸ hx.2)
    have h₁ : (s ∩ A i) \ Y = (s \ Y) ∩ A i := by ext; simp; tauto
    have h₂ : (s ∩ A i) ∩ Y ∩ Z = (s ∩ Y ∩ Z) ∩ A i := by ext; simp; tauto
    rw [val_three hχ (hs.inter (hat i hi)) hY hZ, hei, val_empty hχ, zero_add, h₁, h₂]


def Good (s : Set X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (A : ι → Set X),
    (∀ i, IsLocallyClosed (A i)) ∧
    (Set.univ : Set ι).PairwiseDisjoint A ∧ (⋃ i, A i) = univ ∧
    ∀ i, A i ⊆ s ∨ A i ⊆ sᶜ

theorem good_open {s : Set X} (hs : IsOpen s) : Good s := by
  classical
  let A : Bool → Set X := fun b => if b then s else sᶜ
  refine ⟨Bool, inferInstance, A, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b <;> simp [A, hs.isLocallyClosed, hs.isClosed_compl.isLocallyClosed]
  · intro i _ j _ hij
    change Disjoint (A i) (A j)
    cases i <;> cases j <;> simp_all [A, Set.disjoint_left]
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : x ∈ s
    · exact ⟨true, by simpa [A]⟩
    · exact ⟨false, by simpa [A]⟩
  · intro b
    cases b <;> simp [A]

theorem good_compl {s : Set X} (h : Good s) : Good sᶜ := by
  obtain ⟨ι, hi, A, hA, hd, hu, ht⟩ := h
  exact ⟨ι, hi, A, hA, hd, hu, fun i => by simpa [or_comm] using ht i⟩

theorem good_union {s t : Set X} (hs : Good s) (ht : Good t) : Good (s ∪ t) := by
  obtain ⟨ι, hι, A, hA, hdA, huA, hsA⟩ := hs
  obtain ⟨κ, hκ, B, hB, hdB, huB, htB⟩ := ht
  let := hι
  let := hκ
  let D : ι × κ → Set X := fun p => A p.1 ∩ B p.2
  refine ⟨ι × κ, inferInstance, D, fun p => (hA p.1).inter (hB p.2), ?_, ?_, ?_⟩
  · intro i _ j _ hij
    by_cases h : i.1 = j.1
    · have h' : i.2 ≠ j.2 := fun e => hij (Prod.ext h e)
      exact (hdB (mem_univ _) (mem_univ _) h').mono inter_subset_right inter_subset_right
    · exact (hdA (mem_univ _) (mem_univ _) h).mono inter_subset_left inter_subset_left
  · apply eq_univ_of_forall
    intro x
    have hxA : x ∈ ⋃ i, A i := by rw [huA]; simp
    have hxB : x ∈ ⋃ j, B j := by rw [huB]; simp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxA
    obtain ⟨j,hj⟩ := mem_iUnion.mp hxB
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  · intro ⟨i,j⟩
    rcases hsA i with h | h <;> rcases htB j with h' | h'
    · exact Or.inl (inter_subset_left.trans (h.trans subset_union_left))
    · exact Or.inl (inter_subset_left.trans (h.trans subset_union_left))
    · exact Or.inl (inter_subset_right.trans (h'.trans subset_union_right))
    · right
      intro x hx
      exact fun hh => hh.elim (h hx.1) (h' hx.2)

theorem good_constructible {s : Set X} (hs : IsConstructible s) : Good s := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ => exact good_open hU
  | union _ _ _ _ hs ht => exact good_union hs ht
  | compl _ _ hs => exact good_compl hs

theorem partition {s : Set X} (hs : IsConstructible s) :
    ∃ (m : ℕ) (A : Fin m → Set X),
      (∀ i, IsLocallyClosed (A i)) ∧ (Set.univ : Set (Fin m)).PairwiseDisjoint A ∧
      s = ⋃ i, A i := by
  classical
  obtain ⟨ι, hι, A, hA, hd, hu, hv⟩ := good_constructible hs
  let := hι
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let B : Fin (Fintype.card ι) → Set X :=
    fun i => if A (e.symm i) ⊆ s then A (e.symm i) else ∅
  refine ⟨_, B, ?_, ?_, ?_⟩
  · intro i
    dsimp [B]
    split
    · exact hA _
    · exact isClosed_empty.isLocallyClosed
  · intro i _ j _ hij
    have hh : Disjoint (A (e.symm i)) (A (e.symm j)) :=
      hd (mem_univ _) (mem_univ _) (fun h => hij (e.symm.injective h))
    apply hh.mono <;> simp only [B] <;> split <;> simp
  · ext x
    constructor
    · intro hx
      have hxu : x ∈ ⋃ i, A i := by rw [hu]; simp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxu
      have h : A i ⊆ s := (hv i).resolve_right (fun h => h hi hx)
      exact mem_iUnion.mpr ⟨e i, by simpa [B,h] using hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      unfold B at hi
      split at hi
      · exact ‹A (e.symm i) ⊆ s› hi
      · exact hi.elim

theorem decomposition {s : Set X} (hs : IsConstructible s) :
    ∃ (m : ℕ) (Y Z : Fin m → Set X),
      (∀ i, IsClosed (Y i)) ∧ (∀ i, IsClosed (Z i)) ∧ (∀ i, Z i ⊆ Y i) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) ∧
      s = ⋃ i, (Y i \ Z i) := by
  obtain ⟨m,A,hA,hd,hu⟩ := partition hs
  choose Y Z hY hZ hz he using fun i => closed_diff (hA i)
  have e : A = fun i => Y i \ Z i := funext he
  exact ⟨m,Y,Z,hY,hZ,hz,e ▸ hd,e ▸ hu⟩


theorem sum_cover {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    {ι : Type*} [Fintype ι] (A : ι → Set X) (hA : ∀ i, IsLocallyClosed (A i))
    (hd : (Set.univ : Set ι).PairwiseDisjoint A)
    (s : Set X) (hs : IsLocallyClosed s) (hc : s ⊆ ⋃ i, A i) :
    val χ s = ∑ i, val χ (s ∩ A i) := by
  classical
  apply val_sum_cover hχ Finset.univ A (fun i _ => hA i)
  · simpa using hd
  · exact hs
  · simpa using hc

theorem sum_compare {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Set X) (B : κ → Set X)
    (hA : ∀ i, IsLocallyClosed (A i)) (hB : ∀ j, IsLocallyClosed (B j))
    (hdA : (Set.univ : Set ι).PairwiseDisjoint A)
    (hdB : (Set.univ : Set κ).PairwiseDisjoint B)
    (hu : (⋃ i, A i) = ⋃ j, B j) :
    (∑ i, val χ (A i)) = ∑ j, val χ (B j) := by
  calc
    _ = ∑ i, ∑ j, val χ (A i ∩ B j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_cover hχ B hB hdB _ (hA i) (hu ▸ subset_iUnion A i)
    _ = ∑ j, ∑ i, val χ (B j ∩ A i) := by
      rw [Finset.sum_comm]
      simp only [inter_comm (A _) (B _)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (sum_cover hχ A hA hdA _ (hB j) (hu.symm ▸ subset_iUnion B j)).symm

theorem exists_sum {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    (C : ConstructibleSet X) :
    ∃ g : G, ∀ (ι : Type) [Fintype ι] (A : ι → Set X),
      (∀ i, IsLocallyClosed (A i)) →
      (Set.univ : Set ι).PairwiseDisjoint A →
      C.1 = ⋃ i, A i → g = ∑ i, val χ (A i) := by
  obtain ⟨m,A,hA,hd,hu⟩ := partition C.2
  exact ⟨∑ i, val χ (A i), fun ι _ B hB hdB huB =>
    sum_compare hχ A B hA hB hd hdB (hu.symm.trans huB)⟩

noncomputable def extend (χ : LocallyClosedSet X → G) (hχ : Cut χ)
    (C : ConstructibleSet X) : G :=
  (exists_sum hχ C).choose

theorem extend_sum {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    (C : ConstructibleSet X) (ι : Type) [Fintype ι] (A : ι → Set X)
    (hA : ∀ i, IsLocallyClosed (A i)) (hd : (Set.univ : Set ι).PairwiseDisjoint A)
    (hu : C.1 = ⋃ i, A i) :
    extend χ hχ C = ∑ i, val χ (A i) :=
  (exists_sum hχ C).choose_spec ι A hA hd hu

theorem extend_lc {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    (V : LocallyClosedSet X) (hV : IsConstructible V.1) :
    extend χ hχ ⟨V.1,hV⟩ = χ V := by
  obtain ⟨m,A,hA,hd,hu⟩ := partition hV
  rw [extend_sum hχ _ (Fin m) A hA hd hu, ← val_lc χ V.2]
  have hsub : ∀ i, A i ⊆ V.1 := fun i => hu.symm ▸ subset_iUnion A i
  rw [sum_cover hχ A hA hd _ V.2 (hu ▸ subset_rfl)]
  exact Finset.sum_congr rfl (fun i _ => by rw [inter_eq_right.mpr (hsub i)])

theorem extend_union {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    (C D : ConstructibleSet X) (hCD : Disjoint C.1 D.1) :
    extend χ hχ ⟨C.1 ∪ D.1, C.2.union D.2⟩ = extend χ hχ C + extend χ hχ D := by
  obtain ⟨m,A,hA,hdA,huA⟩ := partition C.2
  obtain ⟨n,B,hB,hdB,huB⟩ := partition D.2
  let E : Fin m ⊕ Fin n → Set X := Sum.elim A B
  have eA (i : Fin m) : A i ⊆ C.1 := huA.symm ▸ subset_iUnion A i
  have eB (j : Fin n) : B j ⊆ D.1 := huB.symm ▸ subset_iUnion B j
  have hE : ∀ i, IsLocallyClosed (E i) := by
    intro i
    cases i with
    | inl i => exact hA i
    | inr i => exact hB i
  have hdE : (Set.univ : Set (Fin m ⊕ Fin n)).PairwiseDisjoint E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rcases i with i|i <;> rcases j with j|j
    · exact hdA (mem_univ _) (mem_univ _) (fun h => hij (congrArg Sum.inl h))
    · exact hCD.mono (eA i) (eB j)
    · exact hCD.symm.mono (eB i) (eA j)
    · exact hdB (mem_univ _) (mem_univ _) (fun h => hij (congrArg Sum.inr h))
  have huE : C.1 ∪ D.1 = ⋃ i, E i := by
    rw [huA,huB]
    ext x
    simp [E, Sum.exists, mem_iUnion]
  rw [extend_sum hχ _ _ E hE hdE huE, extend_sum hχ C _ A hA hdA huA,
    extend_sum hχ D _ B hB hdB huB, Fintype.sum_sum_type]
  rfl

theorem extend_split {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    [TopologicalSpace.NoetherianSpace X] (C : ConstructibleSet X) (F : Set X) (hF : IsClosed F) :
    ∃ (hCF : IsConstructible (C.1 ∩ F)) (hCdF : IsConstructible (C.1 \ F)),
      extend χ hχ C = extend χ hχ ⟨C.1 ∩ F,hCF⟩ + extend χ hχ ⟨C.1 \ F,hCdF⟩ := by
  have hFc := lc_constructible hF.isLocallyClosed
  refine ⟨C.2.inter hFc, C.2.sdiff hFc, ?_⟩
  have h := extend_union hχ ⟨C.1 ∩ F,C.2.inter hFc⟩ ⟨C.1 \ F,C.2.sdiff hFc⟩
    (by apply Set.disjoint_left.mpr; exact fun _ hx hy => hy.2 hx.2)
  have he : (⟨(C.1 ∩ F) ∪ (C.1 \ F), (C.2.inter hFc).union (C.2.sdiff hFc)⟩ : ConstructibleSet X) = C := by
    apply Subtype.ext
    ext x
    simp
  rw [he] at h
  exact h


theorem class_cut : Cut (classOf (X := X)) := by
  intro V F hF
  let a := FreeAbelianGroup.of V
  let b := FreeAbelianGroup.of (⟨V.1 ∩ F,V.2.inter hF.isLocallyClosed⟩ : LocallyClosedSet X)
  let c := FreeAbelianGroup.of (⟨V.1 \ F,V.2.inter hF.isOpen_compl.isLocallyClosed⟩ : LocallyClosedSet X)
  have hm : a - b - c ∈ scissorsRel X := by
    apply AddSubgroup.subset_closure
    exact ⟨V,F,hF,rfl⟩
  let q := QuotientAddGroup.mk' (scissorsRel X)
  have hz : q (a - b - c) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hm
  rw [map_sub, map_sub, sub_eq_zero] at hz
  change q a = q b + q c
  calc
    q a = (q a - q b) + q b := by abel
    _ = q b + q c := by rw [hz]; abel

theorem val_diff {χ : LocallyClosedSet X → G} (hχ : Cut χ)
    {Y Z : Set X} (hY : IsClosed Y) (hZ : IsClosed Z) (h : Z ⊆ Y) :
    val χ (Y \ Z) = χ ⟨Y,hY.isLocallyClosed⟩ - χ ⟨Z,hZ.isLocallyClosed⟩ := by
  have e := val_cut hχ hY.isLocallyClosed hZ
  rw [inter_eq_right.mpr h, val_lc _ hY.isLocallyClosed, val_lc _ hZ.isLocallyClosed] at e
  rw [e]
  abel

theorem exists_hom (χ : LocallyClosedSet X → G) (hχ : Cut χ) :
    ∃! φ : GrothendieckGroup X →+ G, ∀ V : LocallyClosedSet X, φ (classOf V) = χ V := by
  let f := FreeAbelianGroup.lift χ
  have hf : scissorsRel X ≤ f.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro g ⟨V,F,hF,rfl⟩
    change FreeAbelianGroup.of V - FreeAbelianGroup.of ⟨V.1 ∩ F,V.2.inter hF.isLocallyClosed⟩ -
      FreeAbelianGroup.of ⟨V.1 ∩ Fᶜ,V.2.inter hF.isOpen_compl.isLocallyClosed⟩ ∈ f.ker
    apply AddMonoidHom.mem_ker.mpr
    rw [map_sub, map_sub]
    simp only [f, FreeAbelianGroup.lift_apply_of]
    change χ V - χ ⟨V.1 ∩ F,V.2.inter hF.isLocallyClosed⟩ -
      χ ⟨V.1 \ F,V.2.inter hF.isOpen_compl.isLocallyClosed⟩ = 0
    rw [hχ V F hF]
    abel
  let φ := QuotientAddGroup.lift (scissorsRel X) f hf
  have hφ : ∀ V, φ (classOf V) = χ V := by
    intro V
    exact FreeAbelianGroup.lift_apply_of χ V
  refine ⟨φ,hφ,?_⟩
  intro ψ hψ
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro V
  change ψ (classOf V) = φ (classOf V)
  rw [hψ,hφ]


abbrev R := MvPolynomial (Fin 2) ℂ

theorem origin_closed : IsClosed ({affineOrigin} : Set (PrimeSpectrum R)) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩

theorem origin_x_mem : MvPolynomial.X (0 : Fin 2) ∈ affineOrigin.asIdeal := by
  change (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))) (MvPolynomial.X 0) = 0
  simp

theorem not_lc_example : ¬ IsLocallyClosed puncturedLineUnionOrigin := by
  let x : R := MvPolynomial.X 0
  let y : R := MvPolynomial.X 1
  let p : PrimeSpectrum R :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (0 : Fin 2))).mpr
      MvPolynomial.X_prime⟩
  have hp : p ≤ affineOrigin := by
    apply (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
    exact Ideal.span_le.mpr (singleton_subset_iff.mpr origin_x_mem)
  have hpx : x ∈ p.asIdeal := Ideal.subset_span (mem_singleton x)
  have hpy : y ∉ p.asIdeal := by
    let f := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℂ) else 1)
    have hf : p.asIdeal ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      simp [x, f, RingHom.mem_ker]
    intro hy
    have hh := hf hy
    change f y = 0 at hh
    simp [f, y] at hh
  have hne : p ≠ affineOrigin := by
    intro he
    apply hpy
    rw [he]
    change (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))) (MvPolynomial.X 1) = 0
    simp
  have hpnot : p ∉ puncturedLineUnionOrigin := by
    intro hh
    rcases hh with hh | hh
    · exact (PrimeSpectrum.mem_basicOpen x p).mp hh hpx
    · exact hne hh
  let q : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hq : q ∈ puncturedLineUnionOrigin := by
    left
    apply (PrimeSpectrum.mem_basicOpen x q).mpr
    change x ∉ (⊥ : Ideal R)
    simp [x, MvPolynomial.X_ne_zero]
  have ho : affineOrigin ∈ puncturedLineUnionOrigin := Or.inr (mem_singleton _)
  rintro ⟨U,Z,hU,hZ,he⟩
  have hqZ : q ∈ Z := (he.symm ▸ hq).2
  have hZu : Z = univ := by
    apply eq_univ_of_forall
    intro z
    have hqz : q ≤ z := (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp bot_le
    exact ((PrimeSpectrum.le_iff_specializes _ _).mp hqz).mem_closed hZ hqZ
  have hoU : affineOrigin ∈ U := (he.symm ▸ ho).1
  have hpU : p ∈ U := ((PrimeSpectrum.le_iff_specializes _ _).mp hp).mem_open hU hoU
  apply hpnot
  rw [he,hZu]
  exact ⟨hpU,mem_univ _⟩

end OMA.Aux_mo_319170

open OMA.S_mo_319170 OMA.Aux_mo_319170 Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_319170.main := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro X _ _
    refine ⟨fun C => decomposition C.2, ?_⟩
    refine ⟨extend classOf class_cut, ⟨?_,?_,?_⟩, ?_⟩
    · intro C m Y Z hY hZ hz hd hu
      rw [extend_sum class_cut C (Fin m) (fun i => Y i \ Z i)
        (fun i => lc_diff (hY i) (hZ i)) hd hu]
      exact Finset.sum_congr rfl (fun i _ => val_diff class_cut (hY i) (hZ i) (hz i))
    · intro V
      exact ⟨lc_constructible V.2, extend_lc class_cut V _⟩
    · exact extend_union class_cut
    · intro f hf
      funext C
      obtain ⟨m,Y,Z,hY,hZ,hz,hd,hu⟩ := decomposition C.2
      rw [hf.1 C m Y Z hY hZ hz hd hu,
        extend_sum class_cut C (Fin m) (fun i => Y i \ Z i)
          (fun i => lc_diff (hY i) (hZ i)) hd hu]
      exact Finset.sum_congr rfl (fun i _ => (val_diff class_cut (hY i) (hZ i) (hz i)).symm)
  · intro X _ _ G _ χ hχ
    refine ⟨exists_hom χ hχ, ?_⟩
    intro φ hφ
    refine ⟨extend χ hχ, ⟨?_,?_,?_⟩, ?_⟩
    · exact extend_lc hχ
    · exact extend_split hχ
    · intro C m Y Z hY hZ hz hd hu
      rw [extend_sum hχ C (Fin m) (fun i => Y i \ Z i)
        (fun i => lc_diff (hY i) (hZ i)) hd hu]
      constructor
      · exact Finset.sum_congr rfl (fun i _ => val_lc χ (lc_diff (hY i) (hZ i)))
      · rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sub, hφ, hφ, val_diff hχ (hY i) (hZ i) (hz i)]
    · intro f hf
      funext C
      obtain ⟨m,Y,Z,hY,hZ,hz,hd,hu⟩ := decomposition C.2
      rw [(hf.2.2 C m Y Z hY hZ hz hd hu).1,
        extend_sum hχ C (Fin m) (fun i => Y i \ Z i)
          (fun i => lc_diff (hY i) (hZ i)) hd hu]
      exact Finset.sum_congr rfl (fun i _ => (val_lc χ (lc_diff (hY i) (hZ i))).symm)
  · have hD := PrimeSpectrum.isOpen_basicOpen
        (a := (MvPolynomial.X (0 : Fin 2) : OMA.Aux_mo_319170.R))
    have hV := PrimeSpectrum.isClosed_zeroLocus
        ({MvPolynomial.X (0 : Fin 2)} : Set OMA.Aux_mo_319170.R)
    refine ⟨(lc_constructible hD.isLocallyClosed).union (lc_constructible origin_closed.isLocallyClosed),
      not_lc_example, ?_⟩
    intro χ hχ
    obtain ⟨φ,hφ,_⟩ := exists_hom χ hχ
    refine ⟨φ,hD.isLocallyClosed,hV.isLocallyClosed,origin_closed.isLocallyClosed,hφ,?_⟩
    rw [map_add,map_sub,hφ,hφ,hφ]
    have hv := hχ ⟨univ,isOpen_univ.isLocallyClosed⟩ _ hV
    have he : (univ : Set (PrimeSpectrum OMA.Aux_mo_319170.R)) \
        PrimeSpectrum.zeroLocus {MvPolynomial.X (0 : Fin 2)} =
        (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : OMA.Aux_mo_319170.R)).1 := by
      calc
        _ = (PrimeSpectrum.zeroLocus ({MvPolynomial.X (0 : Fin 2)} : Set OMA.Aux_mo_319170.R))ᶜ := by ext p; simp
        _ = _ := (PrimeSpectrum.basicOpen_eq_zeroLocus_compl _).symm
    have hv' : χ ⟨univ,isOpen_univ.isLocallyClosed⟩ =
        χ ⟨PrimeSpectrum.zeroLocus {MvPolynomial.X (0 : Fin 2)},hV.isLocallyClosed⟩ +
        χ ⟨(PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : OMA.Aux_mo_319170.R)).1,
          hD.isLocallyClosed⟩ := by
      have h₁ : (⟨univ ∩ PrimeSpectrum.zeroLocus {MvPolynomial.X (0 : Fin 2)}, isOpen_univ.isLocallyClosed.inter hV.isLocallyClosed⟩ :
          LocallyClosedSet (PrimeSpectrum OMA.Aux_mo_319170.R)) =
          ⟨PrimeSpectrum.zeroLocus {MvPolynomial.X (0 : Fin 2)},hV.isLocallyClosed⟩ :=
        Subtype.ext (univ_inter _)
      have h₂ : (⟨univ \ PrimeSpectrum.zeroLocus {MvPolynomial.X (0 : Fin 2)}, isOpen_univ.isLocallyClosed.inter hV.isOpen_compl.isLocallyClosed⟩ :
          LocallyClosedSet (PrimeSpectrum OMA.Aux_mo_319170.R)) =
          ⟨(PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : OMA.Aux_mo_319170.R)).1,
          hD.isLocallyClosed⟩ := Subtype.ext he
      rwa [h₁,h₂] at hv
    rw [hv']
    abel
