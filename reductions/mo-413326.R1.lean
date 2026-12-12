import OMAStatements.S_mo_413326
import Mathlib

/-!
A locally injective system of barycentric coordinates with at most `n + 1`
nonzero coordinates per point can be projected to `ℝ^(2n)`. At a point where
one coordinate is nonzero, nearby pairs have a shared support index. General
position on at most `2n + 1` vertices then separates their weighted sums.
-/

namespace OMA.R_mo_413326_R1

open Set Topology Metric Finset
open scoped BigOperators

private noncomputable def support {k : ℕ} (w : Fin k → ℝ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => w i ≠ 0

private theorem mem_support {k : ℕ} {w : Fin k → ℝ} {i : Fin k} :
    i ∈ support w ↔ w i ≠ 0 := by
  classical
  simp [support]

private theorem weights_eq_of_image_eq {n k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin (2 * n)))
    (hp : ∀ s : Finset (Fin k), s.card ≤ 2 * n + 1 → AffineIndependent ℝ (fun i : s => p i))
    {u v : Fin k → ℝ} (hu : (∑ i, u i) = 1) (hv : (∑ i, v i) = 1)
    (hu' : (support u).card ≤ n + 1) (hv' : (support v).card ≤ n + 1)
    {j : Fin k} (huj : u j ≠ 0) (hvj : v j ≠ 0)
    (he : (∑ i, u i • p i) = ∑ i, v i • p i) : u = v := by
  classical
  let s := support u ∪ support v
  have hi : 1 ≤ (support u ∩ support v).card :=
    Finset.one_le_card.mpr ⟨j, Finset.mem_inter.mpr ⟨mem_support.mpr huj, mem_support.mpr hvj⟩⟩
  have hs : s.card ≤ 2 * n + 1 := by
    have h := Finset.card_union_add_card_inter (support u) (support v)
    dsimp only [s]
    omega
  have hu0 (i : Fin k) (hi : i ∉ s) : u i = 0 := by
    by_contra hu
    exact hi (Finset.mem_union_left _ (mem_support.mpr hu))
  have hv0 (i : Fin k) (hi : i ∉ s) : v i = 0 := by
    by_contra hv
    exact hi (Finset.mem_union_right _ (mem_support.mpr hv))
  have hsum (w : Fin k → ℝ) (hw : ∀ i ∉ s, w i = 0) :
      (∑ i : s, w i) = ∑ i, w i := by
    rw [Finset.sum_coe_sort s w]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hw i hi
  have hwsum (w : Fin k → ℝ) (hw : ∀ i ∉ s, w i = 0) :
      (∑ i : s, w i • p i) = ∑ i, w i • p i := by
    rw [Finset.sum_coe_sort s (fun i => w i • p i)]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hw i hi, zero_smul]
  have hweights := (hp s hs).eq_of_sum_eq_sum (s := Finset.univ)
    (w₁ := fun i : s => u i) (w₂ := fun i : s => v i)
    (by rw [hsum u hu0, hsum v hv0, hu, hv])
    (by rw [hwsum u hu0, hwsum v hv0, he])
  funext i
  by_cases hi : i ∈ s
  · exact hweights ⟨i, hi⟩ (Finset.mem_univ _)
  · rw [hu0 i hi, hv0 i hi]

private theorem local_projection {n k : ℕ} {X : Type*} [TopologicalSpace X]
    (w : C(X, Fin k → ℝ)) (hw : IsLocallyInjective w)
    (hsum : ∀ x, ∑ i, w x i = 1) (hcard : ∀ x, (support (w x)).card ≤ n + 1)
    (p : Fin k → EuclideanSpace ℝ (Fin (2 * n)))
    (hp : ∀ s : Finset (Fin k), s.card ≤ 2 * n + 1 → AffineIndependent ℝ (fun i : s => p i)) :
    ∃ f : C(X, EuclideanSpace ℝ (Fin (2 * n))), IsLocallyInjective f := by
  let f : C(X, EuclideanSpace ℝ (Fin (2 * n))) :=
    ⟨fun x => ∑ i, w x i • p i, continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp w.continuous).smul continuous_const⟩
  refine ⟨f, fun x => ?_⟩
  obtain ⟨U, hU, hxU, hinj⟩ := hw x
  have hj : ∃ j, w x j ≠ 0 := by
    by_contra! h
    simpa [h] using hsum x
  obtain ⟨j, hj⟩ := hj
  let V : Set X := {y | w y j ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun ((continuous_apply j).comp w.continuous) continuous_const
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hj⟩, ?_⟩
  intro y hy z hz he
  apply hinj hy.1 hz.1
  exact weights_eq_of_image_eq p hp (hsum y) (hsum z) (hcard y) (hcard z) hy.2 hz.2 he

private theorem small_of_cw {X : Type*} [TopologicalSpace X]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)] : Small.{0} X := by
  let I := Σ n, Topology.CWComplex.cell (univ : Set X) n
  let _ (n : ℕ) : Finite (Topology.CWComplex.cell (univ : Set X) n) :=
    CWComplex.FiniteType.finite_cell (C := (univ : Set X)) n
  let _ : ∀ n, Small.{0} (Topology.CWComplex.cell (univ : Set X) n) := fun _ => inferInstance
  let _ : Small.{0} I := inferInstance
  apply small_of_surjective (f := fun z : Σ i : I, Fin i.1 → ℝ => CWComplex.map z.1.1 z.1.2 z.2)
  intro x
  have hx : x ∈ ⋃ n, ⋃ j : Topology.CWComplex.cell (univ : Set X) n,
      CWComplex.closedCell (C := (univ : Set X)) n j := by
    have hu := CWComplex.union (C := (univ : Set X))
    exact hu.symm ▸ Set.mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hn
  obtain ⟨y, _, hy⟩ := hj
  exact ⟨⟨⟨n, j⟩, y⟩, hy⟩

private def pullMap {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : PartialEquiv Z Y) : PartialEquiv Z X where
  toFun := e.symm ∘ a
  invFun := a.symm ∘ e
  source := a.source
  target := e ⁻¹' a.target
  map_source' z hz := by simpa using a.map_source hz
  map_target' _ hx := a.map_target hx
  left_inv' z hz := by simpa using a.left_inv hz
  right_inv' x hx := by simpa using congrArg e.symm (a.right_inv hx)

private theorem pullMap_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : PartialEquiv Z Y) (s : Set Z) :
    pullMap e a '' s = e ⁻¹' (a '' s) := by
  change (e.symm ∘ a) '' s = _
  rw [image_comp]
  exact e.toEquiv.image_symm_eq_preimage _

private noncomputable abbrev pullCW {X : Type} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set Y)] [CWComplex.Finite (univ : Set Y)] (e : X ≃ₜ Y) :
    CWComplex (univ : Set X) := by
  let J (n : ℕ) := Topology.CWComplex.cell (univ : Set Y) n
  let _ (n : ℕ) : Finite (J n) := CWComplex.FiniteType.finite_cell (C := (univ : Set Y)) n
  let _ (n : ℕ) : Small.{0} (J n) := inferInstance
  let B (n : ℕ) := Shrink.{0} (J n)
  let q (n : ℕ) : B n ≃ J n := (equivShrink.{0} _).symm
  let a (n : ℕ) (i : B n) := pullMap e (CWComplex.map n (q n i))
  have hb : ∀ᶠ n in Filter.atTop, IsEmpty (B n) :=
    (CWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Y))).mono fun n h =>
      ⟨fun i => h.false (q n i)⟩
  have hf (n : ℕ) : _root_.Finite (B n) := Finite.of_injective (q n) (q n).injective
  refine CWComplex.mkFinite univ B a hb hf (fun n i => CWComplex.source_eq n (q n i)) ?_ ?_ ?_ ?_ ?_
  · intro n i
    exact e.symm.continuous.comp_continuousOn (CWComplex.continuousOn n (q n i))
  · intro n i
    exact (CWComplex.continuousOn_symm n (q n i)).comp e.continuous.continuousOn fun _ hx => hx
  · intro i _ j _ hij
    have hne : (⟨i.1, q i.1 i.2⟩ : Σ n, J n) ≠ ⟨j.1, q j.1 j.2⟩ :=
      fun h => hij ((Equiv.sigmaCongrRight q).injective h)
    simp only [a, pullMap_image]
    exact (CWComplex.pairwiseDisjoint' (C := (univ : Set Y)) (mem_univ _) (mem_univ _) hne).preimage e
  · intro n i x hx
    obtain ⟨F, hF⟩ := CWComplex.mapsTo n (q n i)
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hmn, hm⟩ := mem_iUnion.mp hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    obtain ⟨_, hj⟩ := mem_iUnion.mp hj
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, mem_iUnion.mpr ⟨(q m).symm j, ?_⟩⟩⟩
    dsimp only [a]
    rw [pullMap_image]
    change e (e.symm (Topology.CWComplex.map n (q n i) x)) ∈
      (Topology.CWComplex.map m (q m ((q m).symm j))) '' closedBall 0 1
    rw [e.apply_symm_apply, (q m).apply_symm_apply]
    exact hj
  · ext x
    simp only [a, pullMap_image, mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : e x ∈ ⋃ n, ⋃ j : J n, CWComplex.closedCell (C := (univ : Set Y)) n j := by
      have hu := CWComplex.union (C := (univ : Set Y))
      exact hu.symm ▸ Set.mem_univ (e x)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hn
    refine ⟨n, (q n).symm j, ?_⟩
    rw [(q n).apply_symm_apply]
    exact hj

/-- Find continuous, locally injective barycentric coordinates with at most
`n + 1` nonzero entries at each point of the finite CW complex. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)],
    Nonempty (Topology.CWComplex.cell (univ : Set X) n) →
    (∀ m, n < m → IsEmpty (Topology.CWComplex.cell (univ : Set X) m)) →
    ∃ (k : ℕ) (w : C(X, Fin k → ℝ)), IsLocallyInjective w ∧
      (∀ x, ∑ i, w x i = 1) ∧ ∀ x, (support (w x)).card ≤ n + 1

/-- Place any finite set of vertices so that each subset of size at most
`2n + 1` is affinely independent in `ℝ^(2n)`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), ∃ p : Fin k → EuclideanSpace ℝ (Fin (2 * n)),
    ∀ s : Finset (Fin k), s.card ≤ 2 * n + 1 → AffineIndependent ℝ (fun i : s => p i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_413326.main := by
  intro hcoord hpos n X _ _ _ _ ⟨hn, hdim⟩
  let _ : Small.{0} X := small_of_cw
  let e : Shrink.{0} X ≃ X := (equivShrink.{0} X).symm
  let _ : TopologicalSpace (Shrink.{0} X) := TopologicalSpace.induced e inferInstance
  let E : Shrink.{0} X ≃ₜ X := e.toHomeomorphOfIsInducing ⟨rfl⟩
  let _ : T2Space (Shrink.{0} X) := E.isEmbedding.t2Space
  let J (m : ℕ) := Topology.CWComplex.cell (univ : Set X) m
  let _ (m : ℕ) : Finite (J m) := CWComplex.FiniteType.finite_cell (C := (univ : Set X)) m
  let _ (m : ℕ) : Small.{0} (J m) := inferInstance
  let q (m : ℕ) : Shrink.{0} (J m) ≃ J m := (equivShrink.{0} _).symm
  let _ := pullCW E
  have hfinite : CWComplex.Finite (univ : Set (Shrink.{0} X)) := by
    let _ : CWComplex.FiniteDimensional (univ : Set (Shrink.{0} X)) :=
      ⟨(CWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X))).mono
        fun m hm => ⟨fun i => hm.false (q m i)⟩⟩
    let _ : CWComplex.FiniteType (univ : Set (Shrink.{0} X)) :=
      ⟨fun m => Finite.of_injective (q m) (q m).injective⟩
    exact CWComplex.finite_of_finiteDimensional_finiteType _
  let _ := hfinite
  have hn' : Nonempty (Topology.CWComplex.cell (univ : Set (Shrink.{0} X)) n) := by
    obtain ⟨i⟩ := hn
    exact ⟨(q n).symm i⟩
  have hdim' (m : ℕ) (hm : n < m) : IsEmpty (Topology.CWComplex.cell (univ : Set (Shrink.{0} X)) m) :=
    ⟨fun i => (hdim m hm).false (q m i)⟩
  obtain ⟨k, w, hw, hsum, hcard⟩ := hcoord n (Shrink.{0} X) hn' hdim'
  obtain ⟨p, hp⟩ := hpos n k
  obtain ⟨f, hf⟩ := local_projection w hw hsum hcard p hp
  exact ⟨f.comp ⟨E.symm, E.symm.continuous⟩, hf.comp_right E.symm.continuous E.symm.injective⟩

end OMA.R_mo_413326_R1
