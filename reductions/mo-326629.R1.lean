import OMAStatements.S_mo_326629
import Mathlib

/-!
A barycentric open-star intersection contracts linearly to the barycenter of
its prescribed vertices. A homotopy inverse that preserves the open stars,
with a left-inverse homotopy that also preserves them, transfers these
contractions to the manifold.
-/

namespace OMA.R_mo_326629_R1

open Set Metric Topology ContinuousMap
open scoped Manifold

private theorem small_of_basis (M : Type*) [TopologicalSpace M] [T0Space M]
    [SecondCountableTopology M] : Small.{0} M := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis M
  apply small_of_injective (f := fun x : M => fun n : ℕ => x ∈ b n)
  intro x y h
  by_contra hxy
  obtain ⟨U, hU, hsep⟩ := exists_isOpen_xor_mem hxy
  have hmem (x y : M) (h : ∀ n, x ∈ b n ↔ y ∈ b n) (hx : x ∈ U) : y ∈ U := by
    obtain ⟨_, ⟨n, rfl⟩, hn, hsub⟩ := hb.exists_subset_of_mem_open hx hU
    exact hsub ((h n).mp hn)
  rw [xor_iff_not_iff] at hsep
  exact hsep ⟨hmem x y (fun n => Iff.of_eq (congrFun h n)),
    hmem y x (fun n => Iff.of_eq (congrFun h.symm n))⟩

private abbrev pullAtlas {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] (e : X ≃ₜ Y) : ChartedSpace H X where
  atlas := e.transOpenPartialHomeomorph '' atlas H Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas H (e x), rfl⟩

private theorem pullSmooth {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ⊤ Y] (e : X ≃ₜ Y) :
    letI := pullAtlas (H := EuclideanSpace ℝ (Fin d)) e
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ⊤ X := by
  let _ := pullAtlas (H := EuclideanSpace ℝ (Fin d)) e
  let _ : HasGroupoid X (contDiffGroupoid ⊤ 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) := by
    constructor
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    rw [Homeomorph.transOpenPartialHomeomorph_eq_trans,
      Homeomorph.transOpenPartialHomeomorph_eq_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.trans_assoc c.symm,
      ← OpenPartialHomeomorph.trans_assoc e.symm.toOpenPartialHomeomorph,
      ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
      Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_trans]
    exact (contDiffGroupoid ⊤ 𝓘(ℝ, EuclideanSpace ℝ (Fin d))).compatible hc hc'
  exact IsManifold.mk' _ _ _

private def realization {n : ℕ} (K : Set (Finset (Fin n))) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∃ σ ∈ K, ∀ i ∉ σ, w i = 0}

private def star {n : ℕ} {K : Set (Finset (Fin n))} (s : Finset (Fin n)) : Set (realization K) :=
  {w | ∀ i ∈ s, 0 < w.val i}

private theorem star_contractible {n : ℕ} {K : Set (Finset (Fin n))}
    {s : Finset (Fin n)} (hs : s.Nonempty) (hne : (star (K := K) s).Nonempty) :
    ContractibleSpace ↥(star (K := K) s) := by
  classical
  let V : Set (Fin n → ℝ) := {w | w ∈ realization K ∧ ∀ i ∈ s, 0 < w i}
  let c : Fin n → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hc₀ (i : Fin n) : 0 ≤ c i := by by_cases hi : i ∈ s <;> simp [c, hi, hcard.le]
  have hc₁ : (∑ i, c i) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => if_neg hi)]
    simp [hcard.ne']
  have hcpos (i : Fin n) (hi : i ∈ s) : 0 < c i := by simp [c, hi, hcard]
  have hface {w : Fin n → ℝ} (hw : w ∈ V) {σ : Finset (Fin n)}
      (hσ : ∀ i ∉ σ, w i = 0) : s ⊆ σ := by
    intro i hi
    by_contra h
    exact (hw.2 i hi).ne' (hσ i h)
  have hstar : StarConvex ℝ c V := by
    intro w hw a b ha hb hab
    obtain ⟨hw₀, hw₁, σ, hσ, hwσ⟩ := hw.1
    have hcσ (i : Fin n) (hi : i ∉ σ) : c i = 0 :=
      if_neg (fun h => hi (hface hw hwσ h))
    refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hc₀ i)) (mul_nonneg hb (hw₀ i)), ?_,
      σ, hσ, fun i hi => by simp [Pi.add_apply, Pi.smul_apply, hcσ i hi, hwσ i hi]⟩, ?_⟩
    · change (∑ i, (a * c i + b * w i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc₁, hw₁]
      simpa using hab
    · intro i hi
      change 0 < a * c i + b * w i
      by_cases h : 0 < a
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hcpos i hi)) (mul_nonneg hb (hw₀ i))
      · have h' : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hc₀ i)) (mul_pos h' (hw.2 i hi))
  obtain ⟨w, hw⟩ := hne
  have hV := hstar.contractibleSpace ⟨w.val, w.property, hw⟩
  let e : (star (K := K) s) ≃ₜ V :=
    { toEquiv := ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
        fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩, fun _ => rfl, fun _ => rfl⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.contractibleSpace_iff.mpr hV

private theorem pull_contractible {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    {V : Set Y} [ContractibleSpace V] (f : C(M, Y)) (g : C(Y, M))
    (h : (g.comp f).Homotopy (ContinuousMap.id M))
    (hg : MapsTo g V (f ⁻¹' V))
    (hh : ∀ (t : unitInterval) (x : M), f x ∈ V → f (h (t, x)) ∈ V) :
    ContractibleSpace ↥(f ⁻¹' V) := by
  let F : C(↥(f ⁻¹' V), V) := f.restrictPreimage V
  let G : C(V, ↥(f ⁻¹' V)) :=
    ⟨fun y => ⟨g y.val, hg y.property⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H : (G.comp F).Homotopy (ContinuousMap.id ↥(f ⁻¹' V)) :=
    { toFun := fun z => ⟨h (z.1, z.2.val), hh z.1 z.2.val z.2.property⟩
      continuous_toFun := (h.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h.apply_zero x.val)
      map_one_left := fun x => Subtype.ext (h.apply_one x.val) }
  obtain ⟨p, hp⟩ := ((id_nullhomotopic V).comp_right G).comp_left F
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨p, (show Homotopic _ _ from ⟨H.symm⟩).trans hp⟩

private theorem cover_of_stars {M : Type*} [TopologicalSpace M] {n : ℕ}
    {K : Set (Finset (Fin n))} (f : C(M, ↥(realization K))) (g : C(↥(realization K), M))
    (h : (g.comp f).Homotopy (ContinuousMap.id M))
    (hg : ∀ (y : ↥(realization K)) i, 0 < y.val i → 0 < (f (g y)).val i)
    (hh : ∀ t x i, 0 < (f x).val i → 0 < (f (h (t, x))).val i) :
    ∃ (m : ℕ) (U : Fin m → Set M),
      (∀ i, IsOpen (U i) ∧ ContractibleSpace ↥(U i)) ∧ (⋃ i, U i) = univ ∧
      ∀ s : Finset (Fin m), s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
        ContractibleSpace ↥(⋂ i ∈ s, U i) := by
  classical
  let U (i : Fin n) : Set M := {x | 0 < (f x).val i}
  have hcon (s : Finset (Fin n)) (hs : s.Nonempty) (hne : (f ⁻¹' star s).Nonempty) :
      ContractibleSpace ↥(f ⁻¹' star s) := by
    obtain ⟨x, hx⟩ := hne
    let _ := star_contractible hs ⟨f x, hx⟩
    exact pull_contractible f g h (fun y hy i hi => hg y i (hy i hi))
      (fun t x hx i hi => hh t x i (hx i hi))
  let I := {i : Fin n // (U i).Nonempty}
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨_, fun i => U (e i).val, ?_, ?_, ?_⟩
  · intro i
    have heq : U (e i).val = f ⁻¹' star {(e i).val} := by ext x; simp [U, star]
    refine ⟨isOpen_lt continuous_const ((continuous_apply _).comp
      (continuous_subtype_val.comp f.continuous)), ?_⟩
    change ContractibleSpace ↥(U (e i).val)
    rw [heq]
    exact hcon _ (Finset.singleton_nonempty _) (heq ▸ (e i).property)
  · refine eq_univ_of_forall fun x => ?_
    have hpos : ∃ i, 0 < (f x).val i := by
      by_contra! hn
      have hz (i : Fin n) : (f x).val i = 0 := le_antisymm (hn i) ((f x).property.1 i)
      simpa [hz] using (f x).property.2.1
    obtain ⟨i, hi⟩ := hpos
    exact mem_iUnion.mpr ⟨e.symm ⟨i, x, hi⟩, by simpa [U] using hi⟩
  · intro s hs hne
    let t := s.image fun i => (e i).val
    have heq : (⋂ i ∈ s, U (e i).val) = f ⁻¹' star t := by
      ext x
      simp [U, star, t]
    rw [heq]
    exact hcon t (hs.image _) (heq ▸ hne)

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
    exact (CWComplex.union (C := (univ : Set X))).symm ▸ Set.mem_univ x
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
  have hf (n : ℕ) : Finite (B n) := Finite.of_injective (q n) (q n).injective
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
    change e (e.symm (CWComplex.map n (q n i) x)) ∈
      (CWComplex.map m (q m ((q m).symm j))) '' closedBall 0 1
    rw [e.apply_symm_apply, (q m).apply_symm_apply]
    exact hj
  · ext x
    simp only [a, pullMap_image, mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : e x ∈ ⋃ n, ⋃ j : J n, CWComplex.closedCell (C := (univ : Set Y)) n j := by
      exact (CWComplex.union (C := (univ : Set Y))).symm ▸ Set.mem_univ (e x)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hn
    refine ⟨n, (q n).symm j, ?_⟩
    rw [(q n).apply_symm_apply]
    exact hj

private theorem pullCW_finite {X : Type} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set Y)] [CWComplex.Finite (univ : Set Y)] (e : X ≃ₜ Y) :
    (letI := pullCW e; CWComplex.Finite (univ : Set X)) := by
  let J (m : ℕ) := Topology.CWComplex.cell (univ : Set Y) m
  let _ (m : ℕ) : Finite (J m) := CWComplex.FiniteType.finite_cell (C := (univ : Set Y)) m
  let _ (m : ℕ) : Small.{0} (J m) := inferInstance
  let q (m : ℕ) : Shrink.{0} (J m) ≃ J m := (equivShrink.{0} _).symm
  let _ := pullCW e
  let _ : CWComplex.FiniteDimensional (univ : Set X) :=
    ⟨(CWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Y))).mono
      fun m hm => ⟨fun i => hm.false (q m i)⟩⟩
  let _ : CWComplex.FiniteType (univ : Set X) := ⟨fun m => Finite.of_injective (q m) (q m).injective⟩
  exact CWComplex.finite_of_finiteDimensional_finiteType _

/-- A finite Hausdorff CW complex has the homotopy type of a finite simplicial realization. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)],
    ∃ (n : ℕ) (K : Set (Finset (Fin n))), Nonempty (X ≃ₕ ↥(realization K))

/-- Choose a simplicial model and maps with a single homotopy on the manifold
that preserves all positive barycentric coordinates. The other composite
need only preserve positivity on the model. -/
def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ⊤ M],
    (∃ (n : ℕ) (K : Set (Finset (Fin n))), Nonempty (M ≃ₕ ↥(realization K))) →
    ∃ (n : ℕ) (K : Set (Finset (Fin n))) (f : C(M, ↥(realization K)))
      (g : C(↥(realization K), M)) (h : (g.comp f).Homotopy (ContinuousMap.id M)),
      (∀ (y : ↥(realization K)) i, 0 < y.val i → 0 < (f (g y)).val i) ∧
      ∀ t x i, 0 < (f x).val i → 0 < (f (h (t, x))).val i

theorem main : H1 → H2 → type_of% @OMA.S_mo_326629.main := by
  intro hfinite hcontrol d M _ _ _ _ _ _ X _ _ _ _ hEquiv
  let _ := small_of_basis M
  let _ := small_of_cw (X := X)
  let eM := (Shrink.homeomorph M : M ≃ₜ Shrink.{0} M).symm
  let eX := (Shrink.homeomorph X : X ≃ₜ Shrink.{0} X).symm
  let _ := eM.isEmbedding.t2Space
  let _ := eM.isEmbedding.secondCountableTopology
  let _ := eM.connectedSpace_iff.mpr ‹ConnectedSpace M›
  let _ := pullAtlas (H := EuclideanSpace ℝ (Fin d)) eM
  let _ := pullSmooth d eM
  let _ := eX.isEmbedding.t2Space
  let _ := pullCW eX
  let _ := pullCW_finite eX
  obtain ⟨n, K, ⟨q⟩⟩ := hfinite (Shrink.{0} X)
  obtain ⟨p⟩ := hEquiv
  obtain ⟨_, _, f, g, h, hg, hh⟩ := hcontrol d (Shrink.{0} M)
    ⟨n, K, ⟨eM.toHomotopyEquiv.trans (p.trans (eX.symm.toHomotopyEquiv.trans q))⟩⟩
  obtain ⟨m, U, hU, hcov, hint⟩ := cover_of_stars f g h hg hh
  refine ⟨m, fun i => eM.symm ⁻¹' U i, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hU i).1.preimage eM.symm.continuous,
      (eM.symm.subtype fun _ => Iff.rfl).contractibleSpace_iff.mpr (hU i).2⟩
  · rw [← preimage_iUnion, hcov, preimage_univ]
  · intro s hs hne
    have heq : (⋂ i ∈ s, eM.symm ⁻¹' U i) = eM.symm ⁻¹' (⋂ i ∈ s, U i) := by
      ext x
      simp
    rw [heq] at hne ⊢
    exact (eM.symm.subtype fun _ => Iff.rfl).contractibleSpace_iff.mpr
      (hint s hs (let ⟨x, hx⟩ := hne; ⟨eM.symm x, hx⟩))

end OMA.R_mo_326629_R1
