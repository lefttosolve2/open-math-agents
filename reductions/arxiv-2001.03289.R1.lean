import OMAStatements.S_arxiv_2001_03289
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.R_arxiv_2001_03289_R1

open OMA.S_arxiv_2001_03289

private def tilesSquare (n : ℕ) (P : Set E) : Prop :=
  ∃ f : Fin n → (E ≃ᵢ E), (⋃ i, (f i) '' P) = box 1 1 ∧
    ∀ i j, i ≠ j → Disjoint (interior ((f i) '' P)) (interior ((f j) '' P))

private noncomputable def corners (P : Set E) : ℕ := (P.extremePoints ℝ).ncard

private def isTriangle (T : Set E) : Prop :=
  (∃ S : Finset E, S.card = 3 ∧ T = convexHull ℝ (S : Set E)) ∧ (interior T).Nonempty

/-- Every triangle in this dissection has area an odd-denominator fraction of the tile area. -/
private def oddAreaTriangulation (P : Set E) : Prop :=
  ∃ (m : ℕ) (T : Fin m → Set E),
    (⋃ i, T i) = P ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    ∀ i, isTriangle (T i) ∧
      ∃ (a b : ℕ), Odd b ∧ volume (T i) = ((a : ℝ≥0∞) / b) * volume P

private theorem extremePoints_span {P : Set E} (hP : IsConvexPolygon P) :
    (P.extremePoints ℝ).Finite ∧ convexHull ℝ (P.extremePoints ℝ) = P := by
  obtain ⟨S, rfl⟩ := hP.1
  have hfin := S.finite_toSet.subset
    (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (S : Set E)))
  refine ⟨hfin, ?_⟩
  have hclosed := (hfin.isCompact_convexHull ℝ).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)

private theorem corners_ge_three {P : Set E} (hP : IsConvexPolygon P) :
    3 ≤ corners P := by
  classical
  have ⟨hfin, hHull⟩ := extremePoints_span hP
  let V := P.extremePoints ℝ
  have hspan : affineSpan ℝ V = ⊤ := by
    rw [← affineSpan_convexHull, show convexHull ℝ V = P from hHull]
    exact (hHull ▸ convex_convexHull ℝ V).interior_nonempty_iff_affineSpan_eq_top.mp hP.2
  let instNE : Nonempty V := (AffineSubspace.nonempty_of_affineSpan_eq_top ℝ E E hspan).to_subtype
  let instFin : Fintype V := hfin.fintype
  have hrange : Set.range ((↑) : V → E) = V := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have h := finrank_vectorSpan_range_add_one_le ℝ ((↑) : V → E)
  rw [hrange, AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E hspan, finrank_top,
    finrank_euclideanSpace_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  exact h

private theorem triangle_has_oddAreaTriangulation {P : Set E} (hP : IsConvexPolygon P)
    (h3 : corners P = 3) : oddAreaTriangulation P := by
  have ⟨hfin, hHull⟩ := extremePoints_span hP
  have hcard : hfin.toFinset.card = 3 := (Set.ncard_eq_toFinset_card _ hfin).symm.trans h3
  refine ⟨1, fun _ ↦ P, ?_, ?_, fun _ ↦ ⟨⟨?_, hP.2⟩, 1, 1, by decide, by simp⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨_, hx⟩ := Set.mem_iUnion.mp hx
      exact hx
    · exact fun hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · exact ⟨hfin.toFinset, hcard, by rw [hfin.coe_toFinset, hHull]⟩

/-- The two counts from the angle sums at the vertices of a square dissection. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : Set E), IsConvexPolygon P → tilesSquare n P →
    ∃ (full half : ℕ), n * (corners P - 2) = 2 * full + half + 2 ∧
      3 * full + 2 * half + 4 ≤ n * corners P

/-- Monsky's obstruction to dissecting the unit square into triangles of odd-denominator area. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Fin m → Set E), (⋃ i, T i) = box 1 1 →
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) →
    (∀ i, isTriangle (T i) ∧ ∃ (a b : ℕ), Odd b ∧ volume (T i) = (a : ℝ≥0∞) / b) → False

/-- The remaining pentagons do not give an odd dissection. -/
def H3 : Prop :=
  ∀ (n : ℕ) (P : Set E), Odd n → 3 ≤ n → IsConvexPolygon P → corners P = 5 →
    ¬ oddAreaTriangulation P → ¬ tilesSquare n P

/-- A quadrilateral outside the area obstruction is rectangular if it tiles in odd order. -/
def H4 : Prop :=
  ∀ (n : ℕ) (P : Set E), Odd n → 3 ≤ n → IsConvexPolygon P → corners P = 4 →
    ¬ oddAreaTriangulation P → tilesSquare n P → IsRectangle P

theorem exists_affineMap_eq_isometry (g : E ≃ᵢ E) :
    ∃ f : E →ᵃ[ℝ] E, (f : E → E) = g := by
  let e := g.toRealAffineIsometryEquiv
  exact ⟨e.toAffineIsometry.toAffineMap, by simp [e]⟩

private theorem volume_image_isometry (g : E ≃ᵢ E) (s : Set E) :
    volume (g '' s) = volume s := by
  have h := g.symm.measurePreserving_euclideanHausdorffMeasure 2
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h
  change volume (g.toEquiv '' s) = volume s
  rw [g.toEquiv.image_eq_preimage_symm]
  exact h.measure_preimage_emb g.symm.toHomeomorph.measurableEmbedding s

private theorem interior_ae_eq_of_convex {s : Set E} (hs : Convex ℝ s) :
    interior s =ᵐ[volume] s := by
  have hn : volume (s \ interior s) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure) (hs.addHaar_frontier volume)
  rw [ae_eq_set]
  exact ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset], hn⟩

private theorem volume_box_one : volume (box 1 1) = 1 := by
  have h := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (s := Set.Icc (0 : Fin 2 → ℝ) 1) measurableSet_Icc.nullMeasurableSet
  rw [Real.volume_Icc_pi] at h
  have he : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc (0 : Fin 2 → ℝ) 1 = box 1 1 := by
    ext x
    change (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ↔ _
    simp [box, Fin.forall_fin_two]
    tauto
  simpa [he] using h

private theorem tile_volume {n : ℕ} {P : Set E} (hP : IsConvexPolygon P) (hT : tilesSquare n P) :
    volume P = (n : ℝ≥0∞)⁻¹ := by
  obtain ⟨f, hcover, hd⟩ := hT
  have hPcv : Convex ℝ P := hP.1.elim fun S hs ↦ hs.symm ▸ convex_convexHull ℝ (S : Set E)
  have hAe (i : Fin n) : interior ((f i) '' P) =ᵐ[volume] (f i) '' P := by
    obtain ⟨a, ha⟩ := exists_affineMap_eq_isometry (f i)
    rw [← ha]
    exact interior_ae_eq_of_convex (hPcv.affine_image a)
  have hmeasure : (n : ℝ≥0∞) * volume P = 1 := by
    calc
      _ = ∑' i : Fin n, volume (interior ((f i) '' P)) := by
        simp only [fun i ↦ measure_congr (hAe i), volume_image_isometry, tsum_fintype,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = volume (⋃ i, interior ((f i) '' P)) :=
        (measure_iUnion (fun _ _ hij ↦ hd _ _ hij) (fun _ ↦ isOpen_interior.measurableSet)).symm
      _ = volume (⋃ i, (f i) '' P) := by
        apply measure_congr
        filter_upwards [ae_all_iff.mpr hAe] with x hx
        apply propext
        change x ∈ (⋃ i, interior ((f i) '' P)) ↔ x ∈ (⋃ i, (f i) '' P)
        simp only [Set.mem_iUnion]
        exact exists_congr fun i ↦ iff_of_eq (hx i)
      _ = 1 := by rw [hcover, volume_box_one]
  have hn : (n : ℝ≥0∞) ≠ 0 := by
    intro h
    simp [h] at hmeasure
  exact (ENNReal.mul_right_inj hn (by simp)).mp (hmeasure.trans
    (ENNReal.mul_inv_cancel hn (by simp)).symm)

private theorem isTriangle_image (g : E ≃ᵢ E) {s : Set E} (hs : isTriangle s) :
    isTriangle (g '' s) := by
  classical
  obtain ⟨⟨S, hcard, hS⟩, hInt⟩ := hs
  refine ⟨⟨S.image g, (Finset.card_image_of_injective S g.injective).trans hcard, ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := exists_affineMap_eq_isometry g
    rw [hS, Finset.coe_image, ← ha, a.image_convexHull]
  · change (interior (g.toHomeomorph '' s)).Nonempty
    rw [← g.toHomeomorph.image_interior]
    exact hInt.image g

private theorem no_odd_tiling_of_oddAreaTriangulation (h₂ : H2) {n : ℕ} {P : Set E}
    (hn : Odd n) (hP : IsConvexPolygon P) (hT : tilesSquare n P)
    (hArea : oddAreaTriangulation P) : False := by
  have hv := tile_volume hP hT
  obtain ⟨f, hf, hfd⟩ := hT
  obtain ⟨m, T, hcover, hd, htri⟩ := hArea
  let e : (Fin n × Fin m) ≃ Fin (n * m) := finProdFinEquiv
  let U (p : Fin n × Fin m) := (f p.1) '' T p.2
  let W (k : Fin (n * m)) := U (e.symm k)
  have hsub (j : Fin m) : T j ⊆ P := hcover ▸ Set.subset_iUnion T j
  have hW : (⋃ k, W k) = box 1 1 := by
    rw [show (⋃ k, W k) = ⋃ p, U p from e.symm.surjective.iUnion_comp U]
    rw [Set.iUnion_prod']
    simp only [U, ← Set.image_iUnion, hcover, hf]
  apply h₂ (n * m) W hW
  · intro j k hjk
    let p := e.symm j
    let q := e.symm k
    change Disjoint (interior (U p)) (interior (U q))
    by_cases h : p.1 = q.1
    · have h' : p.2 ≠ q.2 :=
        fun h' ↦ hjk (e.symm.injective (Prod.ext h h'))
      let g := f q.1
      have hfg : f p.1 = g := congrArg f h
      unfold U
      rw [hfg]
      change Disjoint (interior (g.toHomeomorph '' T p.2)) (interior (g.toHomeomorph '' T q.2))
      simp only [← g.toHomeomorph.image_interior]
      exact (hd _ _ h').image g.injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    · exact (hfd _ _ h).mono (interior_mono (Set.image_mono (hsub p.2)))
        (interior_mono (Set.image_mono (hsub q.2)))
  · intro k
    let p := e.symm k
    obtain ⟨ht, a, b, hb, hab⟩ := htri p.2
    refine ⟨isTriangle_image _ ht, a, b * n, hb.mul hn, ?_⟩
    change volume ((f p.1) '' T p.2) = _
    rw [volume_image_isometry, hab, hv, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_assoc]

private theorem corners_le_five (h₁ : H1) {n : ℕ} {P : Set E}
    (hP : IsConvexPolygon P) (hT : tilesSquare n P) : corners P ≤ 5 := by
  obtain ⟨full, half, hAngles, hVertices⟩ := h₁ n P hP hT
  by_contra h
  have hq : 2 * corners P ≤ 3 * (corners P - 2) := by omega
  have hmult : 2 * (n * corners P) ≤ 3 * (2 * full + half + 2) := calc
    _ = n * (2 * corners P) := by ac_rfl
    _ ≤ n * (3 * (corners P - 2)) := Nat.mul_le_mul_left n hq
    _ = 3 * (n * (corners P - 2)) := by ac_rfl
    _ = _ := by rw [hAngles]
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2001_03289.main := by
  intro h₁ h₂ h₃ h₄ n hn hn3 P hP hT
  have hlo := corners_ge_three hP
  have hhi := corners_le_five h₁ hP hT
  have hArea : ¬ oddAreaTriangulation P := no_odd_tiling_of_oddAreaTriangulation h₂ hn hP hT
  have hnot3 : corners P ≠ 3 := fun h ↦ hArea (triangle_has_oddAreaTriangulation hP h)
  have hnot5 : corners P ≠ 5 := fun h ↦ h₃ n P hn hn3 hP h hArea hT
  exact h₄ n P hn hn3 hP (by omega) hArea hT

end OMA.R_arxiv_2001_03289_R1
