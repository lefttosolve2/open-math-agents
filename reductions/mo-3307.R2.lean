import OMAStatements.S_mo_3307

/-!
# Finite empty rectangles suffice for the uniform-density Danzer question

The uniform density condition bounds the number of points in every sufficiently
large disk. It therefore suffices to find a finite empty rectangle of area at
least twice the prescribed triangle area at one arbitrarily large scale. Three
corners of that rectangle give the desired triangle by the right-triangle area
formula. The disk containment keeps the triangle away from points discarded
when passing to the finite set.

Credit: @para1lel
-/

namespace OMA.R_mo_3307_R2

open Metric MeasureTheory

/-- Finite dispersion at arbitrarily large disk radii with a quadratic point budget. -/
def H1 : Prop :=
  ∀ A R : ℝ, 0 < A → ∃ r ≥ R, 0 < r ∧
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (↑P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball 0 r →
      (P.card : ℝ) ≤ 2 * Real.pi * r ^ 2 →
      ∃ (p u v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
        0 < a ∧ 0 < b ∧ 2 * A ≤ a * b ∧
        let rectangle := convexHull ℝ {p, p + a • u, p + b • v, p + a • u + b • v}
        rectangle ⊆ ball 0 r ∧ Disjoint rectangle (↑P : Set (EuclideanSpace ℝ (Fin 2)))

/-- The Euclidean area of the triangle given by two perpendicular legs. -/
def H2 : Prop :=
  ∀ (p u v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 →
    0 < a → 0 < b → volume (convexHull ℝ {p, p + a • u, p + b • v}) =
      ENNReal.ofReal (a * b / 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_3307.main := by
  classical
  intro hDispersion hArea S hDensity A
  obtain ⟨R, hR⟩ := hDensity 1 zero_lt_one
  obtain ⟨r, hr, _, hRect⟩ := hDispersion (max A 1) R (lt_of_lt_of_le zero_lt_one (le_max_right A 1))
  obtain ⟨hFinite, hCount⟩ := hR 0 r hr
  let P := hFinite.toFinset
  have hP : (P : Set (EuclideanSpace ℝ (Fin 2))) = S ∩ ball 0 r := hFinite.coe_toFinset
  have hCard : (P.card : ℝ) ≤ 2 * Real.pi * r ^ 2 := by
    change (hFinite.toFinset.card : ℝ) ≤ _
    rw [← Set.ncard_eq_toFinset_card _ hFinite]
    have hUpper := (abs_le.mp hCount).2
    linarith
  obtain ⟨p, u, v, a, b, hu, hv, huv, ha, hb, hAB, hInside, hAvoid⟩ :=
    hRect P (by rw [hP]; exact Set.inter_subset_right) hCard
  have hTriangle : convexHull ℝ {p, p + a • u, p + b • v} ⊆
      convexHull ℝ {p, p + a • u, p + b • v, p + a • u + b • v} := by
    apply convexHull_mono
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨by simp, by simp, by simp⟩
  refine ⟨p, p + a • u, p + b • v, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx hxS => ?_
    exact Set.disjoint_left.mp hAvoid (hTriangle hx) (by rw [hP]; exact ⟨hxS, hInside (hTriangle hx)⟩)
  · rw [hArea p u v a b hu hv huv ha hb]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left A 1])

end OMA.R_mo_3307_R2
