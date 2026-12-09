import ThreeCore

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- Positive homotheties about the same vertex contain a common interior point. -/
theorem same_corner_overlap (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    ¬ Disjoint (interior (homothety (b i) a '' convexHull ℝ (range b)))
      (interior (homothety (b i) c '' convexHull ℝ (range b))) := by
  let g := min a c / 3
  have hg : 0 < g := div_pos (lt_min ha hc) (by norm_num)
  have hga : 2*g < a := by dsimp [g]; linarith [min_le_left a c, min_le_right a c, lt_min ha hc]
  have hgc : 2*g < c := by dsimp [g]; linarith [min_le_left a c, min_le_right a c, lt_min ha hc]
  let w (k : Fin 3) := g + (if k = i then 1-3*g else 0)
  have hw : ∑ k, w k = 1 := by simp [w, Finset.sum_add_distrib]
  let p := Finset.univ.affineCombination ℝ b w
  have hmem (s : ℝ) (hs : 0 < s) (hs' : 2*g < s) :
      p ∈ interior (homothety (b i) s '' convexHull ℝ (range b)) := by
    apply corner_interior b i hs
    intro j
    have hj : b.coord j p = w j := b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
    rw [hj]
    by_cases h : j = i <;> simp [h,w] <;> linarith
  exact fun h => Set.disjoint_left.mp h (hmem a ha hga) (hmem c hc hgc)

/-- Equal-ratio homotheties about different centers differ by a translation. -/
theorem homothety_translate (A B : Plane) (s : ℝ) (U : Set Plane) :
    homothety B s '' U = (fun x => x + (1-s) • (B-A)) '' (homothety A s '' U) := by
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  simp only [homothety_eq_lineMap, lineMap_apply_module]
  module

end TriLower
