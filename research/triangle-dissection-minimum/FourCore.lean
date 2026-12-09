import FourFaces
import ThreeCore

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- Along an incompletely covered side, the fourth tile has a nontrivial interval of contact. -/
private theorem fourth_contact (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (K : Set Plane)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ K)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hgap : t j + t k < 1) :
    ∃ x ∈ K, ∃ y ∈ K, b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y := by
  let p (s : ℝ) := lineMap (b j) (b k) s
  have c (n : Fin 3) (s : ℝ) : b.coord n (p s) =
      (1-s) * (if n = j then 1 else 0) + s * (if n = k then 1 else 0) := by
    simp [p, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  have hs (s : ℝ) (hl : t j < s) (hr : s < 1-t k) : p s ∈ K := by
    have nh (n : Fin 3) : b.coord n (p s) < 1 - t n := by
      rw [c]
      by_cases hj : n = j
      · subst n
        simp [hjk]
        linarith
      by_cases hk : n = k
      · subst n
        simp [Ne.symm hjk]
        linarith
      simpa [hj,hk] using (sub_pos.mpr (h1 n))
    have hx : p s ∈ convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      intro n
      rw [c]
      have hs0 := ht j
      have hs1 := ht k
      split_ifs <;> linarith
    rcases cov hx with hin | hin
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hin
      exact ((nh n).not_ge (corner_lower b n (ht n).le hn)).elim
    · exact hin
  let l := (2*t j + (1-t k))/3
  let r := (t j + 2*(1-t k))/3
  have hl : t j < l := by dsimp [l]; linarith
  have hlr : l < r := by dsimp [l,r]; linarith
  have hr : r < 1-t k := by dsimp [r]; linarith
  refine ⟨p l, hs _ hl (hlr.trans hr), p r, hs _ (hl.trans hlr) hr, ?_, ?_, ?_⟩
  · simp [c, hij, hik]
  · simp [c, hij, hik]
  · intro h
    have he := congrArg (b.coord k) h
    simp [c, Ne.symm hjk] at he
    linarith

/-- A point with two vanishing barycentric coordinates is one of the three vertices. -/
theorem vertex_of_two_zeros (b : AffineBasis (Fin 3) ℝ Plane) (p : Plane)
    {i j : Fin 3} (hij : i ≠ j) (hi : b.coord i p = 0) (hj : b.coord j p = 0) :
    ∃ k, p = b k := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  have hn (n : Fin 3) (hnk : n ≠ k) : b.coord n p = 0 := by
    have h : n = i ∨ n = j := by omega
    rcases h with rfl | rfl
    · exact hi
    · exact hj
  have hs := b.sum_coord_apply_eq_one p
  rw [Finset.sum_eq_single k (fun n _ h => hn n h) (by simp)] at hs
  refine ⟨k, b.ext_elem ?_⟩
  intro n
  rw [b.coord_apply]
  by_cases h : n = k
  · simpa [h] using hs
  · simpa [h] using hn n h

/-- A fourth triangle cannot cover both boundary gaps of three unequal corner triangles. -/
theorem four_corners_impossible (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1) (hinj : Function.Injective t)
    (w : Fin 3 → Plane) (hsub : convexHull ℝ (range w) ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ convexHull ℝ (range w))
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b))
      ∪ convexHull ℝ (range w))
    (dis : ∀ i j, i ≠ j → Disjoint
      (interior (homothety (b i) (t i) '' convexHull ℝ (range b)))
      (interior (homothety (b j) (t j) '' convexHull ℝ (range b)))) : False := by
  have pair (i j : Fin 3) (h : i ≠ j) : t i + t j ≤ 1 :=
    corner_pair b i j h (ht i) (ht j) (h1 i) (h1 j) (dis i j h)
  have ab := pair 0 1 (by decide)
  have bc := pair 1 2 (by decide)
  have ca := pair 2 0 (by decide)
  have small (i : Fin 3) : t i < 1 := by
    fin_cases i <;> dsimp <;> linarith [ht 0, ht 1, ht 2]
  let contact (i : Fin 3) := ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
    b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y
  have wg (i : Fin 3) : w i ∈ convexHull ℝ (range w) :=
    subset_convexHull ℝ _ (mem_range_self i)
  have nn (i j : Fin 3) : 0 ≤ b.coord i (w j) := by
    have hh := hsub (wg j)
    rw [b.convexHull_eq_nonneg_coord] at hh
    exact hh i
  have impossible {i j : Fin 3} (h : i ≠ j) (c : contact i) (d : contact j) : False := by
    obtain ⟨n,hn,hn'⟩ := TriangleLower.common_vertex_of_two_contacts w _ _ (nn i) (nn j) c d
    obtain ⟨k,hk⟩ := vertex_of_two_zeros b _ h hn hn'
    exact hmiss k (hk ▸ wg n)
  have gaps {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h : t j + t k < 1) : contact i :=
    fourth_contact b t ht small _ cov hij hik hjk h
  have g0 := gaps (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  have g1 := gaps (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
  have g2 := gaps (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
  have ne01 := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ne12 := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
  have ne20 := hinj.ne (show (2 : Fin 3) ≠ 0 by decide)
  by_cases g : t 0 + t 1 < 1
  · by_cases g' : t 1 + t 2 < 1
    · exact impossible (by decide : (2 : Fin 3) ≠ 0) (g2 g) (g0 g')
    · apply impossible (by decide : (2 : Fin 3) ≠ 1) (g2 g) (g1 ?_)
      by_contra! h; exact ne01 (by linarith)
  · have g' : t 1 + t 2 < 1 := by by_contra! h; exact ne20 (by linarith)
    have g'' : t 2 + t 0 < 1 := by by_contra! h; exact ne12 (by linarith)
    exact impossible (by decide : (0 : Fin 3) ≠ 1) (g0 g') (g1 g'')

end TriLower
