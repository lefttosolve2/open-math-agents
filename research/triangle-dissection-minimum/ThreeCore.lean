import OMAStatements.S_oeis_a290653

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

private theorem coord_hom (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (r : ℝ) (p : Plane) :
    b.coord j (homothety (b i) r p) =
      (1-r) * (if j = i then 1 else 0) + r * b.coord j p := by
  rw [homothety_eq_lineMap, apply_lineMap, lineMap_apply_ring, b.coord_apply]

theorem corner_lower (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) {p : Plane}
    (hp : p ∈ homothety (b i) t '' convexHull ℝ (range b)) :
    1 - t ≤ b.coord i p := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [b.convexHull_eq_nonneg_coord] at hx
  simpa [coord_hom] using (le_add_of_nonneg_right (mul_nonneg ht (hx i)) :
    1 - t ≤ 1 - t + t * b.coord i x)

theorem corner_interior (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    {t : ℝ} (ht : 0 < t) {p : Plane}
    (hp : ∀ j, (if j = i then 1 - t else 0) < b.coord j p) :
    p ∈ interior (homothety (b i) t '' convexHull ℝ (range b)) := by
  apply (homothety_isOpenMap (b i) t ht.ne').image_interior_subset
  refine ⟨homothety (b i) t⁻¹ p, ?_, ?_⟩
  · rw [b.interior_convexHull]
    intro j
    rw [coord_hom]
    have h := hp j
    by_cases hj : j = i
    · simp [hj] at h ⊢
      rw [inv_mul_eq_div]
      apply (mul_lt_mul_iff_of_pos_right ht).mp
      field_simp
      linarith
    · simpa [hj, ht] using mul_pos (inv_pos.mpr ht) (by simpa [hj] using h)
  · simp [← homothety_mul_apply, ht.ne']

theorem corner_pair (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (_hij : i ≠ j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (ha' : a ≤ 1) (hc' : c ≤ 1)
    (hd : Disjoint (interior (homothety (b i) a '' convexHull ℝ (range b)))
      (interior (homothety (b j) c '' convexHull ℝ (range b)))) : a + c ≤ 1 := by
  by_contra! hn
  let g := (a+c-1)/3
  have hg : 0 < g := by dsimp [g]; linarith
  let w (k : Fin 3) := g + (if k = i then 1-a else 0) + (if k = j then 1-c else 0)
  have hw : ∑ k, w k = 1 := by
    simp [w, Finset.sum_add_distrib, g]
    ring
  let p := Finset.univ.affineCombination ℝ b w
  have eqw (k : Fin 3) : b.coord k p = w k :=
    b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  apply (Set.disjoint_left.mp hd) (a := p)
  · apply corner_interior b i ha
    intro k
    rw [eqw]
    dsimp [w]
    split_ifs <;> linarith
  · apply corner_interior b j hc
    intro k
    rw [eqw]
    dsimp [w]
    split_ifs <;> linarith

/-- The three corner homotheties of a nondegenerate planar triangle cannot form a dissection. -/
theorem three_corners_impossible (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1)
    (cov : convexHull ℝ (range b) ⊆ ⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint
      (interior (homothety (b i) (t i) '' convexHull ℝ (range b)))
      (interior (homothety (b j) (t j) '' convexHull ℝ (range b)))) : False := by
  have pair (i j : Fin 3) (h : i ≠ j) : t i + t j ≤ 1 :=
    corner_pair b i j h (ht i) (ht j) (h1 i) (h1 j) (dis i j h)
  have ab := pair 0 1 (by decide)
  have bc := pair 1 2 (by decide)
  have ca := pair 2 0 (by decide)
  let total := ∑ k, (1 - t k)
  have htotal : 1 < total := by dsimp [total]; rw [Fin.sum_univ_three]; linarith
  have small (i : Fin 3) : t i < 1 := by
    fin_cases i <;> dsimp <;> linarith [ht 0, ht 1, ht 2]
  let w (k : Fin 3) := (1-t k) / total
  have hw : ∑ k, w k = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self (by linarith : total ≠ 0)
  let p := Finset.univ.affineCombination ℝ b w
  have eqw (k : Fin 3) : b.coord k p = w k :=
    b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  have hp : p ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro k
    rw [eqw]
    exact div_nonneg (by linarith [small k]) (by linarith)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cov hp)
  have hl := corner_lower b i (ht i).le hi
  rw [eqw] at hl
  exact (not_le_of_gt (div_lt_self (by linarith [small i]) htotal)) hl

end TriLower
