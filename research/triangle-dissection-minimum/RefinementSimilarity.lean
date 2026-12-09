import RealDissections

/-! Similarities between equilateral triangles and strict bounds on every tile in a nontrivial dissection. -/

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private noncomputable def moveBasis (b c : AffineBasis (Fin 3) ℝ Plane) : Plane →ᵃ[ℝ] Plane :=
  (Finset.univ.affineCombination ℝ c).comp b.coords

private theorem moveBasis_coord (b c : AffineBasis (Fin 3) ℝ Plane) (x : Plane) (i : Fin 3) :
    c.coord i (moveBasis b c x) = b.coord i x :=
  c.coord_apply_combination_of_mem (Finset.mem_univ _) (b.sum_coord_apply_eq_one x)

private theorem basis_of_equilateral {L : ℝ} {S : Set Plane} (hS : IsEquilateralTriangle L S) :
    ∃ b : AffineBasis (Fin 3) ℝ Plane, S = convexHull ℝ (range b) ∧
      ∀ i j, i ≠ j → dist (b i) (b j) = L := by
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := hS
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  refine ⟨b,by rw [triangleBasis_range],?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [b,dist_comm] <;> exact (dist_comm _ _).trans hCA

/-- A similarity maps either equilateral triangle onto the other at their side-length ratio. -/
theorem equilateral_similarity {L l : ℝ} {S T : Set Plane}
    (hS : IsEquilateralTriangle L S) (hT : IsEquilateralTriangle l T) :
    ∃ F : Plane ≃ᵃ[ℝ] Plane, F '' S = T ∧
      ∀ x y, dist (F x) (F y) = (l/L) * dist x y := by
  obtain ⟨b,rfl,hb⟩ := basis_of_equilateral hS
  obtain ⟨c,rfl,hc⟩ := basis_of_equilateral hT
  have heq (d e : AffineBasis (Fin 3) ℝ Plane) (x : Plane) :
      moveBasis e d (moveBasis d e x) = x := by
    apply d.ext_elem
    intro i
    rw [moveBasis_coord, moveBasis_coord]
  let F := AffineEquiv.ofBijective
    (φ := moveBasis b c) ⟨Function.LeftInverse.injective (heq b c), Function.RightInverse.surjective (heq c b)⟩
  have hco (x : Plane) (i : Fin 3) : c.coord i (F x) = b.coord i x := moveBasis_coord b c x i
  have hv (i : Fin 3) : F (b i) = c i := by
    apply c.ext_elem
    intro j
    rw [hco, b.coord_apply, c.coord_apply]
  refine ⟨F,?_,?_⟩
  · change F.toAffineMap '' _ = _
    rw [image_convexHull, ← range_comp]
    congr 1
    exact congrArg range (funext hv)
  intro x y
  have h1 := equilateral_dist_sq b L hb x y
  have h2 := equilateral_dist_sq c l hc (F x) (F y)
  simp_rw [hco] at h2
  rw [div_mul_eq_mul_div, eq_div_iff hS.1.ne']
  apply (sq_eq_sq₀ (mul_nonneg dist_nonneg hS.1.le) (mul_nonneg hT.1.le dist_nonneg)).mp
  linear_combination (L^2/2)*h2 - (l^2/2)*h1

/-- A distance-scaling affine equivalence preserves equilateral triangles. -/
theorem equilateral_image {s k : ℝ} (hk : 0<k) (F : Plane ≃ᵃ[ℝ] Plane)
    (hd : ∀ x y, dist (F x) (F y) = k*dist x y) {S : Set Plane}
    (h : IsEquilateralTriangle s S) : IsEquilateralTriangle (k*s) (F '' S) := by
  obtain ⟨hs,A,B,C,hAB,hBC,hCA,rfl⟩ := h
  refine ⟨mul_pos hk hs,F A,F B,F C,by rw [hd,hAB],by rw [hd,hBC],by rw [hd,hCA],?_⟩
  change F.toAffineMap '' _ = _
  rw [image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rfl

/-- Every side of a nontrivial perfect dissection is strictly shorter than the outer side. -/
theorem proper_tile_sides {n : ℕ} (hn : 2 ≤ n) {L : ℝ} {S : Set Plane}
    {s : Fin n → ℝ} {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i,T i)=S)
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    ∀ i, s i < L := by
  obtain ⟨P,hP⟩ := real_dissection_profile outer shape cover dis per
  intro i
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hsub : {i,j} ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => (P.p v)^2) hsub
    (fun v _ _ => sq_nonneg _)
  rw [Finset.sum_pair hj.symm,P.area] at h
  have hlt : |P.p i| < 1 := by
    nlinarith [sq_pos_of_ne_zero (P.nonzero j), sq_abs (P.p i), sq_nonneg (|P.p i|-1)]
  rw [← hP]
  simpa using mul_lt_mul_of_pos_right hlt outer.1

end TriLower
