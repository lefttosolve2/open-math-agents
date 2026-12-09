import Three
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- The portion of the outer triangle left after its three corners are cut off. -/
def clipped (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) : Set Plane :=
  {x | ∀ i, 0 ≤ b.coord i x ∧ b.coord i x ≤ 1-t i}

theorem clipped_convex (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) :
    Convex ℝ (clipped b t) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a c ha hc hac i
  have eq : b.coord i (a • x+c • y) = a*b.coord i x+c*b.coord i y := by
    simpa [AffineMap.lineMap_apply_module,show 1-c=a by linarith] using (b.coord i).apply_lineMap x y c
  rw [eq]
  constructor
  · exact add_nonneg (mul_nonneg ha.le (hx i).1) (mul_nonneg hc.le (hy i).1)
  · nlinarith [mul_le_mul_of_nonneg_left (hx i).2 ha.le, mul_le_mul_of_nonneg_left (hy i).2 hc.le,
      show a*(1-t i)+c*(1-t i)=1-t i by rw [← add_mul,hac,one_mul]]

noncomputable def cutPoint (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (i j : Fin 3) :=
  lineMap (b i) (b j) (t i)

theorem cut_coord (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (i j k : Fin 3) :
    b.coord k (cutPoint b t i j) =
    (1-t i)*(if k=i then 1 else 0) + t i*(if k=j then 1 else 0) := by
  rw [cutPoint, apply_lineMap, lineMap_apply_ring,b.coord_apply,b.coord_apply]

theorem cut_extreme (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1)
    (pair : ∀ i j, i ≠ j → t i + t j ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    cutPoint b t i j ∈ (clipped b t).extremePoints ℝ := by
  have mem : cutPoint b t i j ∈ clipped b t := by
    intro k
    rw [cut_coord]
    by_cases h : k=i
    · subst k; simp [hij,(h1 i).le]
    by_cases h' : k=j
    · subst k; simp [h,(h0 i).le]; linarith [pair i j hij]
    · simp [h,h',(h1 k).le]
  refine mem_extremePoints_iff_left.mpr ⟨mem,?_⟩
  intro x hx y hy hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨s,hs,he⟩ := hz
  have mix (a : Fin 3) := congrArg (b.coord a) he
  simp only [apply_lineMap,lineMap_apply_ring,cut_coord] at mix
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have hs0 := hs.1
  have hs1 := hs.2
  have hi := mix i
  have hk := mix k
  simp [hij] at hi
  simp [hki,hkj] at hk
  have xi : b.coord i x = 1-t i := by
    have hx' := (hx i).2
    by_contra! h
    have hlt : b.coord i x < 1-t i := lt_of_le_of_ne hx' h
    have hpos := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hlt)
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr (hy i).2)]
  have xk : b.coord k x = 0 := by
    have hx' := (hx k).1
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr hs1) (lt_of_le_of_ne hx' (Ne.symm h))
    nlinarith [mul_nonneg hs0.le (hy k).1]
  have same (a : Fin 3) (ha : a ≠ j) :
      b.coord a x = b.coord a (cutPoint b t i j) := by
    have cases : a = i ∨ a = k := by omega
    rcases cases with rfl | rfl
    · simpa [cut_coord,hij] using xi
    · simpa [cut_coord,hki,hkj] using xk
  apply b.ext_elem
  intro a
  by_cases ha : a=j
  · subst a
    have ssum : ∑ n, (b.coord n x - b.coord n (cutPoint b t i j)) = 0 := by
      rw [Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,b.sum_coord_apply_eq_one, sub_self]
    rw [Finset.sum_eq_single j (fun n _ hn => sub_eq_zero.mpr (same n hn)) (by simp)] at ssum
    exact sub_eq_zero.mp ssum
  · exact same a ha

end TriLower
