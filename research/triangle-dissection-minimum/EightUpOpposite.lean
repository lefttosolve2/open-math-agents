import EightLevel

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- A positive lower level for an upright tile is the upper level of one of its neighbors. -/
theorem up_opposite_exists {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane)
    (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    {e : Fin n} (U : UpTriangle b (T e)) {k : Fin 3} (ak : 0 < U.a k) :
    ∃ z : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}, UpperContact b k (T z.val) (U.a k) := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have vg (j) : U.v j ∈ T e :=
    (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self j))
  have sub : T e ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ e
  have al (m) : 0 ≤ U.a m := by
    obtain ⟨v,mv⟩ : ∃ v : Fin 3, m≠v := by fin_cases m <;> decide
    have h := sub (vg v)
    rw [b.convexHull_eq_nonneg_coord] at h
    simpa [U.coords,mv] using h m
  have ne : U.v i ≠ U.v j := by
    intro eq
    have h := congrArg (b.coord i) eq
    simp [U.coords,ij] at h
    linarith [U.pos]
  apply upperContact_of_edge_cover (D:={z : Fin n // ¬Nonempty (UpTriangle b (T z))}) (k:=k)
    (T:=fun z => T z.val) (s:=fun z => (side z.val:ℝ)) U (fun z => shape z.val)
    (fun z => dis _ _ (fun he => z.property (he ▸ Nonempty.intro U))) (vg i) (vg j) ne
    (by simp [U.coords,ki]) (by simp [U.coords,kj])
  apply edge_in_nonup (fun z => equilateral_closed (shape z)) cov dis U ne
  intro s hs
  let x := lineMap (U.v i) (U.v j) s
  have c (m : Fin 3) : b.coord m x =
      (1-s)*(U.a m + if m=i then U.g else 0) + s*(U.a m + if m=j then U.g else 0) := by
    simp [x,apply_lineMap,lineMap_apply_ring,U.coords]
  have sz := hs.1
  have so := hs.2
  have cs (m : Fin 3) : U.a m ≤ b.coord m x := by
    rw [c]
    split_ifs <;> nlinarith [mul_pos sz U.pos, mul_pos (sub_pos.mpr so) U.pos,U.pos]
  refine ⟨(U.mem_iff x).2 cs,?_,?_⟩
  · rw [b.interior_convexHull]
    intro m
    change 0 < b.coord m x
    rw [c]
    have H : m=i ∨ m=j ∨ m=k := by omega
    rcases H with H|H|H <;> subst m <;>
      simp [ki,kj,ij,Ne.symm ij] <;>
      nlinarith only [ak,al i,al j,mul_pos sz U.pos,mul_pos (sub_pos.mpr so) U.pos]
  · intro hin
    have low : T e ⊆ (b.coord k) ⁻¹' Ici (U.a k) := fun p h => (U.mem_iff p).1 h k
    have below := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior
      (interior_mono low hin)
    rw [interior_Ici] at below
    change U.a k < b.coord k x at below
    simp [c,ki,kj] at below
    linarith

end TriLower
