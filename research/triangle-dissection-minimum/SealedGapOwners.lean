import NineGapOwner
import DownBoundary
import SealedDownSides
import SealedThreeDown
import EightProfile

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem DownTriangle.not_upright {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) : ¬ Nonempty (UpTriangle b T) := by
  rintro ⟨U⟩
  have d0 : D.v 0 ∈ T := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self 0))
  have mem (i) : U.v i ∈ T := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  have q (i : Fin 3) (hi : (0:Fin 3) ≠ i) : U.v i = D.v 0 := by
    apply D.eq_tip_of_min 0 (mem i)
    simpa [U.coords,hi] using (U.mem_iff (D.v 0)).mp d0 0
  have eq := (q 1 (by decide)).trans (q 2 (by decide)).symm
  have u := congrArg (b.coord 1) eq
  simp +decide [U.coords] at u
  linarith [U.pos]

/-- Exactly three inverted tiles force single upright owners of both open boundary gaps. -/
theorem sealed_three_gap_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (sealed : t i+t j=1)
    (larger : t j<t i) (gik : t i+t k<1) (gjk : t j+t k<1)
    (W : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (G : SealedDownProfile W t i j k) :
    ∃ p q, ∃ U : UpTriangle b (T p), ∃ V : UpTriangle b (T q), p ∉ range f ∧ q ∉ range f ∧ p ≠ q ∧
      (U.a j=0 ∧ U.a k=t i ∧ U.a i=t k ∧ U.g=1-t i-t k) ∧
      (V.a i=0 ∧ V.a k=t j ∧ V.a j=t k ∧ V.g=1-t j-t k) := by
  classical
  have sub (d : Fin n) : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T d
  obtain ⟨ac,bc⟩ := G.side_cuts (fun d => sub d.val) ij ik jk sealed larger
  have cl (d) := equilateral_closed (shape d)
  have o := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨p,U,pout,pu⟩ := only_gap_owner_from_down_points b t f T cl cov dis o
    (fun d => (corn d).1) (fun d => (corn d).2.1) (fun d => (corn d).2.2)
    ij.symm jk ik gik (fun d dw => ac ⟨d,dw.some.not_upright⟩)
  obtain ⟨q,V,qout,qv⟩ := only_gap_owner_from_down_points b t f T cl cov dis o
    (fun d => (corn d).1) (fun d => (corn d).2.1) (fun d => (corn d).2.2)
    ij ik jk gjk (fun d dw => bc ⟨d,dw.some.not_upright⟩)
  refine ⟨p,q,U,V,pout,qout,?_,pu,qv⟩
  rintro rfl
  have e := U.lower_unique V j
  linarith [pu.1,qv.2.2.1,(corn k).1]

end TriLower
