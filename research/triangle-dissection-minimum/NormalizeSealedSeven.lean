import SealedSevenClass
import BoundarySevenBalance

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem normalized_sealed_seven {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (gik : t i+t k<1) (gjk : t j+t k<1) (sat : t i+t j=1) (ba : t j<t i)
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=7) :
    Nonempty (SealedTwoInteriorConfig b t f T i j k) ∨
    Nonempty (SealedSevenSplitConfig b t f T i j k) ∨ Nonempty (SealedSevenSplitConfig b t f T j i k) := by
  obtain ⟨G,witness⟩ := sealed_seven_owners b t f T side shape cov dis per corn unique hL sides ij ik jk gik gjk sat ba num
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  apply classify_sealed_seven ij ik jk G dis (fun _ out V l => clipped_up_bounds res out V l) (fun i => (corn i).1) sat witness
  intro a c d ac ad cd
  have H := boundary_seven_balance b t f T shape cov dis corn small G.P G.Q G.R G.E G.pout G.qout G.rout G.eout
    G.pq G.pr G.qr G.pe G.qe G.re G.exhaust ac ad cd
  simpa [(G.inward a).ne'] using H

end TriLower
