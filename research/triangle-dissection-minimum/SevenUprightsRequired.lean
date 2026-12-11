import SixOnlyInterior
import AllInteriorSix
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem seven_uprights_required {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    7≤(Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card := by
  classical
  have six := six_uprights_required b t f T side shape cov dis per corn unique hL sides
  apply Nat.le_of_not_gt
  intro lt
  have num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6 := by omega
  obtain ⟨i,j,k,ij,ik,jk,sat,ba,gik,_,⟨G⟩⟩ := six_only_interior b t f T side shape cov dis per corn unique hL sides num
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  exact sealed_interior_six_impossible b t f T side shape cov dis per
    (fun l => ⟨(corn l).1,small l,(corn l).2.2⟩) (clipped_eq_residual b t f T side shape cov dis corn small pair)
    i j k ij ik jk ba (by linarith) sat G
end TriLower
