import SealedSixClass
import SealedSplitImpossible
import BoundarySixBalance
import GlobalStrictSix
import TenOrdered
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Six upright tiles force a completely filled side and an interior upright tile. -/
theorem six_only_interior {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6) :
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 ∧ t j<t i ∧ t i+t k<1 ∧ t j+t k<1 ∧
      Nonempty (SealedInteriorConfig b t f T i j k) := by
  classical
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have cs (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  have strict := fun h => strict_six_uprights_impossible b t f T side shape cov dis per corn unique hL sides h num.le
  obtain ⟨i,j,k,ij,ik,jk,sat,gt,gik,gjk⟩ := ordered_filled_side inj pair strict
  obtain ⟨G⟩ := sealed_six_owners b t f T side shape cov dis per corn unique hL sides ij ik jk gik gjk num
  have bal (a c d : Fin 3) (ac : a≠c) (ad : a≠d) (cd : c≠d) := boundary_six_balance b t f T
    shape cov dis corn small G.P G.Q G.R G.pout G.qout G.rout G.pq G.pr G.qr G.exhaust ac ad cd
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  refine ⟨i,j,k,ij,ik,jk,sat,gt,gik,gjk,?_⟩
  rcases classify_sealed_six ij ik jk G dis (fun _ out U l => clipped_up_bounds res out U l)
    (fun l => (corn l).1) sat bal with h|h|h
  · exact h
  · exact (sealed_split_impossible b t f T side shape cov dis per cs inj pair ij ik jk sat gik gjk h.some).elim
  · exact (sealed_split_impossible b t f T side shape cov dis per cs inj pair ij.symm jk ik
      (by linarith) gjk gik h.some).elim

end TriLower
