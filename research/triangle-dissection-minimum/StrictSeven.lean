import StrictSevenInterior
import StrictSevenSplit

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem strict_seven_upright_four_inverted {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (up : (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card=7)
    (down : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  obtain ⟨G⟩ := strict_seven_owners b t f T side shape cov dis per corn unique hL sides strict up
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have cc (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  by_cases inward : ∀ k, 0<G.E.a k
  · exact strict_seven_interior_impossible b t f T side shape cov dis per cc res inj G inward down
  · push Not at inward
    obtain ⟨k,nonpos⟩ := inward
    have zero := le_antisymm nonpos (clipped_up_bounds res G.eout G.E k).1
    obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
    obtain ⟨H⟩ := strict_seven_split_config b t f T side shape cov dis cc res G i j k ij ki.symm kj.symm zero
    exact strict_seven_split_impossible b t f T side shape cov dis per cc inj strict i j k ij ki.symm kj.symm H down

end TriLower
