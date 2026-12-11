import FourGlue
import ClipCount
import TwoUnion
import Residual

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem corner_scales {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane)
    (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x + v) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) :
    Function.Injective t ∧ (∀ i, t i < 1) ∧ ∀ i j, i ≠ j → t i + t j ≤ 1 := by
  have pair (i j : Fin 3) (hij : i ≠ j) : t i + t j ≤ 1 := by
    apply corner_pair b i j hij (corn i).1 (corn j).1 (corn i).2.1 (corn j).2.1
    rw [← (corn i).2.2, ← (corn j).2.2]
    exact dis _ _ (f.injective.ne hij)
  refine ⟨?_, ?_, pair⟩
  · intro i j heq
    by_contra hne
    apply perfect _ _ (f.injective.ne hne) ((1-t i) • (b j-b i))
    rw [(corn j).2.2,(corn i).2.2, ← heq]
    exact homothety_translate _ _ _ _
  · intro i
    obtain ⟨j,hj⟩ := exists_ne i
    linarith [pair j i hj, (corn j).1]

private theorem residual_two (f : Fin 3 ↪ Fin 5) (T : Fin 5 → Set Plane) :
    ∃ j k : Fin 5, (⋃ p : {i : Fin 5 // i ∉ range f}, T p.val) = T j ∪ T k := by
  classical
  have hcard : Fintype.card (↥(range f)ᶜ) = 2 := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    decide
  let e : Fin 2 ≃ ↥(range f)ᶜ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(e 0).val,(e 1).val,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨k,rfl⟩ := e.surjective j
    fin_cases k
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨e 0,h⟩
    · exact mem_iUnion.mpr ⟨e 1,h⟩

private theorem five_obstruction (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin 5 → ℕ)
    (T : Fin 5 → Set Plane) (f : Fin 3 ↪ Fin 5) (t : Fin 3 → ℝ)
    (ht : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hinj : Function.Injective t)
    (pair : ∀ i j, i ≠ j → t i + t j ≤ 1)
    (hc : clipped b t = ⋃ p : {j : Fin 5 // j ∉ range f}, T p.val) : False := by
  obtain ⟨j,k,heq⟩ := residual_two f T
  have hull := hc.trans heq
  obtain ⟨v,hv,he⟩ := clipped_five_extreme b t h0 h1 hinj pair
  exact not_five_extreme_two_triangles (ht j) (ht k) (hull ▸ clipped_convex b t) v hv (hull ▸ he)

/-- No perfect equilateral dissection has five tiles. -/
theorem not_five : ¬ HasPerfectDissection 5 := by
  intro d
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,_⟩ := dissection_corners (by decide : 2 ≤ 5) d
  obtain ⟨hinj,hsmall,hpair⟩ := corner_scales b T f t dis per corn
  exact five_obstruction b side T f t shape (fun i => (corn i).1) hsmall hinj hpair
    (clipped_eq_residual b t f T side shape cov dis corn hsmall hpair)

end TriLower
