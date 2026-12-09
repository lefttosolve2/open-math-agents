import ThreeBridge
import Shape
import FourCorners

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- In any nontrivial dissection each outer vertex has exactly one tile, a homothetic copy
of the outer triangle centered at that vertex. These three tiles are distinct. -/
theorem dissection_corners_equilateral {n : ℕ} (hn : 2 ≤ n) (d : HasPerfectDissection n) :
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane)
      (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ),
      (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
      (⋃ i, T i) = convexHull ℝ (range b) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) ∧
      (∀ i j, b i ∈ T j → j = f i) ∧
      (∃ L > 0, ∀ i j, i ≠ j → dist (b i) (b j) = L) := by
  obtain ⟨L,S,side,T,hS,ht,hu,hd,hperf⟩ := d
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := hS
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  have hr : range b = {A,B,C} := triangleBasis_range _
  have hv (i : Fin 3) : b i ∈ convexHull ℝ {A,B,C} :=
    subset_convexHull ℝ _ (hr ▸ mem_range_self i)
  have hdv (i j : Fin 3) (h : i ≠ j) : dist (b i) (b j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [b, dist_comm] <;> exact (dist_comm _ _).trans hCA
  obtain ⟨f,hfi,hf⟩ := corner_owners hn ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ ht hu hd b hv hdv
  have rot (x y z : Plane) : ({x,y,z} : Set Plane) = {y,z,x} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have corner (i : Fin 3) (j : Fin n) (hj : b i ∈ T j) :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ T j = homothety (b i) t '' convexHull ℝ (range b) := by
    have hs : T j ⊆ convexHull ℝ {A,B,C} := hu ▸ subset_iUnion T j
    rw [hr]
    fin_cases i
    · exact corner_shape hL hAB hBC hCA (ht j) hs hj
    · rw [rot A B C] at hs ⊢
      exact corner_shape hL hBC hCA hAB (ht j) hs hj
    · rw [← rot C A B] at hs ⊢
      exact corner_shape hL hCA hAB hBC (ht j) hs hj
  choose t h0 h1 heq using fun i => corner i (f i) (hf i)
  refine ⟨b,side,T,⟨f,hfi⟩,t,ht,hr ▸ hu,hd,hperf,fun i => ⟨h0 i,h1 i,heq i⟩,?_,L,hL,hdv⟩
  intro i j hj
  by_contra hne
  obtain ⟨u,hu0,_,huj⟩ := corner i j hj
  have hdis := hd j (f i) hne
  rw [huj,heq i] at hdis
  exact same_corner_overlap b i hu0 (h0 i) hdis

theorem dissection_corners {n : ℕ} (hn : 2 ≤ n) (d : HasPerfectDissection n) :
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane)
      (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ),
      (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
      (⋃ i, T i) = convexHull ℝ (range b) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) ∧
      (∀ i j, b i ∈ T j → j = f i) := by
  obtain ⟨b,side,T,f,t,ht,hu,hd,hp,hc,huniq,_⟩ := dissection_corners_equilateral hn d
  exact ⟨b,side,T,f,t,ht,hu,hd,hp,hc,huniq⟩

theorem not_three : ¬ HasPerfectDissection 3 := by
  intro d
  obtain ⟨b,_,T,f,t,_,hu,hd,_,hc,_⟩ := dissection_corners (by decide) d
  apply three_corners_impossible b t (fun i => (hc i).1) (fun i => (hc i).2.1)
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu ▸ hx)
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective f.injective j
    exact mem_iUnion.mpr ⟨i,(hc i).2.2 ▸ hj⟩
  · intro i j hij
    simpa only [← (hc i).2.2, ← (hc j).2.2] using hd (f i) (f j) (f.injective.ne hij)

end TriLower
