import FourCore
import Three

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

private theorem fourth_tile (f : Fin 3 ↪ Fin 4) :
    ∃ e, (∀ i, e ≠ f i) ∧ ∀ j, j = e ∨ ∃ i, j = f i := by
  classical
  let F := Finset.univ.image f
  have hf : F.card = 3 := by simp [F, Finset.card_image_of_injective _ f.injective]
  have h : F.card < (Finset.univ : Finset (Fin 4)).card := by simp [hf]
  obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have heq : insert e F = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem he,hf]
  refine ⟨e, ?_, ?_⟩
  · intro i hi
    exact he (by simp [F,hi])
  · intro j
    have hj : j ∈ insert e F := heq ▸ Finset.mem_univ j
    simpa [F,eq_comm] using hj

theorem four_tiles_impossible (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin 4 → ℕ)
    (T : Fin 4 → Set Plane) (f : Fin 3 ↪ Fin 4) (t : Fin 3 → ℝ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j = f i) : False := by
  obtain ⟨e,he,hj⟩ := fourth_tile f
  obtain ⟨_,p,q,r,_,_,_,hT⟩ := shape e
  let w : Fin 3 → Plane := ![p,q,r]
  have hew : T e = convexHull ℝ (range w) := by
    simpa only [w,Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hT
  have hors (i) := (corn i).2.2
  apply four_corners_impossible b t (fun i => (corn i).1) (fun i => (corn i).2.1) _ w
  · rw [← hew, ← cov]
    exact subset_iUnion T e
  · rw [← hew]
    exact fun i h => he i (unique i e h)
  · rw [← hew]
    intro x hx
    obtain ⟨j,h⟩ := mem_iUnion.mp (cov.symm ▸ hx)
    rcases hj j with rfl | ⟨i,rfl⟩
    · exact Or.inr h
    · exact Or.inl (mem_iUnion.mpr ⟨i,hors i ▸ h⟩)
  · intro i j h
    rw [← hors i, ← hors j]
    exact dis _ _ (f.injective.ne h)
  · intro i j hij
    by_contra hn
    apply perfect _ _ (f.injective.ne hn) ((1-t i) • (b j-b i))
    rw [hors j,hors i,← hij]
    exact homothety_translate _ _ _ _

/-- Every nontrivial perfect equilateral dissection has more than four tiles. -/
theorem not_four : ¬ HasPerfectDissection 4 := by
  intro h
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,un⟩ := dissection_corners (by decide : 2 ≤ 4) h
  exact four_tiles_impossible b side T f t shape cov dis per corn un

end TriLower
