import SixUpContact

open Set OMA.S_oeis_a290653
namespace TriLower

/-- Three side contacts of a non-upright tile away from all outer vertices give its exact
three vertices, in the side order of the outer triangle. -/
theorem nonup_support_points (b : AffineBasis (Fin 3) ℝ Plane) {L s : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {T : Set Plane}
    (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ T) (hnu : ¬ Nonempty (UpTriangle b T))
    (p : Fin 3 → Plane) (mem : ∀ i, p i ∈ T) (zero : ∀ i, b.coord i (p i) = 0) :
    Function.Injective p ∧ T = convexHull ℝ (range p) ∧ ∀ i j, i ≠ j → dist (p i) (p j) = s := by
  have hn (i : Fin 3) : ¬ FaceContact b T i := fun h => hnu (upright_of_contact b hL sides shape hsub h)
  obtain ⟨_,A,B,C,hAB,hBC,hCA,hT⟩ := shape
  let w : Fin 3 → Plane := ![A,B,C]
  have hw : T = convexHull ℝ (range w) := by
    simpa only [w, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hT
  have dist_w (i j : Fin 3) (h : i ≠ j) : dist (w i) (w j) = s := by
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact hAB | exact hBC | exact hCA
            | exact (dist_comm _ _).trans hAB | exact (dist_comm _ _).trans hBC | exact (dist_comm _ _).trans hCA
  have wg (n : Fin 3) : w n ∈ T := hw ▸ subset_convexHull ℝ _ (mem_range_self n)
  have hg (i : Fin 3) : ∃ n, w n = p i := by
    have pos (n : Fin 3) : 0 ≤ b.coord i (w n) := by
      have h := hsub (wg n)
      rw [b.convexHull_eq_nonneg_coord] at h
      exact h i
    obtain ⟨n,hn0⟩ : ∃ n : Fin 3, b.coord i (w n) = 0 := by
      by_contra! nz
      have hh : convexHull ℝ (range w) ⊆ (b.coord i) ⁻¹' Ioi 0 := by
        apply convexHull_min _ ((convex_Ioi (0:ℝ)).affine_preimage _)
        rintro _ ⟨k,rfl⟩
        exact lt_of_le_of_ne (pos k) (nz k).symm
      exact (ne_of_gt (hh (hw ▸ mem i))) (zero i)
    refine ⟨n,?_⟩
    by_contra h
    exact hn i ⟨w n,wg n,p i,mem i,hn0,zero i,h⟩
  choose g eq using hg
  have pinj : Function.Injective p := by
    intro i j hij
    by_contra hn
    obtain ⟨k,hk⟩ := vertex_of_two_zeros b (p i) hn (zero i) (hij ▸ zero j)
    exact hmiss k (hk ▸ mem i)
  have ginj : Function.Injective g := fun i j hij => pinj ((eq i).symm.trans ((congrArg w hij).trans (eq j)))
  refine ⟨pinj, hw.trans (congrArg (convexHull ℝ) ?_), fun i j hij => ?_⟩
  · ext x
    constructor
    · rintro ⟨n,rfl⟩
      obtain ⟨i,rfl⟩ := Finite.surjective_of_injective ginj n
      exact ⟨i,(eq i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨g i,eq i⟩
  · rw [← eq i,← eq j]
    exact dist_w _ _ (ginj.ne hij)

end TriLower
