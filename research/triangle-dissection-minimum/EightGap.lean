import GapOwners
import SixUpBasic

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- A boundary upright triangle containing the two cut points of a gap has exactly
the missing width and its two nonzero barycentric lower bounds are the adjacent scales. -/
theorem gap_owner_dimensions (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) {T : Set Plane} (U : UpTriangle b T) (sub : T ⊆ convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (left : cutPoint b t j k ∈ T) (right : cutPoint b t k j ∈ T)
    (dis : ∀ n, Disjoint (interior T)
      (interior (homothety (b n) (t n) '' convexHull ℝ (range b)))) :
    U.a i = 0 ∧ U.a k = t j ∧ U.a j = t k ∧ U.g = 1-t j-t k := by
  have vg (n) : U.v n ∈ T :=
    (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self n))
  have coord_pos {p : Plane} (hp : p ∈ T) (n) : 0 ≤ b.coord n p := by
    have h := sub hp
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h n
  have al (n) : 0 ≤ U.a n := by
    obtain ⟨m,hm⟩ : ∃ m : Fin 3, n ≠ m := by fin_cases n <;> decide
    simpa [U.coords,hm] using coord_pos (vg m) n
  have ai : U.a i = 0 := by
    have l := (U.mem_iff _).1 left i
    simp [cut_coord,ij,ik] at l
    exact le_antisymm l (al i)
  have r (j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (cut : cutPoint b t j k ∈ T) : U.a k = t j := by
    have su (x : Plane) : b.coord i x + b.coord j x + b.coord k x = 1 := by
      have u : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
        ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
      have l := b.sum_coord_apply_eq_one x
      rw [u] at l
      simpa [ij,ik,jk,add_assoc] using l
    let C := UpTriangle.corner b j (t j) (h0 j)
    have ak : U.a k ≤ t j := by
      simpa [cut_coord,Ne.symm jk] using (U.mem_iff _).1 cut k
    have inC {p : Plane} (hp : p ∈ T) (jpos : 1-t j ≤ b.coord j p) :
        p ∈ homothety (b j) (t j) '' convexHull ℝ (range b) := by
      apply (C.mem_iff p).2
      intro n
      by_cases h : n = j
      · subst n; simpa [C,UpTriangle.corner] using jpos
      · simpa [C,UpTriangle.corner,h] using coord_pos hp n
    have X := inC cut (by simp [cut_coord,jk])
    have Y : U.v j ∈ homothety (b j) (t j) '' convexHull ℝ (range b) := by
      apply inC (vg j)
      have l := su (U.v j)
      simp [U.coords,ij,Ne.symm jk,ai] at l ⊢
      linarith
    have he := U.inter_subsingleton C (dis j) (show U.v j ∈ T ∩ _ from ⟨vg j,Y⟩) ⟨cut,X⟩
    simpa [U.coords,cut_coord,Ne.symm jk] using congrArg (b.coord k) he
  have ak := r j k ij ik jk left
  have aj := r k j ik ij (Ne.symm jk) right
  refine ⟨ai,ak,aj,?_⟩
  have u : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
  have h := U.sum_lower
  rw [u] at h
  simp [ij,ik,jk,ai,aj,ak] at h
  linarith

end TriLower
