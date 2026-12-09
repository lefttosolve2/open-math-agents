import GapOwners

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- If a boundary gap has just one tile contributing a nontrivial interval, that tile
contains both ends of the gap. -/
theorem unique_gap_owner_ends {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (e : {j : Fin n // j ∉ range f})
    (h0 : ∀ i, 0 < t i) (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1)
    (cov : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val)
    (closed : IsClosed (T e.val)) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (gap : t j+t k < 1) (un : ∀ z : {j : Fin n // j ∉ range f}, z ≠ e → ¬ FaceContact b (T z.val) i) :
    cutPoint b t j k ∈ T e.val ∧ cutPoint b t k j ∈ T e.val := by
  let p := cutPoint b t j k
  let q := cutPoint b t k j
  have hpq : p ≠ q := by
    intro eq
    have h := congrArg (b.coord j) eq
    simp [p,q,cut_coord,jk] at h
    linarith
  let F : ℝ → Plane := lineMap p q
  let E := openSegment ℝ p q
  have sub : E ⊆ clipped b t := (clipped_convex b t).openSegment_subset
    (extremePoints_subset (cut_extreme b t h0 small pair jk))
    (extremePoints_subset (cut_extreme b t h0 small pair (Ne.symm jk)))
  have zero (s : ℝ) : b.coord i (F s) = 0 := by
    simp [F,p,q,apply_lineMap,cut_coord,ij,ik]
  let B := ⋃ z : {z : {z : Fin n // z ∉ range f} // z ≠ e},
    {x : Plane | x ∈ T z.val.val ∧ b.coord i x = 0}
  have fin : B.Finite := by
    apply finite_iUnion
    intro z
    apply Subsingleton.finite
    intro x hx y hy
    by_contra! ne
    exact un z.val z.property ⟨x,hx.1,y,hy.1,hx.2,hy.2,ne⟩
  have fi : Function.Injective F := lineMap_injective ℝ hpq
  have cnt := (fin.preimage fi.injOn).countable.dense_compl ℝ
  have op := cnt.open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have D := closed.preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' T e.val := by
    rintro s ⟨hs,nb⟩
    have hE : F s ∈ E := by
      rw [show E=openSegment ℝ p q from rfl,openSegment_eq_image_lineMap]
      exact ⟨s,hs,rfl⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cov ▸ sub hE)
    by_cases he : z=e
    · exact he ▸ hz
    · exact False.elim (nb (mem_iUnion.mpr ⟨⟨z,he⟩,hz,zero s⟩))
  have all := closure_minimal (op.trans (closure_minimal hh D)) D
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  have hp := all (show (0:ℝ) ∈ Icc 0 1 by simp)
  have hq := all (show (1:ℝ) ∈ Icc 0 1 by simp)
  simpa [F,p,q] using And.intro hp hq

end TriLower
