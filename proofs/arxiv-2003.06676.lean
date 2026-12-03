import OMAStatements.S_arxiv_2003_06676

open scoped ComplexOrder

namespace OMA.X_arxiv_2003_06676

private theorem center_small {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x : A) (hx : 0 ≤ x) : ‖x - algebraMap ℝ A (‖x‖/2)‖ ≤ ‖x‖/2 := by
  let r := ‖x‖/2
  let c := algebraMap ℝ A r
  let u := x-c
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hc : c*c = algebraMap ℝ A (r^2) := by rw [map_pow,pow_two]
  have hcomm : Commute c x := Algebra.commutes r x
  have hxx : x ≤ c+c := by
    have h := (CStarAlgebra.norm_le_iff_le_algebraMap x (norm_nonneg x) hx).mp le_rfl
    rw [← map_add, show r+r = ‖x‖ by dsimp [r]; ring]
    exact h
  have hp : 0 ≤ x*(c+c-x) := Commute.mul_nonneg hx (sub_nonneg.mpr hxx)
    ((hcomm.symm.add_right hcomm.symm).sub_right (Commute.refl _))
  have hstar : star u = u := by
    unfold u
    rw [star_sub,(IsSelfAdjoint.of_nonneg hx).star_eq]
    rw [(IsSelfAdjoint.algebraMap A (.all r)).star_eq]
  have he : x*(c+c-x) = algebraMap ℝ A (r^2) - star u*u := by
    rw [← hc,hstar]
    simp only [u,mul_sub,sub_mul,mul_add,hcomm.eq]
    abel
  have hn : ‖star u*u‖ ≤ r^2 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg u)).mpr
      (sub_nonneg.mp (he ▸ hp))
  rw [CStarRing.norm_star_mul_self] at hn
  exact (sq_le_sq₀ (norm_nonneg _) hr).mp (by simpa only [sq] using hn)

private theorem comm_bound {A : Type*} [CStarAlgebra A] (x y : A) :
    ‖x*y-y*x‖ ≤ 2*‖x‖*‖y‖ := by
  calc
    _ ≤ ‖x*y‖ + ‖y*x‖ := norm_sub_le _ _
    _ ≤ ‖x‖*‖y‖ + ‖y‖*‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem center_left {A : Type*} [CStarAlgebra A] (x y : A) (r : ℝ) :
    (x-algebraMap ℝ A r)*y-y*(x-algebraMap ℝ A r) = x*y-y*x := by
  rw [sub_mul,mul_sub,Algebra.commutes r y]
  abel

private theorem center_right {A : Type*} [CStarAlgebra A] (x y : A) (r : ℝ) :
    x*(y-algebraMap ℝ A r)-(y-algebraMap ℝ A r)*x = x*y-y*x := by
  rw [sub_mul,mul_sub,Algebra.commutes r x]
  abel

end OMA.X_arxiv_2003_06676

open OMA.X_arxiv_2003_06676

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  let A := H →L[ℂ] H
  let B' := B-algebraMap ℝ A (‖B‖/2)
  let C' := C-algebraMap ℝ A (‖C‖/2)
  have hB' : ‖B'‖ ≤ ‖B‖/2 := center_small B hB
  constructor
  · rw [← center_left B C (‖B‖/2)]
    calc
      _ ≤ 2*‖B'‖*‖C‖ := comm_bound _ _
      _ ≤ 2*(‖B‖/2)*‖C‖ := by gcongr
      _ = _ := by ring
  · intro hC
    have hC' : ‖C'‖ ≤ ‖C‖/2 := center_small C hC
    rw [← center_left B C (‖B‖/2),← center_right B' C (‖C‖/2)]
    calc
      _ ≤ 2*‖B'‖*‖C'‖ := comm_bound _ _
      _ ≤ 2*(‖B‖/2)*(‖C‖/2) := by gcongr
      _ = _ := by ring
