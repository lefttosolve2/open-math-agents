import OMAReductions.R_mo_155196_R2
import Mathlib

/-! Step mo-155196.R2.H3: hypothesis H3 of reduction mo-155196.R2
Credit: @nunukim
Nonempty interior of the convex hull forces the affine span to be the whole plane, so the vector
span of the three points has dimension 2. -/

open OMA.S_mo_155196

theorem OMA.solution : OMA.R_mo_155196_R2.H3 := by
  intro v hv
  have htop : affineSpan ℝ (Set.range v) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hv
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ v (n := 2) (by simp),
    ← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
  simp
