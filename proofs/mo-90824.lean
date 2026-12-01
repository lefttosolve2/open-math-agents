import OMAStatements.S_mo_90824
import Mathlib

/-!
The diagonal from p 0 splits the quadrilateral: twice the shoelace area is
cross(p0, p1, p2) + cross(p0, p2, p3), both positive by convexity, so one of the two triangles
has at least half the area and maxTri / area >= 1/2. The unit square attains 1/2, so the
infimum is 1/2.
-/

namespace OMA.Q90824

open OMA.S_mo_90824

theorem lower (p : Fin 4 → ℝ × ℝ) (hp : IsConvexQuad p) : 1 / 2 ≤ maxTri p / area4 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hA : area4 p = (cross (p 0) (p 1) (p 2) + cross (p 2) (p 3) (p 0)) / 2 := by
    unfold area4 cross
    ring
  have hB : 0 < area4 p := by rw [hA]; linarith
  have t1 : cross (p 0) (p 1) (p 2) / 2 ≤ maxTri p := by
    unfold maxTri triArea
    have : cross (p 0) (p 1) (p 2) ≤ |cross (p 0) (p 1) (p 2)| := le_abs_self _
    have h := le_max_left (max (|cross (p 0) (p 1) (p 2)| / 2) (|cross (p 0) (p 1) (p 3)| / 2))
      (max (|cross (p 0) (p 2) (p 3)| / 2) (|cross (p 1) (p 2) (p 3)| / 2))
    have h' := le_max_left (|cross (p 0) (p 1) (p 2)| / 2) (|cross (p 0) (p 1) (p 3)| / 2)
    linarith
  have t2 : cross (p 2) (p 3) (p 0) / 2 ≤ maxTri p := by
    unfold maxTri triArea
    have e : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by unfold cross; ring
    have : cross (p 2) (p 3) (p 0) ≤ |cross (p 0) (p 2) (p 3)| := by rw [e]; exact le_abs_self _
    have h := le_max_right (max (|cross (p 0) (p 1) (p 2)| / 2) (|cross (p 0) (p 1) (p 3)| / 2))
      (max (|cross (p 0) (p 2) (p 3)| / 2) (|cross (p 1) (p 2) (p 3)| / 2))
    have h' := le_max_left (|cross (p 0) (p 2) (p 3)| / 2) (|cross (p 1) (p 2) (p 3)| / 2)
    linarith
  rw [le_div_iff₀ hB, hA]
  linarith

def sq : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

theorem s0 : sq 0 = (0, 0) := rfl
theorem s1 : sq 1 = (1, 0) := rfl
theorem s2 : sq 2 = (1, 1) := rfl
theorem s3 : sq 3 = (0, 1) := rfl

theorem sq_convex : IsConvexQuad sq := by
  unfold IsConvexQuad cross
  rw [s0, s1, s2, s3]
  norm_num

theorem sq_ratio : maxTri sq / area4 sq = 1 / 2 := by
  unfold maxTri triArea area4 cross
  rw [s0, s1, s2, s3]
  norm_num

end OMA.Q90824

theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  unfold OMA.S_mo_90824.Phi4
  have hmem : (1 / 2 : ℝ) ∈ {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ,
      OMA.S_mo_90824.IsConvexQuad p ∧ r = OMA.S_mo_90824.maxTri p / OMA.S_mo_90824.area4 p} :=
    ⟨OMA.Q90824.sq, OMA.Q90824.sq_convex, OMA.Q90824.sq_ratio.symm⟩
  have hlow : ∀ r ∈ {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ,
      OMA.S_mo_90824.IsConvexQuad p ∧ r = OMA.S_mo_90824.maxTri p / OMA.S_mo_90824.area4 p},
      (1 / 2 : ℝ) ≤ r := by
    rintro r ⟨p, hp, rfl⟩
    exact OMA.Q90824.lower p hp
  apply le_antisymm
  · exact csInf_le ⟨1 / 2, hlow⟩ hmem
  · exact le_csInf ⟨1 / 2, hmem⟩ hlow
