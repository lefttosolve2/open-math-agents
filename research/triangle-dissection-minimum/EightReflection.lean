import SixUpBasic
import FullEdge
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem affine_sum_sub (m : Plane →ᵃ[ℝ] ℝ) (x y z : Plane) :
    m (x+y-z) = m x + m y - m z := by
  have h := m.map_vadd x (y -ᵥ z)
  rw [m.linearMap_vsub] at h
  change m ((y-z)+x) = (m y-m z)+m x at h
  rw [show x+y-z=(y-z)+x by abel,h]
  ring

theorem UpTriangle.translate_of_equal_width {b : AffineBasis (Fin 3) ℝ Plane} {X Y : Set Plane}
    (U : UpTriangle b X) (V : UpTriangle b Y) (eq : U.g = V.g) :
    ∃ w : Plane, Y=(fun x => x+w) '' X := by
  let w := V.v 0-U.v 0
  have move (i : Fin 3) (x : Plane) : b.coord i (x+w) = b.coord i x + (V.a i-U.a i) := by
    rw [show x+w=x+V.v 0-U.v 0 by dsimp [w]; abel, affine_sum_sub, U.coords,V.coords,eq]
    ring
  refine ⟨w,?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨y-w, (U.mem_iff _).mpr ?_,sub_add_cancel _ _⟩
    intro i
    have m := move i (y-w)
    rw [sub_add_cancel] at m
    linarith [(V.mem_iff y).mp hy i]
  · rintro ⟨x,hx,rfl⟩
    apply (V.mem_iff _).mpr
    intro i
    rw [move]
    linarith [(U.mem_iff x).mp hx i]

/-- Reflecting an upright tile across its base at height h places its lowest vertex
at height h-g, where g is the normalized side. -/
theorem level_eq_width_of_reflected_touch {b : AffineBasis (Fin 3) ℝ Plane} {X Y : Set Plane}
    (U : UpTriangle b X) (k : Fin 3) {A B : Plane}
    (hA : b.coord k A=U.a k) (hB : b.coord k B=U.a k)
    (reflect : Y=(fun x => A+B-x) '' X) (sub : Y ⊆ convexHull ℝ (range b))
    (touch : FaceTouch b Y k) : U.a k=U.g := by
  have vX : U.v k ∈ X := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self _))
  have vY : A+B-U.v k ∈ Y := reflect ▸ ⟨_,vX,rfl⟩
  have low := sub vY
  rw [b.convexHull_eq_nonneg_coord] at low
  have non := low k
  rw [affine_sum_sub,hA,hB,U.coords,if_pos rfl] at non
  obtain ⟨p,hp,hz⟩ := touch
  rw [reflect] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  rw [affine_sum_sub,hA,hB] at hz
  have bound : X ⊆ (b.coord k) ⁻¹' Iic (U.a k+U.g) := by
    apply (subset_of_eq U.hull).trans
    apply convexHull_min _ (Convex.affine_preimage (b.coord k) (convex_Iic _))
    rintro _ ⟨j,rfl⟩
    change b.coord k (U.v j) ≤ _
    rw [U.coords]
    split_ifs <;> linarith [U.pos]
  have ub : b.coord k x ≤ U.a k+U.g := bound hx
  linarith

end TriLower
