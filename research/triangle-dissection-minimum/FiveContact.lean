import FiveMetric
import FiveBoundary

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem contact_excludes_other_face (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {T : Set Plane} {s : ℝ}
    (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ T) {i j : Fin 3} (hij : i ≠ j)
    (hcon : FaceContact b T i) : ¬ FaceTouch b T j := by
  obtain ⟨hs,P,Q,R,pq,qr,rp,hT⟩ := shape
  let w : Fin 3 → Plane := ![P,Q,R]
  have hw : T = convexHull ℝ (range w) := by
    simpa only [w,Matrix.range_cons,Matrix.range_empty,Set.singleton_union,insert_empty_eq] using hT
  have eqd (v z : Fin 3) (h : v ≠ z) : dist (w v) (w z) = s := by
    fin_cases v <;> fin_cases z <;>
      first | exact (h rfl).elim | exact pq | exact qr | exact rp
            | exact (dist_comm _ _).trans pq | exact (dist_comm _ _).trans qr | exact (dist_comm _ _).trans rp
  have wg (n : Fin 3) : w n ∈ T := hw ▸ subset_convexHull ℝ _ (mem_range_self n)
  have nn (r v : Fin 3) : 0 ≤ b.coord r (w v) := by
    have hh := hsub (wg v)
    rw [b.convexHull_eq_nonneg_coord] at hh
    exact hh r
  obtain ⟨x,hx,y,hy,xi,yi,xy⟩ := hcon
  obtain ⟨u,v,uv,ui,vi⟩ := TriangleLower.two_generators_on_face (b.coord i) w (nn i)
    (hw ▸ hx) (hw ▸ hy) xi yi xy
  rintro ⟨p,hp,pj⟩
  obtain ⟨z,zj⟩ : ∃ z, b.coord j (w z) = 0 := by
    by_contra! ne
    have hh : convexHull ℝ (range w) ⊆ (b.coord j) ⁻¹' Ioi 0 := by
      apply convexHull_min _ (Convex.affine_preimage _ (convex_Ioi 0))
      rintro _ ⟨v,rfl⟩
      exact lt_of_le_of_ne (nn j v) (ne v).symm
    exact (ne_of_gt (hh (hw ▸ hp))) pj
  have bad (v : Fin 3) (hi : b.coord i (w v) = 0) (hj : b.coord j (w v) = 0) : False := by
    obtain ⟨k,hk⟩ := vertex_of_two_zeros b _ hij hi hj
    exact hmiss k (hk ▸ wg v)
  by_cases hu : z = u
  · exact bad u ui (hu ▸ zj)
  by_cases hv : z = v
  · exact bad v vi (hv ▸ zj)
  have uv' := eqd u v uv
  have dez := boundary_apex b hL sides hij (uv'.symm ▸ hs) ((eqd u z (Ne.symm hu)).trans uv'.symm)
    ((eqd v z (Ne.symm hv)).trans uv'.symm) ui vi zj (nn i z) (nn j u) (nn j v)
  exact dez.elim (bad u ui) (bad v vi)

end TriLower
