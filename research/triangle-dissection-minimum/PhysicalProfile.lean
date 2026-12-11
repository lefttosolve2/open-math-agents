import ProfileFinite
import FiveMetric
open Set OMA.S_oeis_a290653
namespace TriLower

theorem OrientedTile.metric_width {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U : OrientedTile b T) {L s : ℝ} (hL : 0 < L) (hl : ∀ i j, i ≠ j → dist (b i) (b j)=L)
    (shape : IsEquilateralTriangle s T) : |U.signedWidth| *L=s := by
  have all {i j : Fin 3} (ij : i≠j) : dist (U.vertex i) (U.vertex j) = |U.signedWidth| *L := by
    have eq := equilateral_dist_sq b L hl (U.vertex i) (U.vertex j)
    simp only [Fin.sum_univ_three,U.vertex_coord] at eq
    have hh : dist (U.vertex i) (U.vertex j)^2 = (|U.signedWidth| *L)^2 := by
      rw [mul_pow,sq_abs]
      fin_cases i <;> fin_cases j <;> simp_all <;> nlinarith
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hL.le)).1 hh
  have hr : range U.vertex = {U.vertex 0,U.vertex 1,U.vertex 2} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
  have bound {d : ℝ} {X : Set Plane} (ht : IsEquilateralTriangle d X) {p q : Plane}
      (hp : p ∈ X) (hq : q ∈ X) : dist p q ≤ d := by
    obtain ⟨hl,p',q',r',a,bb,c,rfl⟩ := ht
    exact dist_le_side hl.le a bb c hp hq
  have same : IsEquilateralTriangle (|U.signedWidth| *L) T := ⟨mul_pos (abs_pos.mpr U.signed_ne_zero) hL,
    U.vertex 0,U.vertex 1,U.vertex 2,all (by decide),all (by decide),all (by decide),U.hull.trans (congrArg _ hr)⟩
  have one {d : ℝ} (ht : IsEquilateralTriangle d T) : ∃ p ∈ T, ∃ q ∈ T, dist p q=d := by
    obtain ⟨_,p,q,r,hpq,_,_,hT⟩ := ht
    rw [hT]
    exact ⟨p,subset_convexHull ℝ _ (by simp),q,subset_convexHull ℝ _ (by simp),hpq⟩
  obtain ⟨p,hp,q,hq,h⟩ := one same
  obtain ⟨r,hrr,z,hz,h'⟩ := one shape
  exact le_antisymm (h ▸ bound shape hp hq) (h' ▸ bound same hrr hz)

theorem perfect_profile_with_corners {n : ℕ} (hn : 2≤n) (d : HasPerfectDissection n) :
    ∃ (P : PartitionProfile n) (owner : Fin 3 ↪ Fin n) (L : ℝ) (side : Fin n → ℕ),
      0<L ∧ (∀ v, |P.p v| *L=side v) ∧
      (∀ k v, (∀ i,i≠k → P.tag i v=none) ↔ v=owner k) := by
  classical
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,unique,L,hL,hl⟩ := dissection_corners_equilateral hn d
  have orient (i) := orientations_of_tiling b shape cov dis (e:=f 0) (corn 0).1.ne' (corn 0).2.2 i
  let tile (i : Fin n) : OrientedTile b (T i) :=
    if hu : Nonempty (UpTriangle b (T i)) then Sum.inl hu.some else Sum.inr ((orient i).resolve_left hu).some
  obtain ⟨P,hp,hw⟩ := partition_profile_realizes b shape cov dis per tile
  refine ⟨P,f,L,side,hL,?_,?_⟩
  · intro v
    rw [hw]
    exact (tile v).metric_width hL hl (shape v)
  · intro k v
    have cut (i) : P.tag i v=none ↔ (tile v).level i=0 := by rw [←P.zero_iff, hp]
    have member := (tile v).corner_iff (cov ▸ subset_iUnion T v) k
    simp_rw [cut]
    rw [←member]
    constructor
    · exact unique k v
    · rintro rfl
      rw [(corn k).2.2]
      exact ⟨b k,subset_convexHull ℝ _ (mem_range_self _), AffineMap.homothety_apply_same ..⟩

end TriLower
