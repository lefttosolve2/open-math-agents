import SevenBreaks
import FourFaces
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem eq_of_two_coords (b : AffineBasis (Fin 3) ℝ Plane) {p q : Plane}
    {j k : Fin 3} (hjk : j ≠ k) (hj : b.coord j p = b.coord j q)
    (hk : b.coord k p = b.coord k q) : p = q := by
  apply b.ext_elem
  intro n
  have hp := b.sum_coord_apply_eq_one p
  have hq := b.sum_coord_apply_eq_one q
  rw [Fin.sum_univ_three] at hp hq
  fin_cases j <;> fin_cases k <;> fin_cases n <;> simp_all <;> linarith

/-- A triangle sharing two points on a lower edge of an upright tile is on its lower side. -/
theorem below_upright_edge {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) {s : ℝ} (hT : IsEquilateralTriangle s T)
    (hd : Disjoint (interior S) (interior T)) {k : Fin 3} {p q : Plane}
    (hp : p ∈ S ∩ T) (hq : q ∈ S ∩ T) (hpq : p ≠ q)
    (hpk : b.coord k p = U.a k) (hqk : b.coord k q = U.a k) :
    ∀ z ∈ T, b.coord k z ≤ U.a k := by
  have ct : Convex ℝ T := by
    obtain ⟨_,A,B,C,_,_,_,rfl⟩ := hT
    exact convex_convexHull _ _
  have reg : T ⊆ closure (interior T) := by
    rw [ct.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hT)]
    exact subset_closure
  have dis := (hd.closure_right isOpen_interior).mono_right reg
  let m := lineMap p q (1/2:ℝ)
  have hmT : m ∈ T := ct.segment_subset hp.2 hq.2 (lineMap_mem_segment ℝ _ _ (by norm_num))
  have cm (j) : b.coord j m = (b.coord j p + b.coord j q)/2 := by
    simp [m,apply_lineMap,lineMap_apply_ring]; ring
  have cmk : b.coord k m = U.a k := by rw [cm,hpk,hqk]; ring
  let O := ⋂ j : {j : Fin 3 // j ≠ k}, {x | U.a j.val < b.coord j.val x}
  have op : IsOpen O := isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (continuous_barycentric_coord b j.val)
  have hmO : m ∈ O := by
    apply mem_iInter.mpr
    intro j
    change U.a j.val < b.coord j.val m
    rw [cm]
    have l := (U.mem_iff p).1 hp.1 j.val
    have r := (U.mem_iff q).1 hq.1 j.val
    by_contra! h
    exact hpq (eq_of_two_coords b j.property (by linarith) (hpk.trans hqk.symm))
  intro z hz
  by_contra! hlt
  have hmcl := segment_subset_closure_openSegment (left_mem_segment ℝ m z)
  obtain ⟨w,hwO,hw⟩ := (mem_closure_iff.mp hmcl) O op hmO
  have hwt := ct.openSegment_subset hmT hz hw
  apply disjoint_left.mp dis (U.interior_of_lt ?_) hwt
  intro j
  by_cases hj : j = k
  · subst j
    rw [openSegment_eq_image_lineMap] at hw
    obtain ⟨t,ht,rfl⟩ := hw
    rw [apply_lineMap,lineMap_apply_ring,cmk]
    nlinarith [mul_pos ht.1 (sub_pos.mpr hlt)]
  · exact mem_iInter.mp hwO ⟨j,hj⟩

def UpperContact (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3) (T : Set Plane) (h : ℝ) : Prop :=
  (∀ x ∈ T, b.coord k x ≤ h) ∧
  ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ b.coord k p = h ∧ b.coord k q = h

theorem upperContact_unique {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {T : Set Plane}
    {a d : ℝ} (ha : UpperContact b k T a) (hd : UpperContact b k T d) : a = d := by
  obtain ⟨p,hp,_,_,_,hs,_⟩ := ha.2
  obtain ⟨q,hq,_,_,_,ht,_⟩ := hd.2
  exact le_antisymm (hs ▸ hd.1 p hp) (ht ▸ ha.1 q hq)

theorem upperContact_of_edge_cover {D : Type*} [Finite D]
    {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane} (U : UpTriangle b S)
    {T : D → Set Plane} {s : D → ℝ} (ht : ∀ d, IsEquilateralTriangle (s d) (T d))
    (hd : ∀ d, Disjoint (interior S) (interior (T d))) {k : Fin 3} {p q : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hpk : b.coord k p = U.a k) (hqk : b.coord k q = U.a k)
    (hcover : segment ℝ p q ⊆ ⋃ d, T d) : ∃ d, UpperContact b k (T d) (U.a k) := by
  let E := segment ℝ p q
  have hinf : E.Infinite := by
    rw [show E = segment ℝ p q from rfl, segment_eq_image_lineMap]
    exact ((Ioo_infinite (show (0:ℝ) < 1 by norm_num)).mono Ioo_subset_Icc_self).image
      (AffineMap.lineMap_injective ℝ hpq).injOn
  have hw : ∃ d, ¬ (E ∩ T d).Subsingleton := by
    by_contra! h
    have bound : E ⊆ ⋃ d, E ∩ T d := by
      intro x hx
      obtain ⟨d,hd⟩ := mem_iUnion.mp (hcover hx)
      exact mem_iUnion.mpr ⟨d,hx,hd⟩
    exact hinf ((finite_iUnion (fun d => (h d).finite)).subset bound)
  obtain ⟨d,hn⟩ := hw
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hn
  have cs : Convex ℝ S := U.hull ▸ convex_convexHull ℝ _
  have zlev {z : Plane} (hz : z ∈ E) : b.coord k z = U.a k := by
    rw [show E = segment ℝ p q from rfl, segment_eq_image_lineMap] at hz
    obtain ⟨t,_,rfl⟩ := hz
    rw [apply_lineMap, lineMap_apply_ring,hpk,hqk]
    ring
  have xs := cs.segment_subset hp hq hx.1
  have ys := cs.segment_subset hp hq hy.1
  exact ⟨d,below_upright_edge U (ht d) (hd d) ⟨xs,hx.2⟩ ⟨ys,hy.2⟩ hxy
    (zlev hx.1) (zlev hy.1), x,hx.2,y,hy.2,hxy,zlev hx.1,zlev hy.1⟩

theorem upperContact_three_levels {D : Type*} [Fintype D] (hcard : Fintype.card D = 3)
    {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {T : D → Set Plane} {level : Fin 3 → ℝ}
    (hinj : Function.Injective level) (hc : ∀ i, ∃ d, UpperContact b k (T d) (level i)) :
    ∃ e : Fin 3 ≃ D, ∀ i, UpperContact b k (T (e i)) (level i) := by
  choose e he using hc
  have hi : Function.Injective e := fun i j h => hinj (upperContact_unique (he i) (h ▸ he j))
  have hb : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2
    ⟨hi,by simpa using hcard.symm⟩
  exact ⟨Equiv.ofBijective e hb,he⟩

end TriLower
