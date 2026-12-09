import RayCover
import FourFaces

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem DownTriangle.low_coord {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (k : Fin 3) : ∀ p ∈ T, D.a k - D.g ≤ b.coord k p := by
  have hh : convexHull ℝ (range D.v) ⊆ (b.coord k) ⁻¹' Ici (D.a k-D.g) := by
    apply convexHull_min _ ((convex_Ici _).affine_preimage _)
    rintro _ ⟨j,rfl⟩
    change D.a k - D.g ≤ b.coord k (D.v j)
    rw [D.coords]
    split_ifs <;> linarith [D.pos]
  exact fun p h => hh ((Set.ext_iff.mp D.hull p).mp h)

theorem DownTriangle.upper_inside {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) (k : Fin 3) : 0<D.a k ∧ D.a k<1 := by
  have lo (j : Fin 3) : D.g ≤ D.a j := by
    have h := sub ((Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self j)))
    rw [b.convexHull_eq_nonneg_coord] at h
    have hh := h j
    rw [D.coords,if_pos rfl] at hh
    linarith
  have su := D.sum_upper
  rw [Fin.sum_univ_three] at su
  exact ⟨D.pos.trans_le (lo k),by fin_cases k <;> dsimp <;> linarith [lo 0,lo 1,lo 2,D.pos]⟩

private theorem above_at_strict_top {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    {k : Fin 3} {x : Plane} (D : DownTriangle b S) {s : ℝ} (hT : IsEquilateralTriangle s T)
    (dis : Disjoint (interior S) (interior T)) (hx : x ∈ T)
    (hk : b.coord k x = D.a k) (hs : ∀ i, i ≠ k → b.coord i x < D.a i)
    (p : Plane) (hp : p ∈ T) : D.a k ≤ b.coord k p := by
  have cv : Convex ℝ T := by
    obtain ⟨_,a,c,d,_,_,_,ht⟩ := hT
    rw [ht]; exact convex_convexHull _ _
  have reg : T ⊆ closure (interior T) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hT)]
    exact subset_closure
  let O := ⋂ i : {i : Fin 3 // i ≠ k}, {z | b.coord i.val z < D.a i.val}
  have op : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_barycentric_coord b i.val) continuous_const
  have xin : x ∈ O := mem_iInter.mpr fun i => hs i.val i.property
  have xc := segment_subset_closure_openSegment (left_mem_segment ℝ x p)
  obtain ⟨z,hO,hz⟩ := (mem_closure_iff.mp xc) O op xin
  by_contra! hlt
  apply disjoint_left.mp ((dis.closure_right isOpen_interior).mono_right reg) (D.interior_of_lt ?_)
    (cv.openSegment_subset hx hp hz)
  intro i
  by_cases eq : i=k
  · subst i
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    rw [apply_lineMap,lineMap_apply_ring,hk]
    nlinarith [mul_pos ht.1 (sub_pos.mpr hlt)]
  · exact mem_iInter.mp hO ⟨i,eq⟩

private theorem down_low_singleton {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (k : Fin 3) :
    (T ∩ {x | b.coord k x=D.a k-D.g}).Subsingleton := by
  let A : Plane →ᵃ[ℝ] ℝ := b.coord k - AffineMap.const ℝ Plane (D.a k-D.g)
  have hA (x) : A x=b.coord k x-(D.a k-D.g) := rfl
  have only := TriangleLower.supporting_point A D.v (D.v k) (by
    intro j
    rw [hA,D.coords]
    by_cases eq : k=j
    · subst j; simp
    · simp [eq,D.pos.ne',D.pos.le])
  intro x hx y hy
  have use {p : Plane} (hh : p∈T ∩ {x | b.coord k x=D.a k-D.g}) : p=D.v k := by
    apply only p ((Set.ext_iff.mp D.hull _).mp hh.1)
    rw [hA,hh.2,sub_self]
  exact (use hx).trans (use hy).symm

/-- Each complete upper edge of an inverted triangle is covered by upright triangles whose
lower edge has the same level. -/
theorem down_edge_covered {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {s : Fin n → ℝ} (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (orient : ∀ i, Nonempty (UpTriangle b (T i)) ∨ Nonempty (DownTriangle b (T i)))
    {d : Fin n} (D : DownTriangle b (T d)) {k i j : Fin 3} (ki : k≠i) (kj : k≠j) (ij : i≠j) :
    segment ℝ (D.v i) (D.v j) ⊆ ⋃ z : {z // ∃ U : UpTriangle b (T z), U.a k=D.a k}, T z.val := by
  classical
  let R := ⋃ z : {z // ∃ U : UpTriangle b (T z), U.a k=D.a k}, T z.val
  have closed := isClosed_iUnion_of_finite (fun z : {z // ∃ U : UpTriangle b (T z), U.a k=D.a k} =>
    equilateral_closed (shape z.val))
  let dn := {z : Fin n // Nonempty (DownTriangle b (T z))}
  let inv (z : dn) := Classical.choice z.property
  let B := ⋃ z : dn, T z.val ∩ {x | b.coord k x=(inv z).a k-(inv z).g}
  have fin : B.Finite := finite_iUnion (fun z : dn => ((down_low_singleton (inv z) k)).finite)
  have dv (m) : D.v m ∈ T d := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  have h1 := (D.upper_inside sub k).2
  have ne : D.v i ≠ D.v j := by
    intro eq
    have h := congrArg (b.coord i) eq
    simp [D.coords,ij] at h; linarith [D.pos]
  let F : ℝ → Plane := lineMap (D.v i) (D.v j)
  have fi : Function.Injective F := lineMap_injective ℝ ne
  have cnt := (fin.preimage fi.injOn).countable.dense_compl ℝ
  have op := cnt.open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have Dcl : IsClosed (F ⁻¹' R) := closed.preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' R := by
    rintro u ⟨hu,nb⟩
    have vmem : F u ∈ convexHull ℝ (range b) := (convex_convexHull ℝ _).segment_subset
      (sub (dv i)) (sub (dv j)) (lineMap_mem_segment ℝ _ _ ⟨hu.1.le,hu.2.le⟩)
    have C (m) : b.coord m (F u) =
        (1-u)*(D.a m+if m=i then -D.g else 0)+u*(D.a m+if m=j then -D.g else 0) := by
      simp [F,apply_lineMap,lineMap_apply_ring,D.coords]
    have hk : b.coord k (F u)=D.a k := by rw [C]; simp [ki,kj]; ring
    have strict (m) (mk : m≠k) : b.coord m (F u)<D.a m := by
      have alt : m=i ∨ m=j := by omega
      rw [C]
      rcases alt with h|h <;> subst m <;> simp [ij,Ne.symm ij] <;>
        nlinarith [mul_pos hu.1 D.pos,mul_pos (sub_pos.mpr hu.2) D.pos]
    have ray : openSegment ℝ (F u) (b k) ⊆ ⋃ i, T i := by
      rw [cov]
      exact (convex_convexHull ℝ _).openSegment_subset vmem (subset_convexHull ℝ _ (mem_range_self k))
    obtain ⟨z,xz,y,rayy,yz⟩ := tile_along_ray (fun z => equilateral_closed (shape z)) ray
    have ygt : D.a k < b.coord k y := by
      rw [openSegment_eq_image_lineMap] at rayy
      obtain ⟨v,hv,rfl⟩ := rayy
      rw [apply_lineMap,lineMap_apply_ring,hk,b.coord_apply_eq]
      nlinarith [mul_pos hv.1 (sub_pos.mpr h1)]
    have zd : d≠z := fun he => ygt.not_ge ((D.mem_iff y).1 (he ▸ yz) k)
    have low := above_at_strict_top D (shape z) (dis _ _ zd) xz hk strict
    rcases orient z with up | den
    · obtain ⟨U⟩ := up
      have vm : U.v i∈T z := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
      have h := low _ vm
      simp [U.coords,ki] at h
      have eq := le_antisymm (hk ▸ (U.mem_iff _).1 xz k) h
      exact mem_iUnion.mpr ⟨⟨z,U,eq⟩,xz⟩
    · let z' : dn := ⟨z,den⟩
      let V := inv z'
      have vm : V.v k∈T z := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self k))
      have h := low _ vm
      simp [V.coords] at h
      have eq : b.coord k (F u) = V.a k-V.g := by linarith [V.low_coord k _ xz]
      exact False.elim (nb (mem_iUnion.mpr ⟨z',xz,eq⟩))
  have all := closure_minimal (op.trans (closure_minimal hh Dcl)) Dcl
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  rw [segment_eq_image_lineMap]
  rintro _ ⟨u,hu,rfl⟩
  exact all hu

end TriLower
