import SealedInteriorConfig
import SixUprightsRequired
import FiveDownEdges
import DownTouch

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem sealed_interior_ab_constraints {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (sealed : t i+t j=1) (G : SealedInteriorConfig b t f T i j k) :
    G.U.a i+G.U.g=t j ∧ G.U.a k≤t j ∧ (G.U.a k<t j → G.U.a j+G.U.g=t i) := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  have cg (l) : (C l).g=t l := UpTriangle.castSet_g ..
  have distinct {u v} (ne : u≠v) (U : UpTriangle b (T u)) (V : UpTriangle b (T v)) : U.g≠V.g := by
    intro eq
    obtain ⟨w,hw⟩ := U.translate_of_equal_width V eq
    exact per u v ne w hw
  have ub {v} (out : v ∉ range f) (V : UpTriangle b (T v)) (l) : V.a l+V.g≤1-t l := by
    have vmem : V.v l ∈ T v := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have hm : V.v l ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨v,out⟩,vmem⟩
    simpa [V.coords] using (hm l).2
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have qsmall : G.Q.g<t j := by
    have ne := distinct (u:=G.q) (v:=f j) (fun h => G.qout ⟨j,h.symm⟩) G.Q (C j)
    rw [cg] at ne
    exact lt_of_le_of_ne (by linarith [ub G.qout G.Q i]) ne
  obtain ⟨d,hnd,hit⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn i j ij
  have orient (v) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 v
  obtain ⟨D⟩ := (orient d).resolve_left hnd
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T _
  obtain ⟨dk,cap⟩ := D.boundary_caps sub hit (by simp [cut_coord,ik.symm,jk.symm] : b.coord k (cutPoint b t i j)=0)
  have di : D.a i=t j := by have := cap i ik; simp [cut_coord,ij] at this; linarith
  have dj : D.a j=t i := by simpa [cut_coord,ij.symm] using cap j jk
  have le : D.g≤t j := di ▸ D.width_le_cap sub i
  have cover := down_edge_covered shape cov dis orient D ik.symm jk.symm ij
  have owner {x : Plane} (hx : x ∈ segment ℝ (D.v i) (D.v j))
      (noQ : x ∉ T G.q ∨ D.g<t j) : x ∈ T G.e ∧ G.U.a k=D.g := by
    obtain ⟨v,hv⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨V,hk⟩ := v.property
    rcases G.exhaust v.val ⟨V⟩ with ⟨l,hl⟩ | hl | hl | hl
    · have h := V.lower_unique ((C l).castSet (congrArg T hl)) k
      rw [UpTriangle.castSet_a,ca] at h
      by_cases kl : k=l
      · subst l; simp at h; linarith [D.pos]
      · simp [kl] at h; linarith [D.pos]
    · have h := V.lower_unique (G.P.castSet (congrArg T hl.symm)) k
      rw [UpTriangle.castSet_a,pk] at h
      linarith
    · have h := V.lower_unique (G.Q.castSet (congrArg T hl.symm)) k
      rw [UpTriangle.castSet_a,qk] at h
      rcases noQ with no | lt
      · exact (no (hl ▸ hv)).elim
      · linarith
    · have h := V.lower_unique (G.U.castSet (congrArg T hl.symm)) k
      rw [UpTriangle.castSet_a] at h
      exact ⟨hl ▸ hv,by linarith⟩
  have noc : D.v j ∉ T G.q := by
    intro h; have H := G.Q.upper_bound i _ h
    simp [D.coords,ij,di,qi] at H
    linarith
  obtain ⟨xe,ez⟩ := owner (right_mem_segment ..) (Or.inl noc)
  have ex : G.U.a i+G.U.g=t j := by
    have h := G.U.upper_bound i _ xe
    simp [D.coords,ij,di] at h
    linarith [ub G.eout G.U i]
  refine ⟨ex,ez ▸ le,?_⟩
  intro lt
  obtain ⟨ye,_⟩ := owner (left_mem_segment ..) (Or.inr (ez ▸ lt))
  have h := G.U.upper_bound j _ ye
  simp [D.coords,ij.symm,dj] at h
  linarith [ub G.eout G.U j]

theorem sealed_interior_unique_sides {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (sealed : t i+t j=1) (G : SealedInteriorConfig b t f T i j k) :
    G.U.a i ≠ t k ∧ G.U.a j ≠ t k := by
  obtain ⟨ex,le,strict⟩ := sealed_interior_ab_constraints b t f T side shape cov dis per corn res i j k ij ik jk ba cb sealed G
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have distinct {u v} (ne : u≠v) (U : UpTriangle b (T u)) (V : UpTriangle b (T v)) : U.g≠V.g := by
    intro eq
    obtain ⟨w,hw⟩ := U.translate_of_equal_width V eq
    exact per u v ne w hw
  let C := (UpTriangle.corner b j (t j) (corn j).1).castSet (corn j).2.2.symm
  have cwidth : C.g=t j := UpTriangle.castSet_g ..
  have qsmall : G.Q.g<t j := by
    have vmem : G.Q.v i ∈ T G.q := (Set.ext_iff.mp G.Q.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
    have hm : G.Q.v i ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨G.q,G.qout⟩,vmem⟩
    have hh := (hm i).2
    simp [G.Q.coords,qi] at hh
    have ne := distinct (u:=G.q) (v:=f j) (fun h => G.qout ⟨j,h.symm⟩) G.Q C
    rw [cwidth] at ne
    exact lt_of_le_of_ne (by linarith) ne
  have er := distinct (Ne.symm G.pe) G.U G.P
  have es := distinct (Ne.symm G.qe) G.U G.Q
  refine ⟨fun h => er (by linarith),?_⟩
  intro ey
  rcases lt_or_eq_of_le le with lt|eq
  · exact es (by linarith [strict lt])
  · have sm := G.U.sum_lower
    have univ : (Finset.univ : Finset (Fin 3))={i,j,k} := by
      ext v; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
    rw [univ] at sm
    simp [ij,ik,jk] at sm
    linarith

end TriLower
