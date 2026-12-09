import SealedSixOwners
import SealedInteriorSides
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- The junction on a filled outer side forces an interior upright. Its farthest
vertex reaches the side of the larger corner tile. The inverted tile below it
has a vertex at the junction. -/
theorem sealed_interior_witness {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (sat : t i+t j=1) (ba : t j<t i) (gik : t i+t k<1) :
    ∃ (d v : Fin n) (D : DownTriangle b (T d)) (V : UpTriangle b (T v)),
      D.a i=t j ∧ D.a j=t i ∧ D.a k=D.g ∧ V.a k=D.g ∧ V.a i+V.g=t j ∧
      V.a j=t i-D.g ∧ (∀ l, 0<V.a l) := by
  classical
  obtain ⟨d,hnd,hit⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn i j ij
  have ori (v) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 v
  obtain ⟨D⟩ := (ori d).resolve_left hnd
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T _
  obtain ⟨dk,cap⟩ := D.boundary_caps sub hit (by simp [cut_coord,ik.symm,jk.symm] : b.coord k (cutPoint b t i j)=0)
  have di : D.a i=t j := by have := cap i ik; simp [cut_coord,ij] at this; linarith
  have dj : D.a j=t i := by simpa [cut_coord,ij.symm] using cap j jk
  have le : D.g≤t j := di ▸ D.width_le_cap sub i
  have cover := down_edge_covered shape cov dis ori D ik.symm jk.symm ij
  obtain ⟨v,hv⟩ := mem_iUnion.mp (cover (right_mem_segment ..))
  obtain ⟨V,hk⟩ := v.property
  have vk : V.a k=D.g := by linarith
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  have out : v.val∉range f := by
    rintro ⟨l,eq⟩
    have h := V.lower_unique ((C l).castSet (congrArg T eq)) k
    rw [UpTriangle.castSet_a,ca] at h
    by_cases kl : k=l
    · subst l; simp at h; linarith
    · simp [kl] at h; linarith [D.pos]
  have clip := clipped_up_bounds res out V i
  have vi : V.a i+V.g=t j := by
    have h := V.upper_bound i _ hv
    simp [D.coords,ij,di] at h
    linarith
  have vs := V.sum_lower
  rw [sum_at_three _ ij ik jk] at vs
  have vj : V.a j=t i-D.g := by linarith
  have ip : 0<V.a i := by
    apply lt_of_le_of_ne clip.1
    intro eq
    have width : V.g=(C j).g := by rw [show (C j).g=t j from UpTriangle.castSet_g ..]; linarith
    obtain ⟨w,hw⟩ := V.translate_of_equal_width (C j) width
    exact per _ _ (fun h => out ⟨j,h.symm⟩) w hw
  refine ⟨d,v.val,D,V,di,dj,by linarith,vk,vi,vj,?_⟩
  intro l
  have hs : l=i ∨ l=j ∨ l=k := by omega
  rcases hs with rfl|rfl|rfl
  · exact ip
  · linarith
  · linarith [D.pos]
end TriLower
