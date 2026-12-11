import GapSingle
import EightGap
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- If inverted tiles can meet an outside side only at its two corner cut points,
the whole gap between them belongs to one noncorner upright tile. -/
theorem only_gap_owner_from_down_points {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3 → ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane)
    (cl : ∀ j, IsClosed (T j)) (cov : (⋃ j,T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (orient : ∀ e, Nonempty (UpTriangle b (T e)) ∨ Nonempty (DownTriangle b (T e)))
    (h0 : ∀ i,0<t i) (h1 : ∀ i,t i<1)
    (corn : ∀ i, T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) (gap : t j+t k<1)
    (points : ∀ e, Nonempty (DownTriangle b (T e)) → ∀ x ∈ T e, b.coord i x=0 →
      x=cutPoint b t j k ∨ x=cutPoint b t k j) :
    ∃ e, ∃ U : UpTriangle b (T e), e ∉ range f ∧
      U.a i=0 ∧ U.a k=t j ∧ U.a j=t k ∧ U.g=1-t j-t k := by
  let p := cutPoint b t j k
  let q := cutPoint b t k j
  have pi : b.coord i p=0 := by simp [p,cut_coord,ij,ik]
  have qi : b.coord i q=0 := by simp [q,cut_coord,ij,ik]
  have pj : b.coord j p=1-t j := by simp [p,cut_coord,jk]
  have qj : b.coord j q=t k := by simp [q,cut_coord,jk]
  have pk : b.coord k p=t j := by simp [p,cut_coord,Ne.symm jk]
  have qk : b.coord k q=1-t k := by simp [q,cut_coord,Ne.symm jk]
  have pq : p≠q := by intro h; have u := congrArg (b.coord k) h; linarith
  have pos (x) (hx : x ∈ openSegment ℝ p q) (l : Fin 3) (hl : l≠i) : 0<b.coord l x := by
    rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨r,hr,rfl⟩ := hx
    rw [apply_lineMap,lineMap_apply_ring]
    have u : l=j ∨ l=k := by omega
    rcases u with rfl|rfl
    · rw [pj,qj]
      exact add_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr (h1 _))) (mul_pos hr.1 (h0 _))
    · rw [pk,qk]
      exact add_pos (mul_pos (sub_pos.mpr hr.2) (h0 _)) (mul_pos hr.1 (sub_pos.mpr (h1 _)))
  have clear (x) (hx : x ∈ openSegment ℝ p q) (e) (he : Nonempty (DownTriangle b (T e))) :
      x ∉ T e := by
    intro hxT
    have cx : b.coord i x=0 := by
      rw [openSegment_eq_image_lineMap] at hx
      obtain ⟨r,_,rfl⟩ := hx
      simp [apply_lineMap,pi,qi]
    rcases points e he x hxT cx with hp|hq
    · change x=p at hp
      rw [hp] at hx
      exact pq (left_mem_openSegment_iff.mp hx)
    · change x=q at hq
      rw [hq] at hx
      exact pq (right_mem_openSegment_iff.mp hx)
  obtain ⟨e,⟨U⟩,owner⟩ := one_upright_on_clear_boundary b i cl cov dis orient pq pi qi pos clear
  have hp := owner (left_mem_segment ℝ p q)
  have hq := owner (right_mem_segment ℝ p q)
  have ho : e ∉ range f := by
    rintro ⟨a,rfl⟩
    have lp := corner_lower b a (h0 a).le (corn a ▸ hp)
    have lq := corner_lower b a (h0 a).le (corn a ▸ hq)
    have cases : a=i ∨ a=j ∨ a=k := by omega
    rcases cases with rfl|rfl|rfl <;> linarith [h1 a]
  refine ⟨e,U,ho, gap_owner_dimensions b t h0 U (cov ▸ subset_iUnion T e) ij ik jk hp hq ?_⟩
  intro a
  rw [←corn a]
  exact dis e (f a) (fun h => ho ⟨a,h.symm⟩)

end TriLower
