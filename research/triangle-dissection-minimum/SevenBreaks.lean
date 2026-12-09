import SixUpBasic
import Adjacency
import Clip

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- The non-upright tiles cover every internally exposed straight edge of an upright tile. -/
theorem edge_in_nonup {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane}
    {T : Fin n → Set Plane} (closed : ∀ i, IsClosed (T i)) (cov : (⋃ i, T i) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    {e : Fin n} (U : UpTriangle b (T e)) {p q : Plane} (hpq : p ≠ q)
    (he : ∀ s ∈ Ioo (0:ℝ) 1, lineMap p q s ∈ T e ∧
      lineMap p q s ∈ interior S ∧ lineMap p q s ∉ interior (T e)) :
    segment ℝ p q ⊆ ⋃ d : {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}, T d.val := by
  classical
  let B := ⋃ j : {j : Fin n // j ≠ e ∧ Nonempty (UpTriangle b (T j))}, T e ∩ T j.val
  let R := ⋃ d : {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}, T d.val
  have hb : B.Finite := by
    apply finite_iUnion
    intro j
    obtain ⟨V⟩ := j.property.2
    exact (U.inter_subsingleton V (dis _ _ j.property.1.symm)).finite
  let F : ℝ → Plane := lineMap p q
  have fi : Function.Injective F := lineMap_injective ℝ hpq
  have fin : (F ⁻¹' B).Finite := hb.preimage fi.injOn
  have op := (fin.countable.dense_compl ℝ).open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have hR : IsClosed R := isClosed_iUnion_of_finite fun j => closed j.val
  have D := hR.preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' R := by
    rintro s ⟨hs,nb⟩
    obtain ⟨es,is,nin⟩ := he s hs
    obtain ⟨j,je,mem⟩ := other_tile_at_interior_edge closed cov e is nin
    by_cases up : Nonempty (UpTriangle b (T j))
    · exact False.elim (nb (mem_iUnion.mpr ⟨⟨j,je,up⟩,es,mem⟩))
    · exact mem_iUnion.mpr ⟨⟨j,up⟩,mem⟩
  have all := closure_minimal (op.trans (closure_minimal hh D)) D
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  rw [segment_eq_image_lineMap]
  rintro _ ⟨y,hy,rfl⟩
  exact all hy

/-- Both ends of every inner corner edge must be met by non-upright tiles, even where
adjacent corner scales add to one. -/
theorem cutPoint_in_nonup {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (T : Fin n → Set Plane) (f : Fin 3 ↪ Fin n) (closed : ∀ i, IsClosed (T i))
    (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (corn : ∀ i, 0 < t i ∧ t i < 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ d : Fin n, ¬ Nonempty (UpTriangle b (T d)) ∧ cutPoint b t i j ∈ T d := by
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by fin_cases i <;> fin_cases j <;> decide
  let p := cutPoint b t i j
  let q := cutPoint b t i k
  have ht := (corn i).1
  have h1 := (corn i).2.1
  let U := UpTriangle.corner b i (t i) ht
  let V : UpTriangle b (T (f i)) := (corn i).2.2 ▸ U
  have hpq : p ≠ q := by
    intro ee
    have h := congrArg (b.coord j) ee
    simp [p,q,cut_coord,hij.symm,hjk] at h
    linarith
  have hedge (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      lineMap p q s ∈ T (f i) ∧ lineMap p q s ∈ interior (convexHull ℝ (range b)) ∧
      lineMap p q s ∉ interior (T (f i)) := by
    let z := lineMap p q s
    have ci : b.coord i z = 1-t i := by
      simp [z,p,q,apply_lineMap,cut_coord,hij,hik]
    have cj : b.coord j z = (1-s)*t i := by
      simp [z,p,q,apply_lineMap,lineMap_apply_ring,cut_coord,hij.symm,hjk]
    have ck : b.coord k z = s*t i := by
      simp [z,p,q,apply_lineMap,lineMap_apply_ring,cut_coord,hik.symm,hjk.symm]
    have pos (m : Fin 3) : 0 < b.coord m z := by
      have h : m = i ∨ m = j ∨ m = k := by omega
      rcases h with rfl|rfl|rfl
      · linarith
      · rw [cj]; exact mul_pos (sub_pos.mpr hs.2) ht
      · rw [ck]; exact mul_pos hs.1 ht
    refine ⟨?_,b.interior_convexHull ▸ pos,?_⟩
    · rw [(corn i).2.2]
      apply (U.mem_iff z).mpr
      intro m
      change (1-t i)*(if m=i then 1 else 0) ≤ _
      by_cases h : m=i
      · simp [h,ci]
      · simpa [h] using (pos m).le
    · intro inz
      have low : T (f i) ⊆ (b.coord i) ⁻¹' Ici (1-t i) := by
        intro x hx
        exact corner_lower b i ht.le ((corn i).2.2 ▸ hx)
      have strict := (isOpenMap_barycentric_coord b i).interior_preimage_subset_preimage_interior (interior_mono low inz)
      rw [interior_Ici] at strict
      change 1-t i < b.coord i z at strict
      exact (ne_of_gt strict) ci
  have hh := edge_in_nonup closed cov dis V hpq hedge (left_mem_segment ℝ p q)
  obtain ⟨d,hd⟩ := mem_iUnion.mp hh
  exact ⟨d.val,d.property,hd⟩

end TriLower
