import StrictDownProfile
import UpEdgeNonup
import NineGapOwner

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

private theorem down_overlap_bound {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (D : DownTriangle b S) (E : DownTriangle b T) (dis : Disjoint (interior S) (interior T)) :
    ∑ i, min (D.a i) (E.a i) ≤ 1 := by
  by_contra! high
  let diff := (∑ i, min (D.a i) (E.a i) - 1)/3
  let w (i : Fin 3) := min (D.a i) (E.a i) - diff
  have pos : 0 < diff := by dsimp [diff]; linarith
  have hw : ∑ i, w i = 1 := by simp [w,diff,Finset.sum_sub_distrib]; ring
  let x := Finset.univ.affineCombination ℝ b w
  have coord (i) : b.coord i x = w i := b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  apply (disjoint_left.mp dis) (a:=x)
  · apply D.interior_of_lt
    intro i
    rw [coord]; dsimp [w]; linarith [min_le_left (D.a i) (E.a i)]
  · apply E.interior_of_lt
    intro i
    rw [coord]; dsimp [w]; linarith [min_le_right (D.a i) (E.a i)]

theorem strict_down_gap_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e ≠ d → ∀ v : Plane, T d ≠ (fun x => x+v) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (strict : ∀ l m, l≠m → t l+t m<1)
    (W : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (G : StrictDownProfile W t i j k) : False := by
  classical
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  have sub (e : Fin n) : T e ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T e
  obtain ⟨ai,aj,ak,ag⟩ := G.capA
  obtain ⟨bi,bj,bk,bg⟩ := G.capB
  obtain ⟨ci,cj,ck,cg⟩ := G.capC
  have strictAC := strict i k ik
  have half := (W G.A).width_le_cap (sub G.A.val) i
  have gappts (e : Fin n) (down : Nonempty (DownTriangle b (T e))) (x : Plane) (hx : x ∈ T e)
      (zero : b.coord j x=0) : x=cutPoint b t i k ∨ x=cutPoint b t k i := by
    let d : E := ⟨e,down.some.not_upright⟩
    obtain ⟨hwidth,co⟩ := (W d).boundary_caps (sub e) hx zero
    have eqpts (a c : Fin 3) (ac : a ≠ c) (aj : a ≠ j) (cj : c ≠ j)
        (ha : b.coord a x = 1-t a) (hc : b.coord c x = t a) : x = cutPoint b t a c := by
      apply b.ext_elem
      intro r
      have h : r = a ∨ r = c ∨ r = j := by omega
      rcases h with h|h|h <;> subst r <;> simp [cut_coord,ac,ac.symm,aj.symm,cj.symm,ha,hc,zero]
    rcases G.exhaust d with h|h|h
    · rw [h] at co
      exact Or.inl (eqpts i k ik ij jk.symm (by linarith [co i ij]) (by linarith [co k jk.symm]))
    · rw [h] at hwidth; exfalso; linarith
    · rw [h] at co
      exact Or.inr (eqpts k i ik.symm jk.symm ij (by linarith [co k jk.symm]) (by linarith [co i ij]))
  let orient := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨u,U,uout,hU⟩ := only_gap_owner_from_down_points b t f T (fun z => equilateral_closed (shape z))
    cov dis orient (fun z => (corn z).1) (fun z => (corn z).2.1) (fun z => (corn z).2.2)
    ij.symm jk ik strictAC gappts
  obtain ⟨uj,uk,ui,ug⟩ := hU
  have ub := down_overlap_bound (W G.A) (W G.C) (dis _ _ (fun h => G.ac (Subtype.ext h)))
  have sum3 (F : Fin 3 → ℝ) : ∑ m, F m = F i+F j+F k := by
    have hu : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
      ext m
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      omega
    rw [hu]; simp [ij,ik,jk,add_assoc]
  rw [sum3,ai,aj,ak,ci,cj,ck,
    min_eq_right (by linarith : t k ≤ 1-t i), min_eq_right (by linarith : t k ≤ t i),
    min_eq_left (by linarith : t i ≤ 1-t k)] at ub
  let C := (UpTriangle.corner b k (t k) (corn k).1).castSet (corn k).2.2.symm
  have wc : C.g=t k := UpTriangle.castSet_g ..
  have ne : U.g ≠ t k := by
    intro eq
    obtain ⟨v,hv⟩ := U.translate_of_equal_width C (eq.trans wc.symm)
    exact per u (f k) (fun h => uout ⟨k,h.symm⟩) v hv
  have wide : t k < U.g := lt_of_le_of_ne (by linarith) ne.symm
  let r := (U.g - t k)/(2*U.g)
  have pos : 0 < 2*U.g := mul_pos (by norm_num) U.pos
  have rh : 0 < r := div_pos (sub_pos.mpr wide) pos
  have r1 : r < 1 := by apply (div_lt_one pos).mpr; linarith [(corn k).1,U.pos]
  have val : r*U.g = (U.g-t k)/2 := by dsimp [r]; field_simp [U.pos.ne']
  let y := lineMap (U.v j) (U.v k) r
  have yc (m : Fin 3) : b.coord m y = (1-r)*(U.a m + if m=j then U.g else 0) +
      r*(U.a m + if m=k then U.g else 0) := by simp [y,apply_lineMap,lineMap_apply_ring,U.coords]
  have yj : t k < b.coord j y := by rw [yc]; simp [uj,jk]; nlinarith only [val,wide]
  have yk : t i < b.coord k y := by rw [yc]; simp [uk,jk.symm]; nlinarith only [val,wide]
  have edge := up_edge_in_nonup b T side shape cov dis U (k:=i) (by linarith [(corn k).1]) ij ik jk
  obtain ⟨d,yd⟩ := mem_iUnion.mp (edge (lineMap_mem_segment ℝ (U.v j) (U.v k) ⟨rh.le,r1.le⟩))
  have ybound (m) : b.coord m y ≤ (W d).a m := ((W d).mem_iff _).mp yd m
  rcases G.exhaust d with h|h|h
  · have e := ybound k; rw [h,ak] at e; linarith
  · have e := ybound k; rw [h,bk] at e; linarith
  · have e := ybound j; rw [h,cj] at e; linarith

end TriLower
