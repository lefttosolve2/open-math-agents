import SixUpBasic

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem sum_coords_three (F : Fin 3 → ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ n, F n = F i + F j + F k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
  rw [h]; simp [hij,hik,hjk]; ring

private theorem ordered_base (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {P Q R : Plane}
    (eq1 : dist P R = dist P Q) (eq2 : dist Q R = dist P Q)
    (p0 : b.coord i P = 0) (q0 : b.coord i Q = 0) (rh : 0 ≤ b.coord i R)
    (ord : b.coord j P < b.coord j Q) :
    b.coord j R = b.coord j P ∧ b.coord i R = b.coord j Q - b.coord j P := by
  have S (x : Plane) : b.coord k x = 1-b.coord i x-b.coord j x := by
    have u := b.sum_coord_apply_eq_one x
    rw [sum_coords_three _ hij hik hjk] at u
    linarith
  have d (p q : Plane) := equilateral_dist_sq b L sides p q
  simp only [sum_coords_three _ hij hik hjk] at d
  have A := d P R
  have B := d Q R
  have C := d P Q
  rw [eq1] at A
  rw [eq2] at B
  have a := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (A.symm.trans C)
  have a' := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (B.symm.trans C)
  simp only [S,p0,q0] at a a'
  let x := b.coord j P
  let y := b.coord j Q
  let z := b.coord j R
  let h := b.coord i R
  have da : (x-z)^2-(x-z)*h+h^2=(x-y)^2 := by dsimp [x,y,z,h]; linarith only [a]
  have db : (y-z)^2-(y-z)*h+h^2=(x-y)^2 := by dsimp [x,y,z,h]; linarith only [a']
  have H : h = x+y-2*z := by
    have prod : (x-y)*(x+y-2*z-h)=0 := by linarith only [da,db]
    have := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ord.ne)
    linarith only [this]
  rw [H] at da
  have prod : (x-z)*(y-z)=0 := by linarith only [da]
  rcases mul_eq_zero.mp prod with h1 | h2
  · exact ⟨by linarith only [h1],by linarith only [H,h1]⟩
  · change 0 ≤ h at rh
    change x < y at ord
    exfalso
    linarith only [H,h2,rh,ord]

theorem upright_of_contact (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {T : Set Plane} {s : ℝ}
    (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    {i : Fin 3} (hc : FaceContact b T i) : Nonempty (UpTriangle b T) := by
  classical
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
  obtain ⟨x,hx,y,hy,xi,yi,xy⟩ := hc
  obtain ⟨u,v,uv,ui,vi⟩ := TriangleLower.two_generators_on_face (b.coord i) w (nn i)
    (hw ▸ hx) (hw ▸ hy) xi yi xy
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
  obtain ⟨z,zu,zv⟩ : ∃ z : Fin 3, z ≠ u ∧ z ≠ v := by fin_cases u <;> fin_cases v <;> decide
  have S (p : Plane) : b.coord k p = 1 - b.coord i p - b.coord j p := by
    have h := b.sum_coord_apply_eq_one p
    rw [sum_coords_three _ hij hik hjk] at h
    linarith
  have assemble (u v : Fin 3) (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v)
      (ui : b.coord i (w u)=0) (vi : b.coord i (w v)=0)
      (ord : b.coord j (w u) < b.coord j (w v)) : Nonempty (UpTriangle b T) := by
    let val (n : Fin 3) := if n=i then w z else if n=j then w v else w u
    let a (n : Fin 3) := if n=i then 0 else if n=j then b.coord j (w u) else b.coord k (w v)
    let g := b.coord j (w v) - b.coord j (w u)
    obtain ⟨Rj,Ri⟩ := ordered_base b hL sides hij hik hjk ((eqd u z (Ne.symm zu)).trans (eqd u v uv).symm)
      ((eqd v z (Ne.symm zv)).trans (eqd u v uv).symm) ui vi (nn i z) ord
    have f (n : Fin 3) : n = i ∨ n = j ∨ n = k := by omega
    have fr (n : Fin 3) : n = u ∨ n = v ∨ n = z := by omega
    have hr : range val = range w := by
      ext p
      constructor
      · rintro ⟨n,rfl⟩
        rcases f n with h|h|h <;> subst n <;> simp [val,Ne.symm hik,Ne.symm hij,Ne.symm hjk]
      · rintro ⟨n,rfl⟩
        rcases fr n with h|h|h <;> subst n
        · exact ⟨k,by simp [val,Ne.symm hik,Ne.symm hjk]⟩
        · exact ⟨j,by simp [val,Ne.symm hij]⟩
        · exact ⟨i,by simp [val]⟩
    refine ⟨⟨val,a,g,sub_pos.mpr ord,hw.trans (congrArg (convexHull ℝ) hr.symm),?_⟩⟩
    intro n m
    rcases f n with h|h|h <;> subst n <;> rcases f m with h|h|h <;> subst m <;>
      simp [a,val,g,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk,ui,vi,S,Rj,Ri] <;> ring
  rcases lt_trichotomy (b.coord j (w u)) (b.coord j (w v)) with h | h | h
  · exact assemble u v uv zu zv ui vi h
  · exfalso
    have he : w u = w v := by
      apply b.ext_elem
      intro n
      have hh : n = i ∨ n = j ∨ n = k := by omega
      rcases hh with H|H|H <;> subst n <;> simp [ui,vi,h,S]
    have hz := eqd u v uv
    rw [he,dist_self] at hz
    linarith
  · exact assemble v u uv.symm zv zu vi ui h

end TriLower
