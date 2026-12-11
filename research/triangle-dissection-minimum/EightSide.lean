import EightLevel
import FullEdge
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem full_side_on_affine_face {s : ℝ} {T : Set Plane} (hT : IsEquilateralTriangle s T)
    (f : Plane →ᵃ[ℝ] ℝ) (hn : ∀ p ∈ T, 0 ≤ f p) {x y : Plane}
    (hx : x ∈ T) (hy : y ∈ T) (hfx : f x = 0) (hfy : f y = 0) (hxy : x ≠ y) :
    ∃ A ∈ T, ∃ B ∈ T, f A = 0 ∧ f B = 0 ∧ dist A B = s := by
  obtain ⟨hs,P,Q,R,hPQ,hQR,hRP,rfl⟩ := hT
  let w : Fin 3 → Plane := ![P,Q,R]
  have hr : range w = {P,Q,R} := by
    simp only [w, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
  rw [←hr] at hn hx hy ⊢
  have hv (j : Fin 3) := subset_convexHull ℝ (range w) (mem_range_self j)
  obtain ⟨j,k,hjk,hj,hk⟩ := TriangleLower.two_generators_on_face f w (fun n => hn _ (hv n)) hx hy hfx hfy hxy
  refine ⟨w j,hv j,w k,hv k,hj,hk,?_⟩
  have ac : dist P R = s := (dist_comm _ _).trans hRP
  fin_cases j <;> fin_cases k <;> simp_all [w,dist_comm] <;> exact ac

theorem UpperContact.full_side {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {T : Set Plane}
    {h s : ℝ} (hc : UpperContact b k T h) (hT : IsEquilateralTriangle s T) :
    ∃ A ∈ T, ∃ B ∈ T, b.coord k A = h ∧ b.coord k B = h ∧ dist A B = s := by
  obtain ⟨x,hx,y,hy,hxy,cx,cy⟩ := hc.2
  let f := AffineMap.const ℝ Plane h - b.coord k
  have hf (x : Plane) : f x = h-b.coord k x := rfl
  obtain ⟨A,hA,B,hB,zA,zB,hd⟩ := full_side_on_affine_face hT f
    (fun q hq => by rw [hf]; exact sub_nonneg.mpr (hc.1 q hq))
    hx hy (by rw [hf,cx,sub_self]) (by rw [hf,cy,sub_self]) hxy
  rw [hf] at zA zB
  exact ⟨A,hA,B,hB,by linarith,by linarith,hd⟩

theorem reflect_of_equal_faces {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {S T : Set Plane}
    {h s t : ℝ} (hS : IsEquilateralTriangle s S) (hT : IsEquilateralTriangle t T)
    (hc : UpperContact b k T h) (hl : ∀ p ∈ S, h ≤ b.coord k p) (hne : S ≠ T)
    (eq : S ∩ {p | b.coord k p=h} = T ∩ {p | b.coord k p=h}) :
    s=t ∧ ∃ A ∈ S ∩ T, ∃ B ∈ S ∩ T,
      b.coord k A=h ∧ b.coord k B=h ∧ dist A B=s ∧ T=(fun x => A+B-x) '' S := by
  obtain ⟨A,hA,B,hB,ca,cb,hab⟩ := hc.full_side hT
  have into {p} (hp : p ∈ T) (he : b.coord k p=h) : p ∈ S :=
    (show p ∈ S ∩ {p | b.coord k p=h} by rw [eq]; exact ⟨hp,he⟩).1
  have ia := into hA ca
  have ib := into hB cb
  have ab : A ≠ B := dist_pos.mp (hab ▸ hT.1)
  let f := b.coord k - AffineMap.const ℝ Plane h
  have hf (q : Plane) : f q = b.coord k q - h := rfl
  obtain ⟨C,hC,D,hD,zC,zD,hcd⟩ := full_side_on_affine_face hS f
    (fun q hq => by rw [hf]; exact sub_nonneg.mpr (hl q hq)) ia ib
    (by rw [hf,ca,sub_self]) (by rw [hf,cb,sub_self]) ab
  have out {q} (hq : q ∈ S) (he : f q=0) : q ∈ T :=
    (show q ∈ T ∩ {p | b.coord k p=h} by rw [←eq]; exact ⟨hq,sub_eq_zero.mp he⟩).1
  have bound {l : ℝ} {X : Set Plane} (ht : IsEquilateralTriangle l X) {p q : Plane}
      (hp : p ∈ X) (hq : q ∈ X) : dist p q ≤ l := by
    obtain ⟨hl,p',q',r',a,d,c,rfl⟩ := ht
    exact dist_le_side hl.le a d c hp hq
  have hst : s=t := le_antisymm (hcd ▸ bound hT (out hC zC) (out hD zD)) (hab ▸ bound hS ia ib)
  rw [←hst] at hT hab
  exact ⟨hst,A,⟨ia,hA⟩,B,⟨ib,hB⟩,ca,cb,hab,full_edge_reflection hS hT hne ⟨ia,hA⟩ ⟨ib,hB⟩ hab⟩

end TriLower
