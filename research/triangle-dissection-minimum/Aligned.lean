import CommonLine
import FullEdge
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def IsAligned (U V : Set Plane) : Prop :=
  ∃ (r : ℝ) (w : Plane), r ≠ 0 ∧ V = (fun x => r • x + w) '' U

theorem IsAligned.refl (S : Set Plane) : IsAligned S S := ⟨1,0,by norm_num,by simp⟩

theorem IsAligned.trans {S U V : Set Plane} (h : IsAligned S U) (g : IsAligned U V) :
    IsAligned S V := by
  obtain ⟨r,w,hr,rfl⟩ := h
  obtain ⟨a,v,ha,rfl⟩ := g
  refine ⟨a*r,a • w+v,mul_ne_zero ha hr,?_⟩
  rw [image_image]
  apply image_congr
  intro x _
  simp [smul_add,mul_smul,add_assoc]

def scaleAt (r : ℝ) (w : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun x := r • x+w
  linear := r • LinearMap.id
  map_vadd' p v := by
    change r • (v+p)+w=r • v+(r • p+w)
    rw [smul_add, add_assoc]

theorem aligned_of_two_contacts {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (dis : Disjoint (interior U) (interior V)) {x y : Plane}
    (hx : x ∈ U ∩ V) (hy : y ∈ U ∩ V) (hne : x ≠ y) : IsAligned U V := by
  obtain ⟨A,hA,B,hB,hab,lineU⟩ := full_side_on_common_line hU hV dis hx hy hne
  obtain ⟨P,hP,Q,hQ,hpq,lineV⟩ := full_side_on_common_line hV hU dis.symm ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩ hne
  have eq := lineV.symm.trans lineU
  have pL : P ∈ line[ℝ,A,B] := eq ▸ left_mem_affineSpan_pair ℝ P Q
  have qL : Q ∈ line[ℝ,A,B] := eq ▸ right_mem_affineSpan_pair ℝ P Q
  obtain ⟨a,ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp pL
  obtain ⟨c,hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp qL
  let r := c-a
  have hr : r ≠ 0 := by
    intro e
    have h : c=a := sub_eq_zero.mp e
    have pq : P=Q := ha.symm.trans (h ▸ hc)
    exact (dist_pos.mp (hpq ▸ hV.1)) pq
  let w := P - r • A
  let F := scaleAt r w
  have fa : F A = P := by change r • A + (P-r • A) = P; abel
  have fb : F B = Q := by
    change r • B + (P-r • A) = Q
    rw [←ha,←hc,lineMap_apply_module,lineMap_apply_module]
    dsimp [r]; module
  have distF (p q : Plane) : dist (F p) (F q) = |r| * dist p q := by
    simp only [dist_eq_norm]
    change ‖(r • p+w)-(r • q+w)‖ = |r| * ‖p-q‖
    rw [add_sub_add_right_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs]
  obtain ⟨C,hca,hcb,hullU⟩ := full_edge_frame hU hA hB hab
  obtain ⟨R,hrp,hrq,hullV⟩ := full_edge_frame hV hP hQ hpq
  have scl := distF A B
  rw [fa,fb,hpq,hab] at scl
  have fcp : dist (F C) P=t := by rw [←fa,distF,hca,←scl]
  have fcq : dist (F C) Q=t := by rw [←fb,distF,hcb,←scl]
  rcases other_apex hV.1 hpq fcp fcq hrp hrq with tip | tip
  · refine ⟨r,w,hr,?_⟩
    change V = F '' U
    rw [hullU,hullV,AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton,fa,fb,tip]
  · let v := P+Q-w
    let G := scaleAt (-r) v
    have flip (p : Plane) : G p = P+Q-F p := by
      change (-r) • p + (P+Q-w) = P+Q-(r • p+w)
      rw [neg_smul]
      abel
    have ga : G A=Q := by rw [flip,fa]; abel
    have gb : G B=P := by rw [flip,fb]; abel
    have gc : G C=R := (flip C).trans tip.symm
    refine ⟨-r,v,neg_ne_zero.mpr hr,?_⟩
    change V = G '' U
    rw [hullU,hullV,AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton,ga,gb,gc,Set.insert_comm Q P]

theorem alignment_propagates {n : ℕ} {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (hc : Convex ℝ (⋃ i,T i))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    {S : Set Plane} (start : ∃ i, IsAligned S (T i)) : ∀ j, IsAligned S (T j) := by
  apply propagate_across_sides shape hc dis _ start
  intro i j hi hxy
  by_cases hij : i=j
  · exact hij ▸ hi
  obtain ⟨x,hx,y,hy,hne⟩ := hxy
  exact hi.trans (aligned_of_two_contacts (shape i) (shape j) (dis i j hij) hx hy hne)

end TriLower
