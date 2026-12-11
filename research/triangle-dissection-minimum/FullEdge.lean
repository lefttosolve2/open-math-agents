import Corner
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- A diameter presented as two points of an equilateral triangle is one of its sides. -/
theorem full_edge_frame {s : ℝ} {T : Set Plane} (hs : IsEquilateralTriangle s T)
    {A B : Plane} (hA : A ∈ T) (hB : B ∈ T) (hAB : dist A B = s) :
    ∃ C, dist C A = s ∧ dist C B = s ∧ T = convexHull ℝ {A,B,C} := by
  obtain ⟨h,p,q,r,hpq,hqr,hrp,rfl⟩ := hs
  have hpa := corner_of_full_distance h hpq hqr hrp hA hB hAB
  have hpb := corner_of_full_distance h hpq hqr hrp hB hA ((dist_comm _ _).trans hAB)
  have ne : A ≠ B := dist_pos.mp (hAB ▸ h)
  have rot (x y z : Plane) : ({x,y,z} : Set Plane) = {y,z,x} := by
    ext w; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have swap (x y z : Plane) : ({x,y,z} : Set Plane) = {y,x,z} := by
    ext w; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  simp only [mem_insert_iff,mem_singleton_iff] at hpa hpb
  rcases hpa with ep|ep|ep <;> rcases hpb with eq|eq|eq <;> subst A <;> subst B <;> first
    | contradiction
    | exact ⟨r,hrp,(dist_comm _ _).trans hqr,rfl⟩
    | exact ⟨r,(dist_comm _ _).trans hqr,hrp,congrArg (convexHull ℝ) (swap _ _ _)⟩
    | exact ⟨p,hpq,(dist_comm _ _).trans hrp,congrArg (convexHull ℝ) (rot _ _ _)⟩
    | exact ⟨p,(dist_comm _ _).trans hrp,hpq,congrArg (convexHull ℝ) ((rot _ _ _).trans (swap _ _ _))⟩
    | exact ⟨q,hqr,(dist_comm _ _).trans hpq,congrArg (convexHull ℝ) (rot _ _ _).symm⟩
    | exact ⟨q,(dist_comm _ _).trans hpq,hqr,congrArg (convexHull ℝ) ((rot _ _ _).symm.trans (swap _ _ _))⟩

theorem other_apex {s : ℝ} {A B C D : Plane} (h : 0 < s) (hab : dist A B = s)
    (hca : dist C A = s) (hcb : dist C B = s) (hda : dist D A = s) (hdb : dist D B = s) :
    D = C ∨ D = A+B-C := by
  have hab' : A ≠ B := dist_pos.mp (hab ▸ h)
  have hne : C ≠ A+B-C := by
    intro e
    have v : A-B = (2:ℝ) • (C-B) := by
      calc
        A-B = (A+B-C) + C - B - B := by abel
        _ = _ := by rw [←e,two_smul]; abel
    rw [dist_eq_norm,v,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
      ← dist_eq_norm,hcb] at hab
    linarith
  have hA : dist (A+B-C) A = s := by
    rw [dist_eq_norm,show A+B-C-A=B-C by abel,← dist_eq_norm, dist_comm,hcb]
  have hB : dist (A+B-C) B = s := by
    rw [dist_eq_norm,show A+B-C-B=A-C by abel,← dist_eq_norm, dist_comm,hca]
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp [Plane])
    hab' hne hca hA hda hcb hB hdb

/-- Two different equilateral tiles sharing a full edge are point reflections of each other. -/
theorem full_edge_reflection {s : ℝ} {U V : Set Plane} (hu : IsEquilateralTriangle s U)
    (hv : IsEquilateralTriangle s V) (hne : U ≠ V) {A B : Plane} (ha : A ∈ U ∩ V)
    (hb : B ∈ U ∩ V) (hab : dist A B = s) : V = (fun x => A+B-x) '' U := by
  obtain ⟨C,hca,hcb,hU⟩ := full_edge_frame hu ha.1 hb.1 hab
  obtain ⟨D,hda,hdb,hV⟩ := full_edge_frame hv ha.2 hb.2 hab
  have apex := (other_apex hu.1 hab hca hcb hda hdb).resolve_left
    (fun e => hne (hU.trans (e ▸ hV.symm)))
  let g : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun x => A+B-x, linear := -LinearMap.id
      map_vadd' := by intro p v; change A+B-(v+p) = -v+(A+B-p); abel }
  change V = g '' U
  rw [hU,hV,AffineMap.image_convexHull]
  simp only [image_insert_eq,image_singleton]
  change convexHull ℝ {A,B,D} = convexHull ℝ {A+B-A,A+B-B,A+B-C}
  rw [show A+B-A=B by abel, show A+B-B=A by abel, ← apex]
  congr 1
  exact Set.insert_comm _ _ _

/-- The two distinct full-edge neighbors of a single equal-sized tile differ by a translation. -/
theorem neighbors_translate {s : ℝ} {U V W : Set Plane}
    (hu : IsEquilateralTriangle s U) (hv : IsEquilateralTriangle s V) (hw : IsEquilateralTriangle s W)
    (huv : U ≠ V) (huw : U ≠ W) {A B C D : Plane}
    (hA : A ∈ U ∩ V) (hB : B ∈ U ∩ V) (hab : dist A B = s)
    (hC : C ∈ U ∩ W) (hD : D ∈ U ∩ W) (hcd : dist C D = s) :
    ∃ v : Plane, W = (fun x => x+v) '' V := by
  refine ⟨(C+D)-(A+B),?_⟩
  rw [full_edge_reflection hu hv huv hA hB hab,full_edge_reflection hu hw huw hC hD hcd,
    Set.image_image]
  apply Set.image_congr
  intro x _
  abel

end TriLower
