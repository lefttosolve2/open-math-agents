import Cone
import Corner

open OMA.S_oeis_a290653
namespace TriLower

/-- An equilateral tile containing an outer vertex is a homothetic copy
of the outer triangle, centered at that vertex. -/
theorem corner_shape {L s : ℝ} {A B C : Plane} {T : Set Plane}
    (hL : 0 < L) (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hT : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ {A,B,C}) (hA : A ∈ T) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ T = AffineMap.homothety A t '' convexHull ℝ {A,B,C} := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := hT
  have shape {P R : Plane} (hAP : dist A P = s) (hPR : dist P R = s)
      (hRA : dist R A = s) (hh : convexHull ℝ {p,q,r} = convexHull ℝ {A,P,R}) :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ convexHull ℝ {p,q,r} =
        AffineMap.homothety A t '' convexHull ℝ {A,B,C} := by
    rw [hh] at hsub ⊢
    have hP := hsub (subset_convexHull ℝ _ (show P ∈ ({A,P,R} : Set Plane) by simp))
    have hR := hsub (subset_convexHull ℝ _ (show R ∈ ({A,P,R} : Set Plane) by simp))
    obtain ⟨t,ht,hle,heq⟩ := incident_shape hL hs hAB hBC hCA hAP hPR hRA hP hR
    refine ⟨t,ht,hle, heq.trans ?_⟩
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, AffineMap.homothety_apply_same]
    congr 1
    change _ = {A,t • (B-A) + A,t • (C-A) + A}
    simp only [add_comm A]
  rcases vertex_of_mem hL hAB hBC hCA hsub hA with h | h | h
  · subst p
    exact shape hpq hqr hrp rfl
  · subst q
    apply shape hqr hrp hpq
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · subst r
    apply shape hrp hpq hqr
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

end TriLower
