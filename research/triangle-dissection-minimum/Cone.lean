import BaseCoords

open OMA.S_oeis_a290653
open scoped RealInnerProductSpace
namespace TriLower

/-- Two equally long rays that make 60 degrees inside a 60-degree sector
must be its two boundary rays. In oblique coordinates the norm form is x²+xy+y². -/
private theorem boundary_rays {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hp : 0 < x^2 + x*y + y^2)
    (hn : z^2 + z*w + w^2 = x^2 + x*y + y^2)
    (hi : 2*x*z+x*w+y*z+2*y*w = x^2+x*y+y^2) :
    (y = 0 ∧ z = 0 ∧ w = x) ∨ (x = 0 ∧ w = 0 ∧ z = y) := by
  let Q := x^2 + x*y + y^2
  have h : 3*Q*(w+x)*(w-x-y) = 0 := by
    dsimp [Q]
    linear_combination (2*x+y)^2 * hn -
      ((2*x+y)*z+(x-y)*w+(x^2+x*y+y^2)) * hi
  have hQ : 0 < Q := hp
  rcases mul_eq_zero.mp h with hm | hm
  · have h' : w+x = 0 := (mul_eq_zero.mp hm).resolve_left (by positivity)
    have X : x = 0 := by linarith
    have W : w = 0 := by linarith
    subst x; subst w
    exact Or.inr ⟨rfl,rfl,by nlinarith⟩
  · have W : w = x+y := by linarith
    rw [W] at hi
    have hsum : (2*x+y)*(z+y) = 0 := by linarith only [hi]
    have hpos : 0 < 2*x+y := by
      by_contra! hneg
      have X : x = 0 := by linarith
      have Y : y = 0 := by linarith
      simp [X,Y] at hp
    have ZY : z+y=0 := (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hpos)
    exact Or.inl ⟨by linarith,by linarith,by linarith⟩

private theorem gram {A B C : Plane} {L : ℝ}
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L) :
    inner ℝ (B-A) (B-A) = L^2 ∧ inner ℝ (C-A) (C-A) = L^2 ∧ 2*inner ℝ (B-A) (C-A) = L^2 := by
  have hb : inner ℝ (B-A) (B-A) = L^2 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm,
    dist_comm B A, hAB]
  have hc : inner ℝ (C-A) (C-A) = L^2 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hCA]
  have hbc : inner ℝ ((B-A)-(C-A)) ((B-A)-(C-A)) = L^2 := by
    rw [show (B-A)-(C-A) = B-C by abel, real_inner_self_eq_norm_sq, ← dist_eq_norm,hBC]
  generalize B-A = U at hb hbc ⊢
  generalize C-A = V at hc hbc ⊢
  have rev : inner ℝ V U = inner ℝ U V := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, hb, hc, rev] at hbc
  exact ⟨hb,hc,by linarith⟩

theorem incident_shape {A B C P R : Plane} {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hAP : dist A P = s) (hPR : dist P R = s) (hRA : dist R A = s)
    (hP : P ∈ convexHull ℝ {A,B,C}) (hR : R ∈ convexHull ℝ {A,B,C}) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      convexHull ℝ {A,P,R} = convexHull ℝ {A,A+t • (B-A),A+t • (C-A)} := by
  obtain ⟨x,y,hx,hy,hxy,eqP⟩ := mem_triangle.mp hP
  obtain ⟨z,w,hz,hw,hzw,eqR⟩ := mem_triangle.mp hR
  obtain ⟨hb,hc,hbc⟩ := gram hAB hBC hCA
  obtain ⟨hp,hr,hpr⟩ := gram hAP hPR hRA
  have hP' : P-A = x • (B-A) + y • (C-A) := by rw [eqP]; abel
  have hR' : R-A = z • (B-A) + w • (C-A) := by rw [eqR]; abel
  have hbc' : inner ℝ (B-A) (C-A) = L^2 / 2 := by linarith
  have hcb' : inner ℝ (C-A) (B-A) = L^2 / 2 := (real_inner_comm _ _).trans hbc'
  simp only [hP',hR',inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hb,hc,hcb',hbc'] at hp hr hpr
  have hxn : (x^2+x*y+y^2)*L^2 = s^2 := by linarith only [hp]
  have hzn : (z^2+z*w+w^2)*L^2 = s^2 := by linarith only [hr]
  have hdot : (2*x*z+x*w+y*z+2*y*w)*L^2 = s^2 := by linarith only [hpr]
  have hpos : 0 < x^2+x*y+y^2 := by
    exact pos_of_mul_pos_left (hxn.symm ▸ sq_pos_of_pos hs) (sq_nonneg L)
  rcases boundary_rays hx hy hz hw hpos
      ((mul_right_cancel₀ (by positivity : L^2 ≠ 0)) (hzn.trans hxn.symm))
      ((mul_right_cancel₀ (by positivity : L^2 ≠ 0)) (hdot.trans hxn.symm)) with h | h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨w, by nlinarith only [hw,hpos], by linarith, by simp [eqP,eqR]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨z, by nlinarith only [hz,hpos], by linarith, by
      simp only [eqP,eqR,zero_smul,zero_add,add_zero]
      congr 1
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto⟩

end TriLower
