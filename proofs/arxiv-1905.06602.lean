import OMAStatements.S_arxiv_1905_06602

/-!
The complete stationary-probability-vector equivalence for reactive games.
Source: Yuma Fujimoto and Kunihiko Kaneko, Emergence of Exploitation as
Symmetry Breaking in Iterated Prisoners Dilemma, Physical Review Research1
(2019),033077 (refereed), DOIhttps://doi.org/10.1103/PhysRevResearch.1.033077 ,
https://arxiv.org/abs/1905.06602 , Supporting Information SectionVII,
equations17-21. The stale site brief names no canonical formalizer/PR.

The marginal/covariance elimination proof and Lean code are authored here.
No prior factorization of an arbitrary stationary vector is assumed.
Its marginals satisfy two affine equations; eliminating one marginal
and then the covariance uses the same nonzero denominator. Positive
numerator and complementary-numerator decompositions prove the candidate
is a probability vector. A direct product-transition calculation proves
existence. No external target proof code or other agent mathematical
note is used. This is the whole finite matrix theorem, not the source's
learning-dynamics or exploitation conclusions.
-/
namespace OwnReactive
open OMA.S_arxiv_1905_06602
open scoped BigOperators Matrix

def prodDist (x y : ℝ) : Fin 4 → ℝ :=
  ![x*y,x*(1-y),(1-x)*y,(1-x)*(1-y)]

lemma transition_product (xC xD yC yD x y : ℝ) :
    (OMA.S_arxiv_1905_06602.transition xC xD yC yD).mulVec (prodDist x y) =
      prodDist (xD+(xC-xD)*y) (yD+(yC-yD)*x) := by
  ext i
  fin_cases i <;> simp [OMA.S_arxiv_1905_06602.transition,prodDist,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

lemma unique_of_rates (xC xD yC yD x y : ℝ)
    (hd : 1-(xC-xD)*(yC-yD) ≠ 0)
    (hex : x=xD+(xC-xD)*y) (hey : y=yD+(yC-yD)*x)
    (p : Fin 4 → ℝ) (hs : (∑ i, p i)=1)
    (hp : (OMA.S_arxiv_1905_06602.transition xC xD yC yD).mulVec p=p) : p=prodDist x y := by
  have h0 := congrFun hp 0
  have h1 := congrFun hp 1
  have h2 := congrFun hp 2
  simp [OMA.S_arxiv_1905_06602.transition,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2
  simp [Fin.sum_univ_succ] at hs
  have hx : p 0+p 1 = xD+(xC-xD)*(p 0+p 2) := by
    linear_combination -h0-h1+xD*hs
  have hy : p 0+p 2 = yD+(yC-yD)*(p 0+p 1) := by
    linear_combination -h0-h2+yD*hs
  have hpx : p 0+p 1=x := by
    have he : (1-(xC-xD)*(yC-yD))*((p 0+p 1)-x)=0 := by
      linear_combination hx+(xC-xD)*hy-hex-(xC-xD)*hey
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
  have hpy : p 0+p 2=y := by
    have he : (1-(xC-xD)*(yC-yD))*((p 0+p 2)-y)=0 := by
      linear_combination hy+(yC-yD)*hx-hey-(yC-yD)*hex
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
  have hp1 : p 1=x-p 0 := by linarith
  have hp2 : p 2=y-p 0 := by linarith
  have hp3 : p 3=1-x-y+p 0 := by linarith
  rw [hp1,hp2,hp3] at h0
  have hp0 : p 0=x*y := by
    have he : (1-(xC-xD)*(yC-yD))*(p 0-x*y)=0 := by
      linear_combination -h0-y*hex-(xD+(xC-xD)*y)*hey
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
  ext i
  fin_cases i <;> simp [prodDist] <;> linarith

lemma own_root : type_of% @OMA.S_arxiv_1905_06602.main := by
  intro xC xD yC yD hxC hxD hyC hyD p
  let d := 1-(xC-xD)*(yC-yD)
  let nx := xD+(xC-xD)*yD
  let ny := yD+(yC-yD)*xD
  have hnx : 0<nx := by
    change 0<xD+(xC-xD)*yD
    have h := add_pos (mul_pos hxD.1 (sub_pos.mpr hyD.2)) (mul_pos hxC.1 hyD.1)
    nlinarith
  have hny : 0<ny := by
    change 0<yD+(yC-yD)*xD
    have h := add_pos (mul_pos hyD.1 (sub_pos.mpr hxD.2)) (mul_pos hyC.1 hxD.1)
    nlinarith
  have hdnx : 0<d-nx := by
    change 0<(1-(xC-xD)*(yC-yD))-(xD+(xC-xD)*yD)
    have h := add_pos (mul_pos (sub_pos.mpr hxD.2) (sub_pos.mpr hyC.2))
      (mul_pos (sub_pos.mpr hxC.2) hyC.1)
    nlinarith
  have hdny : 0<d-ny := by
    change 0<(1-(xC-xD)*(yC-yD))-(yD+(yC-yD)*xD)
    have h := add_pos (mul_pos (sub_pos.mpr hyD.2) (sub_pos.mpr hxC.2))
      (mul_pos (sub_pos.mpr hyC.2) hxC.1)
    nlinarith
  have hd : 0<d := by linarith
  have hd0 : d≠0 := ne_of_gt hd
  let x := nx/d
  let y := ny/d
  have hx : x∈Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hnx hd,(div_lt_one hd).mpr (by linarith)⟩
  have hy : y∈Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hny hd,(div_lt_one hd).mpr (by linarith)⟩
  have hex : x=xD+(xC-xD)*y := by
    dsimp [x,y]
    field_simp [hd0]
    dsimp [nx,ny,d]
    ring
  have hey : y=yD+(yC-yD)*x := by
    dsimp [x,y]
    field_simp [hd0]
    dsimp [nx,ny,d]
    ring
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  have heq : OMA.S_arxiv_1905_06602.equilibrium xC xD yC yD=prodDist x y := rfl
  constructor
  · rintro ⟨_hp,hs,hfix⟩
    rw [heq]
    exact unique_of_rates xC xD yC yD x y hd0 hex hey p hs hfix
  · intro hp
    rw [hp,heq]
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [prodDist] <;> positivity
    · simp [prodDist,Fin.sum_univ_succ]
      ring
    · rw [transition_product,←hex,←hey]
end OwnReactive

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := OwnReactive.own_root
