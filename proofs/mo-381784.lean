import OMAStatements.S_mo_381784

open OMA.S_mo_381784

private def cubic (a b c : ℝ) : ℝ :=
  a^3-a^2*b-a^2*c-a*b^2-a*b*c-a*c^2+b^3-b^2*c-b*c^2+c^3

private def coeff (a b c : ℝ) : ℝ :=
  (b-c)*(a-b-c)*(a^2-b^2-b*c-c^2)*(a^2-b^2+b*c-c^2)*
    (a^3+a^2*b+a^2*c-a*b^2-a*b*c-a*c^2-b^3+b^2*c+b*c^2-c^3)

private def scale (a b : ℝ) : ℝ :=
  3*(a-b)*(b-1)*(1-a)*(a+b+1)*cubic a b 1

private theorem incenter_on (a b : ℝ) :
    onCircle a b 1 (scale a b) (coeff a b 1) (coeff b 1 a) (coeff 1 a b) (a,b,1) := by
  unfold onCircle scale coeff cubic
  dsimp only
  ring

set_option maxHeartbeats 800000 in
private theorem reflection_on (a b : ℝ) :
    onCircle a b 1 (scale a b) (coeff a b 1) (coeff b 1 a) (coeff 1 a b) (x79 a b 1) := by
  unfold onCircle x79 sideExpr scale coeff cubic
  dsimp only
  ring

set_option maxHeartbeats 900000 in
private theorem fermat_on (a b t : ℝ) (ht : t^2 = 3*(a+b+1)*(-a+b+1)*(a-b+1)*(a+b-1)) :
    onCircle a b 1 (scale a b) (coeff a b 1) (coeff b 1 a) (coeff 1 a b) (fermat a b 1 t) := by
  unfold onCircle fermat fermatCoord
  dsimp only
  linear_combination (norm := (unfold scale coeff cubic; ring)) (scale a b * (3*a^2*b^2) -
      (a^2+b^2+1)*(coeff a b 1*a^2+coeff b 1 a*b^2+coeff 1 a b)) * ht

theorem OMA.solution : type_of% @OMA.S_mo_381784.main := by
  intro a b ha hb hab hA hB hn hbn han
  dsimp only
  have ht := Real.sq_sqrt (show 0 ≤ 3*(a+b+1)*(-a+b+1)*(a-b+1)*(a+b-1) from by
    have : 0 < -a+b+1 := by linarith
    have : 0 < a-b+1 := by linarith
    have : 0 < a+b-1 := by linarith
    positivity)
  have hc : cubic a b 1 < 0 := by
    let x := (b+1-a)/2
    let y := (a+1-b)/2
    let z := (a+b-1)/2
    have hx : 0 < x := by dsimp [x]; linarith
    have hy : 0 < y := by dsimp [y]; linarith
    have hz : 0 < z := by dsimp [z]; linarith
    have eq : -cubic a b 1 = 3*(x+y+z)*(x*y+x*z+y*z)+5*x*y*z := by
      unfold cubic x y z
      ring
    linarith [show 0 < 3*(x+y+z)*(x*y+x*z+y*z)+5*x*y*z by positivity]
  refine ⟨?_, scale a b, coeff a b 1, coeff b 1 a, coeff 1 a b, ?_,
    incenter_on a b, reflection_on a b, fermat_on a b _ ht, fermat_on a b _ ?_⟩
  · unfold reflectedConcurrent x79
    constructor <;> dsimp only <;> ring
  · unfold scale
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (sub_ne_zero.mpr hn)) (sub_ne_zero.mpr hbn)) (sub_ne_zero.mpr han.symm)) (by positivity)) hc.ne
  · simpa using ht
