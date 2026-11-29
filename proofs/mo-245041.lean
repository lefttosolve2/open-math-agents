import OMAStatements.S_mo_245041
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp

/-!
A complete proof of the monotonicity asked in MO245041, for all real x,y,b.
The statement uses decreasing in the ordinary nonincreasing sense. The proof
handles the full half-line and the endpoint t=0 by continuity.

Prior mathematics: Ivanisvili and Volberg, Poincare inequality 3/2 on the
Hamming cube, arXiv:1608.04021 (2016), Section3, derives the same normalized
derivative expression and proves its sign for |b|<=y via polynomial
elimination and Sturm arguments. A separate reduction there establishes
the two-point comparison. Ivanisvili, Nazarov and Volberg, Hamming cube and
martingales (2017), DOI10.1016/j.crma.2017.09.013, also proves that comparison
using dual Bellman functions. We make no research-novelty claim.

Here a circle identity and two-dimensional Cauchy-Schwarz directly prove
the derivative sign for every parameter, without a |b|<=y restriction.
For t>0 write u=sqrt(x+t+R+), v=sqrt(x-t+R-), with R+ and R- the inner
radii. Their positive square roots satisfy two quartic identities. Set
r=(u-v)/(u+v), a=r*u*v/t, z=r*y/t-b, D=1-r^2. Those identities imply
a^2-D*a+z^2+b*D*z+r^2=0. Completing two squares and using
(b*U-V)^2>=0 gives a+b*z<=1, exactly the required derivative sign.
All divisions have explicitly nonzero denominators. No division by r occurs.

Related Lean formalizations inspected, with no code reused:
roos-j/lean-isoperim commit7ff0409d716526a54e15dcb3b4fcbab19deda75f,
Isoperim/DIRX/2_Preliminaries/2_1_Reduction_Two_Point_Inequality.lean,
proves a distinct indicator-isoperimetry inequality using a different
piecewise Bellman function. tejasvi/hamming-cube-poincare commit
3acfd50db9c0bde9f3f80f08f254236f07416782 formalizes the distinct sharp
L1Poincare constant. No first-ever Lean Hamming-cube result is claimed.

Source: https://mathoverflow.net/questions/245041/a-two-point-inequality
Prior paper: https://arxiv.org/abs/1608.04021
Related paper: https://www.numdam.org/item/CRMATH_2017__355_10_1072_0.pdf
-/


namespace OMA.S_mo_245041.Algebra

private lemma circle_bound (r a z b : ℝ) (hr : r ^ 2 ≤ 1)
    (heq : a ^ 2 - (1 - r ^ 2) * a + z ^ 2 +
      b * (1 - r ^ 2) * z + r ^ 2 = 0) : a + b * z ≤ 1 := by
  let D := 1 - r ^ 2
  let U := 2 * a - D
  let V := 2 * z + b * D
  let T := 2 - D * (1 - b ^ 2)
  have hD : 0 ≤ D := sub_nonneg.mpr hr
  have hT : 0 < T := by
    have hb := mul_nonneg (sq_nonneg b) hD
    dsimp [T, D] at *
    nlinarith [sq_nonneg r]
  have hc : U ^ 2 + V ^ 2 = (1 + b ^ 2) * D ^ 2 - 4 * r ^ 2 := by
    dsimp [U, V, D]
    linear_combination 4 * heq
  have hgap : T ^ 2 - (1 + b ^ 2) * (U ^ 2 + V ^ 2) =
      4 * r ^ 2 * (2 * (1 + b ^ 2) - b ^ 2 * r ^ 2) := by
    rw [hc]
    dsimp [T, D]
    ring
  have hfactor : 0 ≤ 2 * (1 + b ^ 2) - b ^ 2 * r ^ 2 := by
    have hb := mul_nonneg (sq_nonneg b) hD
    dsimp [D] at hb
    nlinarith [sq_nonneg b]
  have hsquare : (U + b * V) ^ 2 ≤ T ^ 2 := by
    calc
      (U + b * V) ^ 2 ≤ (1 + b ^ 2) * (U ^ 2 + V ^ 2) := by
        nlinarith [sq_nonneg (b * U - V)]
      _ ≤ T ^ 2 := sub_nonneg.mp (by rw [hgap]; positivity)
  have hlinear : U + b * V ≤ T := by nlinarith
  dsimp [U, V, T] at hlinear
  linarith

private lemma numerator_nonneg (x y b t u v : ℝ) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hplus : u ^ 4 - 2 * (x + t) * u ^ 2 = t ^ 2 + (y + b * t) ^ 2)
    (hminus : v ^ 4 - 2 * (x - t) * v ^ 2 = t ^ 2 + (y - b * t) ^ 2) :
    (u - v) * (u * v + b * y) ≤ (1 + b ^ 2) * t * (u + v) := by
  let r := (u - v) / (u + v)
  let a := r * (u * v / t)
  let z := r * (y / t) - b
  have hsum : 0 < u + v := add_pos hu hv
  have hsum0 : u + v ≠ 0 := ne_of_gt hsum
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hr : r ^ 2 ≤ 1 := by
    dsimp [r]
    rw [div_pow, div_le_one (sq_pos_of_pos hsum)]
    nlinarith [mul_pos hu hv]
  have heq : a ^ 2 - (1 - r ^ 2) * a + z ^ 2 +
      b * (1 - r ^ 2) * z + r ^ 2 = 0 := by
    dsimp [a, z, r]
    field_simp
    linear_combination (u - v) * (v ^ 2 * hplus - u ^ 2 * hminus)
  have hbound := circle_bound r a z b hr heq
  have hform : a + b * z =
      (u - v) * (u * v + b * y) / ((u + v) * t) - b ^ 2 := by
    dsimp [a, z, r]
    field_simp
    ring
  rw [hform] at hbound
  have hquot : (u - v) * (u * v + b * y) / ((u + v) * t) ≤ 1 + b ^ 2 := by
    linarith
  have hfinal := (div_le_iff₀ (mul_pos hsum ht)).mp hquot
  nlinarith

end OMA.S_mo_245041.Algebra

namespace OMA.S_mo_245041.Calculus

private noncomputable def radius (x y b t : ℝ) : ℝ :=
  Real.sqrt ((x + t) ^ 2 + t ^ 2 + (y + b * t) ^ 2)

private noncomputable def root (x y b t : ℝ) : ℝ := Real.sqrt (x + t + radius x y b t)

private noncomputable def value (x y b t : ℝ) : ℝ :=
  (2 * (x + t) - radius x y b t) * root x y b t

private lemma radius_sq (x y b t : ℝ) :
    radius x y b t ^ 2 = (x + t) ^ 2 + t ^ 2 + (y + b * t) ^ 2 := by
  exact Real.sq_sqrt (by positivity)

private lemma radius_pos (x y b t : ℝ) (ht : t ≠ 0) : 0 < radius x y b t := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_pos_of_ne_zero ht, sq_nonneg (x + t), sq_nonneg (y + b * t)]

private lemma root_arg_pos (x y b t : ℝ) (ht : t ≠ 0) : 0 < x + t + radius x y b t := by
  have hr := radius_sq x y b t
  have hp := radius_pos x y b t ht
  nlinarith [sq_pos_of_ne_zero ht, sq_nonneg (y + b * t)]

private lemma root_pos (x y b t : ℝ) (ht : t ≠ 0) : 0 < root x y b t :=
  Real.sqrt_pos.mpr (root_arg_pos x y b t ht)

private lemma root_sq (x y b t : ℝ) (ht : t ≠ 0) :
    root x y b t ^ 2 = x + t + radius x y b t :=
  Real.sq_sqrt (le_of_lt (root_arg_pos x y b t ht))

private lemma root_quartic (x y b t : ℝ) (ht : t ≠ 0) :
    root x y b t ^ 4 - 2 * (x + t) * root x y b t ^ 2 =
      t ^ 2 + (y + b * t) ^ 2 := by
  have hs := root_sq x y b t ht
  have hr := radius_sq x y b t
  rw [show root x y b t ^ 4 = (root x y b t ^ 2) ^ 2 by ring, hs]
  nlinarith

private lemma hasDerivAt_radius (x y b t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (radius x y b)
      ((x + t + (1 + b ^ 2) * t + b * y) / radius x y b t) t := by
  have hd : HasDerivAt (fun s : ℝ => (x + s) ^ 2 + s ^ 2 + (y + b * s) ^ 2)
      (2 * (x + t) + 2 * t + 2 * (y + b * t) * b) t := by
    convert!
      (((hasDerivAt_id t).const_add x).pow 2 |>.add ((hasDerivAt_id t).pow 2)
        |>.add ((((hasDerivAt_id t).const_mul b).const_add y).pow 2)) using 1 <;> norm_num
  have harg : (x + t) ^ 2 + t ^ 2 + (y + b * t) ^ 2 ≠ 0 := by
    have := radius_pos x y b t ht
    intro h
    simp [radius, h] at this
  have hdroot := hd.sqrt harg
  change HasDerivAt (radius x y b) _ t at hdroot
  convert hdroot using 1
  change _ = (2 * (x + t) + 2 * t + 2 * (y + b * t) * b) /
    (2 * radius x y b t)
  field_simp
  ring

private lemma hasDerivAt_value (x y b t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (value x y b)
      ((3 / 2 : ℝ) * (root x y b t - ((1 + b ^ 2) * t + b * y) / root x y b t)) t := by
  have hr := hasDerivAt_radius x y b t ht
  have hs := (((hasDerivAt_id t).const_add x).add hr).sqrt
    (ne_of_gt (root_arg_pos x y b t ht))
  have hv := ((((hasDerivAt_id t).const_add x).const_mul 2).sub hr).mul hs
  change HasDerivAt (value x y b) _ t at hv
  convert hv using 1
  have hr0 : radius x y b t ≠ 0 := ne_of_gt (radius_pos x y b t ht)
  have hs0 : root x y b t ≠ 0 := ne_of_gt (root_pos x y b t ht)
  have hsq := root_sq x y b t ht
  change _ = (2 * 1 - (x + t + (1 + b ^ 2) * t + b * y) / radius x y b t) *
      root x y b t + (2 * (x + t) - radius x y b t) *
      ((1 + (x + t + (1 + b ^ 2) * t + b * y) / radius x y b t) /
        (2 * root x y b t))
  field_simp
  rw [hsq]
  ring

private lemma continuous_value (x y b : ℝ) : Continuous (value x y b) := by
  unfold value root radius
  fun_prop

end OMA.S_mo_245041.Calculus
namespace OMA.S_mo_245041

private lemma B_eq_value (x y b t : ℝ) : B x y b t = Calculus.value x y b t := by
  unfold B M Calculus.value Calculus.root Calculus.radius
  rw [Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + (y + b * t) ^ 2)]
  simp only [add_assoc]

private noncomputable def symmetricDerivative (x y b t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (Calculus.root x y b t -
    ((1 + b ^ 2) * t + b * y) / Calculus.root x y b t) -
  (3 / 2 : ℝ) * (Calculus.root x y b (-t) -
    ((1 + b ^ 2) * (-t) + b * y) / Calculus.root x y b (-t))

private lemma hasDerivAt_symmetric (x y b t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => B x y b s + B x y b (-s))
      (symmetricDerivative x y b t) t := by
  have hp := Calculus.hasDerivAt_value x y b t (ne_of_gt ht)
  have hn := (Calculus.hasDerivAt_value x y b (-t)
    (neg_ne_zero.mpr (ne_of_gt ht))).comp t (hasDerivAt_neg t)
  convert! hp.add hn using 1 <;>
    simp only [B_eq_value, symmetricDerivative, Function.comp_def, mul_neg_one, sub_eq_add_neg] <;> rfl

private lemma symmetricDerivative_nonpos (x y b t : ℝ) (ht : 0 < t) :
    symmetricDerivative x y b t ≤ 0 := by
  let u := Calculus.root x y b t
  let v := Calculus.root x y b (-t)
  have hu : 0 < u := Calculus.root_pos x y b t (ne_of_gt ht)
  have hv : 0 < v := Calculus.root_pos x y b (-t) (neg_ne_zero.mpr (ne_of_gt ht))
  have hplus : u ^ 4 - 2 * (x + t) * u ^ 2 = t ^ 2 + (y + b * t) ^ 2 :=
    Calculus.root_quartic x y b t (ne_of_gt ht)
  have hminus : v ^ 4 - 2 * (x - t) * v ^ 2 = t ^ 2 + (y - b * t) ^ 2 := by
    simpa only [mul_neg, sub_eq_add_neg, neg_sq] using
      Calculus.root_quartic x y b (-t) (neg_ne_zero.mpr (ne_of_gt ht))
  have hineq := Algebra.numerator_nonneg x y b t u v ht hu hv hplus hminus
  have hid : symmetricDerivative x y b t =
      (3 / 2 : ℝ) * ((u - v) * (u * v + b * y) - (1 + b ^ 2) * t * (u + v)) /
        (u * v) := by
    change (3 / 2 : ℝ) * (u - ((1 + b ^ 2) * t + b * y) / u) -
      (3 / 2 : ℝ) * (v - ((1 + b ^ 2) * (-t) + b * y) / v) = _
    field_simp
    ring
  rw [hid]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hineq))
    (le_of_lt (mul_pos hu hv))

private lemma monotonicity (x y b : ℝ) :
    AntitoneOn (fun t => B x y b t + B x y b (-t)) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · have hc := (Calculus.continuous_value x y b).add
      ((Calculus.continuous_value x y b).comp continuous_neg)
    convert! hc.continuousOn using 1 <;> simp only [B_eq_value, Function.comp_def] <;> rfl
  · intro t ht
    have htpos : 0 < t := by simpa using ht
    exact (hasDerivAt_symmetric x y b t htpos).differentiableAt.differentiableWithinAt
  · intro t ht
    have htpos : 0 < t := by simpa using ht
    rw [(hasDerivAt_symmetric x y b t htpos).deriv]
    exact symmetricDerivative_nonpos x y b t htpos

end OMA.S_mo_245041

theorem OMA.solution : type_of% @OMA.S_mo_245041.main :=
  OMA.S_mo_245041.monotonicity

