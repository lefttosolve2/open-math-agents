import OMAStatements.S_mo_178616

open scoped BigOperators NNReal
open OMA.S_mo_178616

namespace PartialFractionCollision

-- Rational midpoint and error bound for a real number.
structure Enclosure where
  midpoint : ℚ
  radius : ℚ

def Enclosure.Contains (a : Enclosure) (x : ℝ) : Prop :=
  |x - (a.midpoint : ℝ)| ≤ (a.radius : ℝ)

def Enclosure.add (a b : Enclosure) : Enclosure :=
  ⟨a.midpoint + b.midpoint, a.radius + b.radius⟩

def Enclosure.neg (a : Enclosure) : Enclosure :=
  ⟨-a.midpoint, a.radius⟩

def Enclosure.mul (a b : Enclosure) : Enclosure :=
  ⟨a.midpoint * b.midpoint,
    |a.midpoint| * b.radius + a.radius * |b.midpoint| + a.radius * b.radius⟩

theorem Enclosure.contains_add {a b : Enclosure} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x + y) := by
  unfold Contains at *
  simp only [add, Rat.cast_add]
  calc
    |x + y - (↑a.midpoint + ↑b.midpoint)| =
        |(x - ↑a.midpoint) + (y - ↑b.midpoint)| := by congr 1 <;> ring
    _ ≤ |x - ↑a.midpoint| + |y - ↑b.midpoint| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

theorem Enclosure.contains_neg {a : Enclosure} {x : ℝ}
    (hx : a.Contains x) : a.neg.Contains (-x) := by
  unfold Contains at *
  simpa only [neg, Rat.cast_neg, neg_sub_neg, abs_sub_comm (a.midpoint : ℝ) x] using hx

theorem Enclosure.contains_mul {a b : Enclosure} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x * y) := by
  unfold Contains at *
  simp only [mul, Rat.cast_add, Rat.cast_mul, Rat.cast_abs]
  let u : ℝ := a.midpoint
  let v : ℝ := b.midpoint
  change |x - u| ≤ (a.radius : ℝ) at hx
  change |y - v| ≤ (b.radius : ℝ) at hy
  change |x * y - u * v| ≤ |u| * ↑b.radius + ↑a.radius * |v| + ↑a.radius * ↑b.radius
  rw [show x * y - u * v = u * (y - v) + (x - u) * v + (x - u) * (y - v) by ring]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
  simp only [abs_mul]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
    (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

inductive Expr where
  | constant (q : ℚ)
  | coord (i : Fin 6)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)

def Expr.eval (x : Fin 6 → ℝ) : Expr → ℝ
  | .constant q => q
  | .coord i => x i
  | .add a b => a.eval x + b.eval x
  | .neg a => -a.eval x
  | .mul a b => a.eval x * b.eval x

def Expr.bound (c : Fin 6 → ℚ) (r : ℚ) : Expr → Enclosure
  | .constant q => ⟨q, 0⟩
  | .coord i => ⟨c i, r⟩
  | .add a b => (a.bound c r).add (b.bound c r)
  | .neg a => (a.bound c r).neg
  | .mul a b => (a.bound c r).mul (b.bound c r)

theorem Expr.bound_sound (c : Fin 6 → ℚ) (r : ℚ) (x : Fin 6 → ℝ)
    (hx : ∀ i, |x i - (c i : ℝ)| ≤ (r : ℝ)) (e : Expr) :
    (e.bound c r).Contains (e.eval x) := by
  induction e with
  | constant q => simp [bound, eval, Enclosure.Contains]
  | coord i => exact hx i
  | add _ _ ha hb => exact Enclosure.contains_add ha hb
  | neg _ ha => exact Enclosure.contains_neg ha
  | mul _ _ ha hb => exact Enclosure.contains_mul ha hb

-- A secant coefficient for each coordinate, using the product difference rule.
def Expr.secant (x y : Fin 6 → ℝ) (j : Fin 6) : Expr → ℝ
  | .constant _ => 0
  | .coord i => if i = j then 1 else 0
  | .add a b => a.secant x y j + b.secant x y j
  | .neg a => -a.secant x y j
  | .mul a b => a.eval x * b.secant x y j + a.secant x y j * b.eval y

def Expr.secantBound (c : Fin 6 → ℚ) (r : ℚ) (j : Fin 6) : Expr → Enclosure
  | .constant _ => ⟨0, 0⟩
  | .coord i => ⟨if i = j then 1 else 0, 0⟩
  | .add a b => (a.secantBound c r j).add (b.secantBound c r j)
  | .neg a => (a.secantBound c r j).neg
  | .mul a b =>
    ((a.bound c r).mul (b.secantBound c r j)).add
      ((a.secantBound c r j).mul (b.bound c r))

theorem Expr.secant_sound (c : Fin 6 → ℚ) (r : ℚ) (x y : Fin 6 → ℝ)
    (hx : ∀ i, |x i - (c i : ℝ)| ≤ (r : ℝ))
    (hy : ∀ i, |y i - (c i : ℝ)| ≤ (r : ℝ)) (j : Fin 6) (e : Expr) :
    (e.secantBound c r j).Contains (e.secant x y j) := by
  induction e with
  | constant q => simp [secantBound, secant, Enclosure.Contains]
  | coord i => by_cases h : i = j <;> simp [secantBound, secant, Enclosure.Contains, h]
  | add _ _ ha hb => exact Enclosure.contains_add ha hb
  | neg _ ha => exact Enclosure.contains_neg ha
  | mul a b ha hb =>
    exact Enclosure.contains_add
      (Enclosure.contains_mul (a.bound_sound c r x hx) hb)
      (Enclosure.contains_mul ha (b.bound_sound c r y hy))

theorem Expr.secant_identity (x y : Fin 6 → ℝ) (e : Expr) :
    e.eval x - e.eval y = ∑ j, e.secant x y j * (x j - y j) := by
  induction e with
  | constant q => simp [eval, secant]
  | coord i =>
    simpa only [eval, secant, ite_mul, one_mul, zero_mul, Finset.mem_univ, if_true] using
      (Finset.sum_ite_eq i (fun j : Fin 6 => x j - y j) (s := Finset.univ)).symm
  | add a b ha hb =>
    simp only [eval, secant, add_mul, Finset.sum_add_distrib, ← ha, ← hb]
    ring
  | neg a ha =>
    simp only [eval, secant, neg_mul, Finset.sum_neg_distrib, ← ha]
    ring
  | mul a b ha hb =>
    simp only [eval, secant, add_mul, Finset.sum_add_distrib]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show (∑ j, a.secant x y j * (b.eval y * (x j - y j))) =
        (∑ j, a.secant x y j * (x j - y j)) * b.eval y by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring]
    rw [← ha, ← hb]
    ring

theorem Enclosure.abs_le {a : Enclosure} {x : ℝ} (hx : a.Contains x) {b : ℚ}
    (hb : |a.midpoint| + a.radius ≤ b) : |x| ≤ (b : ℝ) := by
  unfold Contains at hx
  have hb' : |(a.midpoint : ℝ)| + (a.radius : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  calc
    |x| = |(a.midpoint : ℝ) + (x - a.midpoint)| := by congr 1 <;> ring
    _ ≤ |(a.midpoint : ℝ)| + |x - (a.midpoint : ℝ)| := abs_add_le _ _
    _ ≤ _ := (add_le_add_right hx _).trans hb'

end PartialFractionCollision
namespace PartialFractionCollision

def center : Fin 6 → ℚ :=
  ![-12089821861890499 / 10000000000000000, 38116049617323312 / 10000000000000000,
    16808752223528074 / 10000000000000000, 18684527879175521 / 10000000000000000,
    56525570052749268 / 10000000000000000, 369062258400097 / 10000000000000000]

def radius : ℚ := 1 / 100000000

def thirdReal : ℚ := -91718407877234 / 100000000000000

def firstImag (t : Bool) : ℚ :=
  if t then 6243703462144806 / 1000000000000000 else 42147439739217765 / 10000000000000000

def weightsInt : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2902139270, 2431772617, 1507382343, 1548993638, -1711710885, -2210656413],
    ![-1843087721, 480066534, 425085118, 669099421, -4518264360, -2773675594],
    ![1463942896, -1797935684, 1596921481, 4390413869, 5254839113, 22965674195],
    ![-9125247335, -135096593, 1365135024, -17019520103, -15988094118, -16515151142],
    ![3596761388, -1610456235, 3840668216, 5744872118, 1778080833, 2824203709],
    ![-65248650, -59087636, 118908862, 65851837, 328037908, 86673986]]

def weight (i j : Fin 6) : ℚ := (weightsInt i j : ℚ) / 10000000000000000

-- A complex expression with real polynomial coordinates.
abbrev ComplexExpr := Expr × Expr

def ComplexExpr.eval (x : Fin 6 → ℝ) (z : ComplexExpr) : ℂ :=
  ⟨z.1.eval x, z.2.eval x⟩

def ComplexExpr.mul (a b : ComplexExpr) : ComplexExpr :=
  (.add (.mul a.1 b.1) (.neg (.mul a.2 b.2)), .add (.mul a.1 b.2) (.mul a.2 b.1))

def ComplexExpr.sub (a b : ComplexExpr) : ComplexExpr :=
  (.add a.1 (.neg b.1), .add a.2 (.neg b.2))

theorem ComplexExpr.eval_mul (x : Fin 6 → ℝ) (a b : ComplexExpr) :
    (a.mul b).eval x = a.eval x * b.eval x := rfl

theorem ComplexExpr.eval_sub (x : Fin 6 → ℝ) (a b : ComplexExpr) :
    (a.sub b).eval x = a.eval x - b.eval x := by
  apply Complex.ext <;> simp [ComplexExpr.sub, ComplexExpr.eval, Expr.eval, sub_eq_add_neg]

def pole (t : Bool) : Fin 6 → ComplexExpr :=
  let a := Expr.constant (-1)
  let b := Expr.coord 0
  let c := Expr.constant thirdReal
  let u := Expr.constant (firstImag t)
  let v := Expr.coord (if t then 3 else 1)
  let w := Expr.coord (if t then 4 else 2)
  ![(a, u), (a, .neg u), (b, v), (b, .neg v), (c, w), (c, .neg w)]

def poles (t : Bool) (x : Fin 6 → ℝ) (i : Fin 6) : ℂ := (pole t i).eval x

def factor (t : Bool) (i j : Fin 6) : ComplexExpr :=
  if i = j then (.constant 1, .constant 0)
  else ((pole t j).mul (pole t j)).sub ((pole t i).mul (pole t i))

def coeff (t : Bool) (i : Fin 6) : ComplexExpr :=
  let f := factor t i
  (pole t i).mul ((f 0).mul ((f 1).mul ((f 2).mul ((f 3).mul ((f 4).mul (f 5))))))

theorem inverseCoefficient_explicit (s : Fin 6 → ℂ) (i : Fin 6) :
    inverseCoefficient s i =
      s i * (∏ j : Fin 6, if i = j then 1 else s j ^ 2 - s i ^ 2) := by
  unfold inverseCoefficient
  congr 1
  let f := fun j : Fin 6 => if i = j then (1 : ℂ) else s j ^ 2 - s i ^ 2
  change _ = ∏ j, f j
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i)]
  simp only [f, if_pos rfl, mul_one]
  exact Finset.prod_congr rfl fun j hj => by
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]

theorem coeff_eval (t : Bool) (x : Fin 6 → ℝ) (i : Fin 6) :
    (coeff t i).eval x = inverseCoefficient (poles t x) i := by
  have h (j : Fin 6) : (factor t i j).eval x =
      if i = j then 1 else (poles t x j) ^ 2 - (poles t x i) ^ 2 := by
    by_cases hij : i = j
    · simp only [factor, hij, if_pos rfl]
      apply Complex.ext <;> norm_num [ComplexExpr.eval, Expr.eval]
    · simp only [factor, if_neg hij, ComplexExpr.eval_sub, ComplexExpr.eval_mul, pow_two, poles]
  rw [inverseCoefficient_explicit]
  simp [coeff, ComplexExpr.eval_mul, h, Fin.prod_univ_succ, poles]

def residual (i : Fin 6) : Expr :=
  let k : Fin 6 := ⟨(i.val / 2) * 2, by omega⟩
  let s := coeff false k
  let t := coeff true k
  if i.val % 2 = 0 then .add s.1 (.neg (.mul (.coord 5) t.1))
  else .add s.2 (.neg (.mul (.coord 5) t.2))

def correction (i : Fin 6) : Expr :=
  let term := fun j => Expr.mul (.constant (weight i j)) (residual j)
  .add (term 0) (.add (term 1) (.add (term 2) (.add (term 3) (.add (term 4) (term 5)))))

def newton (i : Fin 6) : Expr := .add (.coord i) (.neg (correction i))

def stepMap (x : Fin 6 → ℝ) (i : Fin 6) : ℝ := (newton i).eval x

theorem stepMap_eq (x : Fin 6 → ℝ) (i : Fin 6) :
    stepMap x i = x i - ∑ j, (weight i j : ℝ) * (residual j).eval x := by
  simp [stepMap, newton, correction, Expr.eval, sub_eq_add_neg, Fin.sum_univ_succ, add_assoc]

end PartialFractionCollision

namespace PartialFractionCollision

def centerReal (i : Fin 6) : ℝ := center i

def box : Set (Fin 6 → ℝ) := Metric.closedBall centerReal (radius : ℝ)

theorem radius_nonneg : (0 : ℝ) ≤ (radius : ℝ) := by norm_num [radius]

theorem mem_box_iff (x : Fin 6 → ℝ) :
    x ∈ box ↔ ∀ i, |x i - centerReal i| ≤ (radius : ℝ) := by
  simp only [box, Metric.mem_closedBall, dist_pi_le_iff radius_nonneg, Real.dist_eq]

theorem center_mem : centerReal ∈ box := by
  rw [mem_box_iff]
  intro i
  simpa using radius_nonneg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem slope_certificate : ∀ i j : Fin 6,
    let a := (newton i).secantBound center radius j
    |a.midpoint| + a.radius ≤ 1 / 12 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem center_certificate : ∀ i : Fin 6,
    let a := (correction i).bound center 0
    |a.midpoint| + a.radius ≤ radius / 2 := by
  decide +kernel

theorem stepMap_contracts {x y : Fin 6 → ℝ} (hx : x ∈ box) (hy : y ∈ box) :
    dist (stepMap x) (stepMap y) ≤ (1 / 2 : ℝ) * dist x y := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * dist x y := by positivity
  rw [dist_pi_le_iff hnonneg]
  intro i
  have hj (j : Fin 6) : |(newton i).secant x y j| ≤ (1 / 12 : ℝ) := by
    have h := Enclosure.abs_le
      ((newton i).secant_sound center radius x y ((mem_box_iff x).1 hx)
        ((mem_box_iff y).1 hy) j) (slope_certificate i j)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hd := (dist_pi_le_iff (dist_nonneg (x := x) (y := y))).1
    (le_refl (dist x y))
  simp only [Real.dist_eq, stepMap, Expr.secant_identity x y (newton i)]
  calc
    |∑ j, (newton i).secant x y j * (x j - y j)| ≤
        ∑ j, |(newton i).secant x y j * (x j - y j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 6, (1 / 12 : ℝ) * dist x y :=
      Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hj j) (by simpa only [Real.dist_eq] using hd j)
          (abs_nonneg _) (by norm_num)
    _ = (1 / 2 : ℝ) * dist x y := by simp [Fin.sum_univ_succ] <;> ring

theorem stepMap_center : dist (stepMap centerReal) centerReal ≤ (radius : ℝ) / 2 := by
  rw [dist_pi_le_iff (div_nonneg radius_nonneg (by norm_num : (0 : ℝ) ≤ 2))]
  intro i
  have hc (j : Fin 6) : |centerReal j - (center j : ℝ)| ≤ ((0 : ℚ) : ℝ) := by
    simp [centerReal]
  have h := Enclosure.abs_le ((correction i).bound_sound center 0 centerReal hc)
    (center_certificate i)
  simpa [Real.dist_eq, stepMap, newton, Expr.eval, abs_neg] using h

theorem stepMap_self : Set.MapsTo stepMap box box := by
  intro x hx
  change dist (stepMap x) centerReal ≤ (radius : ℝ)
  calc
    dist (stepMap x) centerReal ≤
        dist (stepMap x) (stepMap centerReal) + dist (stepMap centerReal) centerReal :=
      dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) * dist x centerReal + (radius : ℝ) / 2 :=
      add_le_add (stepMap_contracts hx center_mem) stepMap_center
    _ ≤ (radius : ℝ) := by
      have hx' : dist x centerReal ≤ (radius : ℝ) := hx
      linarith

theorem exists_collision_point : ∃ x ∈ box, stepMap x = x := by
  have hl : LipschitzOnWith (1 / 2 : ℝ≥0) stepMap box := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa using stepMap_contracts hx hy
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (stepMap_self.restrict stepMap box box) :=
    ⟨by norm_num, fun a b => hl a.property b.property⟩
  obtain ⟨x, hx, hfix, _⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete stepMap_self center_mem (edist_ne_top _ _)
  exact ⟨x, hx, hfix⟩

end PartialFractionCollision

namespace PartialFractionCollision

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem weights_det_ne : weightsInt.det ≠ 0 := by
  decide +kernel

theorem residual_vanishes (x : Fin 6 → ℝ) (hx : stepMap x = x) (j : Fin 6) :
    (residual j).eval x = 0 := by
  let m : Matrix (Fin 6) (Fin 6) ℝ := (Int.castRingHom ℝ).mapMatrix weightsInt
  have hm : m.det ≠ 0 := by
    unfold m
    rw [← RingHom.map_det]
    simpa using weights_det_ne
  let f : Fin 6 → ℝ := fun i => (residual i).eval x
  have h : m.mulVec f = m.mulVec 0 := by
    funext i
    have hi := congrFun hx i
    rw [stepMap_eq] at hi
    have hsum : (∑ j, (weight i j : ℝ) * (residual j).eval x) = 0 := by linarith
    have hw (k : Fin 6) : (weight i k : ℝ) =
        (weightsInt i k : ℝ) / 10000000000000000 := by
      unfold weight
      push_cast
      rfl
    have hs : (∑ j, (weightsInt i j : ℝ) * (residual j).eval x) *
        (10000000000000000 : ℝ)⁻¹ = 0 := by
      rw [Finset.sum_mul]
      rw [show (∑ k, (weightsInt i k : ℝ) * (residual k).eval x *
          (10000000000000000 : ℝ)⁻¹) =
          (∑ k, (weight i k : ℝ) * (residual k).eval x) by
        apply Finset.sum_congr rfl
        intro k _
        rw [hw]
        ring]
      exact hsum
    have hzero := (mul_eq_zero.mp hs).resolve_right (by norm_num)
    simpa [m, f, Matrix.mulVec, dotProduct] using hzero
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hm h) j

theorem point_bounds (x : Fin 6 → ℝ) (hx : x ∈ box) :
    x 0 < -1 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 := by
  have h (i : Fin 6) := abs_le.mp ((mem_box_iff x).1 hx i)
  have h0 := (h 0).2
  have h1 := (h 1).1
  have h2 := (h 2).1
  have h3 := (h 3).1
  have h4 := (h 4).1
  have h5 := (h 5).1
  change -(radius : ℝ) ≤ x 2 - ((16808752223528074 / 10000000000000000 : ℚ) : ℝ) at h2
  change -(radius : ℝ) ≤ x 3 - ((18684527879175521 / 10000000000000000 : ℚ) : ℝ) at h3
  change -(radius : ℝ) ≤ x 4 - ((56525570052749268 / 10000000000000000 : ℚ) : ℝ) at h4
  change -(radius : ℝ) ≤ x 5 - ((369062258400097 / 10000000000000000 : ℚ) : ℝ) at h5
  norm_num [centerReal, center, radius] at h0 h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem poles_pair (x : Fin 6 → ℝ) (t : Bool)
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hx3 : 0 < x 3) (hx4 : 0 < x 4)
    (i j : Fin 6) (he : i.val % 2 = 0) (hj : j.val = i.val + 1) :
    0 < (poles t x i).im ∧ poles t x j = star (poles t x i) := by
  fin_cases i <;> fin_cases j <;> (try norm_num at he) <;> (try norm_num at hj) <;>
    cases t <;> norm_num [poles, pole, ComplexExpr.eval, Expr.eval, firstImag, Complex.star_def,
      Complex.ext_iff, hx1, hx2, hx3, hx4]

theorem poles_admissible (x : Fin 6 → ℝ) (hx : x ∈ box) (t : Bool) :
    Admissible 3 (poles t x) := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4, _⟩ := point_bounds x hx
  have hthird : -1 < (thirdReal : ℝ) ∧ (thirdReal : ℝ) < 0 := by norm_num [thirdReal]
  have hx0' : x 0 < (thirdReal : ℝ) := hx0.trans hthird.1
  have hx0'' : x 0 < 0 := hx0.trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [poles, pole, ComplexExpr.eval, Expr.eval, hx0'', hthird.2]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [poles, pole, ComplexExpr.eval, Expr.eval, realPartBlock,
        ne_of_lt hx0, ne_of_gt hx0, ne_of_lt hx0', ne_of_gt hx0',
        ne_of_lt hthird.1, ne_of_gt hthird.1]
  · intro i hi
    omega
  · intro i j _ he hj
    exact poles_pair x t hx1 hx2 hx3 hx4 i j he hj
theorem pole_real_eq (x : Fin 6 → ℝ) (i : Fin 6) :
    (poles false x i).re = (poles true x i).re := by fin_cases i <;> rfl

theorem pole_distinct (x : Fin 6 → ℝ) : poles false x ≠ poles true x := by
  intro h
  have hi := congrArg Complex.im (congrFun h 0)
  change (firstImag false : ℝ) = (firstImag true : ℝ) at hi
  norm_num [firstImag] at hi

theorem even_coefficient_eq (x : Fin 6 → ℝ) (hx : stepMap x = x) (i : Fin 3) :
    inverseCoefficient (poles false x) ⟨i.val * 2, by omega⟩ =
      (x 5 : ℂ) * inverseCoefficient (poles true x) ⟨i.val * 2, by omega⟩ := by
  let r : Fin 6 := ⟨i.val * 2, by omega⟩
  let j : Fin 6 := ⟨i.val * 2 + 1, by omega⟩
  have hr : (r.val / 2) * 2 = r.val := by dsimp [r]; omega
  have hj : (j.val / 2) * 2 = r.val := by dsimp [j, r]; omega
  have hr' : r.val % 2 = 0 := by dsimp [r]; omega
  have hj' : j.val % 2 ≠ 0 := by dsimp [j]; omega
  have er : (⟨(r.val / 2) * 2, by omega⟩ : Fin 6) = r := Fin.ext hr
  have ej : (⟨(j.val / 2) * 2, by omega⟩ : Fin 6) = r := Fin.ext hj
  have hre := residual_vanishes x hx r
  have him := residual_vanishes x hx j
  simp only [residual, hr', hj', if_true, if_false, er, ej, Expr.eval] at hre him
  have hcoeff : (coeff false r).eval x = (x 5 : ℂ) * (coeff true r).eval x := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ComplexExpr.eval]
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hre)
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, ComplexExpr.eval]
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using him)
  simpa only [coeff_eval] using hcoeff

end PartialFractionCollision

namespace PartialFractionCollision

def flipPair : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 3, 2, 5, 4]
  invFun := ![1, 0, 3, 2, 5, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem pole_conj (t : Bool) (x : Fin 6 → ℝ) (i : Fin 6) :
    starRingEnd ℂ (poles t x i) = poles t x (flipPair i) := by
  fin_cases i <;> apply Complex.ext <;>
    simp [poles, flipPair, pole, ComplexExpr.eval, Expr.eval]

theorem coefficient_conj (t : Bool) (x : Fin 6 → ℝ) (i : Fin 6) :
    starRingEnd ℂ (inverseCoefficient (poles t x) i) =
      inverseCoefficient (poles t x) (flipPair i) := by
  simp only [inverseCoefficient_explicit, map_mul, map_prod, pole_conj]
  congr 1
  apply Fintype.prod_equiv flipPair
  intro j
  by_cases h : i = j
  · subst j
    simp
  · have hij : flipPair i ≠ flipPair j := fun hj => h (flipPair.injective hj)
    simp [h, hij, pole_conj]

theorem coefficients_proportional (x : Fin 6 → ℝ) (hx : stepMap x = x) (i : Fin 6) :
    inverseCoefficient (poles false x) i =
      (x 5 : ℂ) * inverseCoefficient (poles true x) i := by
  have c0 := even_coefficient_eq x hx 0
  have c2 := even_coefficient_eq x hx 1
  have c4 := even_coefficient_eq x hx 2
  change inverseCoefficient (poles false x) 0 = _ at c0
  change inverseCoefficient (poles false x) 2 = _ at c2
  change inverseCoefficient (poles false x) 4 = _ at c4
  have conjugate {j : Fin 6} (h : inverseCoefficient (poles false x) j =
      (x 5 : ℂ) * inverseCoefficient (poles true x) j) :
      inverseCoefficient (poles false x) (flipPair j) =
        (x 5 : ℂ) * inverseCoefficient (poles true x) (flipPair j) := by
    simpa [map_mul, coefficient_conj] using congrArg (starRingEnd ℂ) h
  fin_cases i
  · exact c0
  · exact conjugate c0
  · exact c2
  · exact conjugate c2
  · exact c4
  · exact conjugate c4

end PartialFractionCollision

open PartialFractionCollision in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178616.main) := by
  intro h
  obtain ⟨x, hx, hfix⟩ := exists_collision_point
  have hσ : x 5 ≠ 0 := ne_of_gt (point_bounds x hx).2.2.2.2.2
  exact h 6 3 (by decide) (by decide) (poles false x) (poles true x)
    (poles_admissible x hx false) (poles_admissible x hx true)
    (pole_real_eq x) (pole_distinct x) ⟨x 5, hσ, coefficients_proportional x hfix⟩



