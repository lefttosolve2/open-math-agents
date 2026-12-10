import OMAStatements.S_mo_275852

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/37962a97cef7fa3fdce9d231af3486aebd2bb08e/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.lean#L28-L1357 (via LTS Wiki)
namespace Iut.Torsion.Ident

variable {F : Type*} [Field F] [NeZero (2 : F)]

theorem four_ne_zero' : (4 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (4 : F) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h h

theorem eight_ne_zero' : (8 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero (mul_ne_zero h h) h

theorem c32_ne_zero' : (32 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (32 : F) = 2 ^ 5 := by norm_num
  rw [this]; exact pow_ne_zero _ h

theorem c128_ne_zero' : (128 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (128 : F) = 2 ^ 7 := by norm_num
  rw [this]; exact pow_ne_zero _ h

def Ψ₃v (a₂ a₄ a₆ t : F) : F :=
  3 * t ^ 4 + 4 * a₂ * t ^ 3 + 6 * a₄ * t ^ 2 + 12 * a₆ * t + (4 * a₂ * a₆ - a₄ ^ 2)

def preΨ₄v (a₂ a₄ a₆ t : F) : F :=
  2 * t ^ 6 + 4 * a₂ * t ^ 5 + 10 * a₄ * t ^ 4 + 40 * a₆ * t ^ 3 +
    10 * (4 * a₂ * a₆ - a₄ ^ 2) * t ^ 2 + (4 * a₂ * (4 * a₂ * a₆ - a₄ ^ 2) - 8 * a₄ * a₆) * t +
    (2 * a₄ * (4 * a₂ * a₆ - a₄ ^ 2) - 16 * a₆ ^ 2)

def sumv (a₂ a₄ a₆ X x : F) : F :=
  2 * (X + x) * (X * x) + 4 * a₂ * (X * x) + 2 * a₄ * (X + x) + 4 * a₆

section

variable {a₂ a₄ a₆ X Y x y lp lm mu : F}
  (hQ : Y ^ 2 = X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) (hP : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
  (hX : X ≠ x) (hp : lp * (X - x) = Y - y) (hm : lm * (X - x) = Y + y)
  (hmu : mu * (2 * Y) = 3 * X ^ 2 + 2 * a₂ * X + a₄)

omit [NeZero (2 : F)] in
include hX hp hm in

theorem chord_diff :
    ((lm ^ 2 - a₂ - X - x) - (lp ^ 2 - a₂ - X - x)) * (X - x) ^ 2 = 4 * Y * y := by
  have h : (X - x) ^ 4 * ((((lm ^ 2 - a₂ - X - x) - (lp ^ 2 - a₂ - X - x)) * (X - x) ^ 2) -
      4 * Y * y) = 0 := by
    linear_combination (-X^5*lp - X^4*Y + 5*X^4*lp*x + X^4*y + 4*X^3*Y*x - 10*X^3*lp*x^2 -
      4*X^3*x*y - 6*X^2*Y*x^2 +
      10*X^2*lp*x^3 + 6*X^2*x^2*y + 4*X*Y*x^3 - 5*X*lp*x^4 - 4*X*x^3*y - Y*x^4 + lp*x^5 + x^4*y) *
      hp + (X^5*lm + X^4*Y - 5*X^4*lm*x + X^4*y - 4*X^3*Y*x + 10*X^3*lm*x^2 - 4*X^3*x*y +
      6*X^2*Y*x^2 - 10*X^2*lm*x^3 + 6*X^2*x^2*y - 4*X*Y*x^3 + 5*X*lm*x^4 - 4*X*x^3*y + Y*x^4 -
      lm*x^5 + x^4*y) * hm
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (pow_ne_zero _ (sub_ne_zero.mpr hX))
  · exact sub_eq_zero.mp h

omit [NeZero (2 : F)] in
include hQ hP hX hp hm in

theorem chord_sum :
    ((lp ^ 2 - a₂ - X - x) + (lm ^ 2 - a₂ - X - x)) * (X - x) ^ 2 = sumv a₂ a₄ a₆ X x := by
  have h : (X - x) ^ 4 * ((((lp ^ 2 - a₂ - X - x) + (lm ^ 2 - a₂ - X - x)) * (X - x) ^ 2) -
      sumv a₂ a₄ a₆ X x) = 0 := by
    unfold sumv
    linear_combination (X^5*lp + X^4*Y - 5*X^4*lp*x - X^4*y - 4*X^3*Y*x + 10*X^3*lp*x^2 +
      4*X^3*x*y + 6*X^2*Y*x^2 -
      10*X^2*lp*x^3 - 6*X^2*x^2*y - 4*X*Y*x^3 + 5*X*lp*x^4 + 4*X*x^3*y + Y*x^4 - lp*x^5 - x^4*y) *
      hp + (X^5*lm + X^4*Y - 5*X^4*lm*x + X^4*y - 4*X^3*Y*x + 10*X^3*lm*x^2 - 4*X^3*x*y +
      6*X^2*Y*x^2 - 10*X^2*lm*x^3 + 6*X^2*x^2*y - 4*X*Y*x^3 + 5*X*lm*x^4 - 4*X*x^3*y + Y*x^4 -
      lm*x^5 + x^4*y) * hm + (2*X^4 - 8*X^3*x + 12*X^2*x^2 - 8*X*x^3 + 2*x^4) * hQ + (2*X^4 -
      8*X^3*x + 12*X^2*x^2 - 8*X*x^3 + 2*x^4) * hP
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (pow_ne_zero _ (sub_ne_zero.mpr hX))
  · exact sub_eq_zero.mp h

include hQ hmu in

theorem double_X (hY : Y ≠ 0) :
    (mu ^ 2 - a₂ - 2 * X) * (4 * Y ^ 2) = X * (4 * Y ^ 2) - Ψ₃v a₂ a₄ a₆ X := by
  have h : 4 * Y ^ 2 *
      ((mu ^ 2 - a₂ - 2 * X) * (4 * Y ^ 2) - (X * (4 * Y ^ 2) - Ψ₃v a₂ a₄ a₆ X)) = 0 := by
    unfold Ψ₃v
    linear_combination (12*X^2*Y^2 + 8*X*Y^2*a₂ + 8*Y^3*mu + 4*Y^2*a₄) * hmu + (-48*X*Y^2 -
      16*Y^2*a₂) * hQ
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h four_ne_zero'
    · exact absurd h (pow_ne_zero _ hY)
  · exact sub_eq_zero.mp h

include hQ hmu in

theorem double_Y (hY : Y ≠ 0) :
    2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (8 * Y ^ 3) = preΨ₄v a₂ a₄ a₆ X := by
  have h : 8 * Y ^ 3 *
      (2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (8 * Y ^ 3) - preΨ₄v a₂ a₄ a₆ X) = 0 := by
    unfold preΨ₄v
    linear_combination (-144*X^4*Y^3 - 192*X^3*Y^3*a₂ - 96*X^2*Y^4*mu - 64*X^2*Y^3*a₂^2 -
      96*X^2*Y^3*a₄ + 192*X*Y^5 -
      64*X*Y^4*a₂*mu - 64*X*Y^3*a₂*a₄ + 64*Y^5*a₂ - 64*Y^5*mu^2 - 32*Y^4*a₄*mu - 16*Y^3*a₄^2) * hmu
      + (448*X^3*Y^3 + 448*X^2*Y^3*a₂ + 128*X*Y^3*a₂^2 + 64*X*Y^3*a₄ - 128*Y^5 + 64*Y^3*a₂*a₄ -
      128*Y^3*a₆) * hQ
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h eight_ne_zero'
    · exact absurd h (pow_ne_zero _ hY)
  · exact sub_eq_zero.mp h

include hQ hP hX hp hm hmu in

theorem double_X_sub (hY : Y ≠ 0) :
    (x - (mu ^ 2 - a₂ - 2 * X)) * (4 * Y ^ 2) =
      (x - X) ^ 2 * (X - (lp ^ 2 - a₂ - X - x)) * ((lm ^ 2 - a₂ - X - x) - X) := by
  have h : 4 * Y ^ 2 * (X - x) ^ 4 * ((x - (mu ^ 2 - a₂ - 2 * X)) * (4 * Y ^ 2) -
      (x - X) ^ 2 * (X - (lp ^ 2 - a₂ - X - x)) * ((lm ^ 2 - a₂ - X - x) - X)) = 0 := by
    linear_combination (-12*X^6*Y^2 - 8*X^5*Y^2*a₂ + 48*X^5*Y^2*x - 8*X^4*Y^3*mu + 32*X^4*Y^2*a₂*x
      - 4*X^4*Y^2*a₄ -
      72*X^4*Y^2*x^2 + 32*X^3*Y^3*mu*x - 48*X^3*Y^2*a₂*x^2 + 16*X^3*Y^2*a₄*x + 48*X^3*Y^2*x^3 -
      48*X^2*Y^3*mu*x^2 + 32*X^2*Y^2*a₂*x^3 - 24*X^2*Y^2*a₄*x^2 - 12*X^2*Y^2*x^4 + 32*X*Y^3*mu*x^3 -
      8*X*Y^2*a₂*x^4 + 16*X*Y^2*a₄*x^3 - 8*Y^3*mu*x^4 - 4*Y^2*a₄*x^4) * hmu + (-8*X^6*Y^2*lp -
      8*X^5*Y^3 - 4*X^5*Y^2*a₂*lp + 4*X^5*Y^2*lm^2*lp + 36*X^5*Y^2*lp*x + 8*X^5*Y^2*y - 4*X^4*Y^3*a₂
      + 4*X^4*Y^3*lm^2 + 28*X^4*Y^3*x + 20*X^4*Y^2*a₂*lp*x + 4*X^4*Y^2*a₂*y - 20*X^4*Y^2*lm^2*lp*x -
      4*X^4*Y^2*lm^2*y - 60*X^4*Y^2*lp*x^2 - 28*X^4*Y^2*x*y + 16*X^3*Y^3*a₂*x - 16*X^3*Y^3*lm^2*x -
      32*X^3*Y^3*x^2 - 40*X^3*Y^2*a₂*lp*x^2 - 16*X^3*Y^2*a₂*x*y + 40*X^3*Y^2*lm^2*lp*x^2 +
      16*X^3*Y^2*lm^2*x*y + 40*X^3*Y^2*lp*x^3 + 32*X^3*Y^2*x^2*y - 24*X^2*Y^3*a₂*x^2 +
      24*X^2*Y^3*lm^2*x^2 + 8*X^2*Y^3*x^3 + 40*X^2*Y^2*a₂*lp*x^3 + 24*X^2*Y^2*a₂*x^2*y -
      40*X^2*Y^2*lm^2*lp*x^3 - 24*X^2*Y^2*lm^2*x^2*y - 8*X^2*Y^2*x^3*y + 16*X*Y^3*a₂*x^3 -
      16*X*Y^3*lm^2*x^3 + 8*X*Y^3*x^4 - 20*X*Y^2*a₂*lp*x^4 - 16*X*Y^2*a₂*x^3*y +
      20*X*Y^2*lm^2*lp*x^4 + 16*X*Y^2*lm^2*x^3*y - 12*X*Y^2*lp*x^5 - 8*X*Y^2*x^4*y - 4*Y^3*a₂*x^4 +
      4*Y^3*lm^2*x^4 - 4*Y^3*x^5 + 4*Y^2*a₂*lp*x^5 + 4*Y^2*a₂*x^4*y - 4*Y^2*lm^2*lp*x^5 -
      4*Y^2*lm^2*x^4*y + 4*Y^2*lp*x^6 + 4*Y^2*x^5*y) * hp + (-8*X^6*Y^2*lm - 8*X^5*Y^3 -
      4*X^5*Y^2*a₂*lm + 36*X^5*Y^2*lm*x - 8*X^5*Y^2*y - 4*X^4*Y^3*a₂ + 28*X^4*Y^3*x +
      20*X^4*Y^2*a₂*lm*x - 4*X^4*Y^2*a₂*y - 60*X^4*Y^2*lm*x^2 + 28*X^4*Y^2*x*y + 4*X^3*Y^4*lm +
      16*X^3*Y^3*a₂*x - 8*X^3*Y^3*lm*y - 32*X^3*Y^3*x^2 - 40*X^3*Y^2*a₂*lm*x^2 + 16*X^3*Y^2*a₂*x*y +
      40*X^3*Y^2*lm*x^3 + 4*X^3*Y^2*lm*y^2 - 32*X^3*Y^2*x^2*y + 4*X^2*Y^5 - 12*X^2*Y^4*lm*x -
      4*X^2*Y^4*y - 24*X^2*Y^3*a₂*x^2 + 24*X^2*Y^3*lm*x*y + 8*X^2*Y^3*x^3 - 4*X^2*Y^3*y^2 +
      40*X^2*Y^2*a₂*lm*x^3 - 24*X^2*Y^2*a₂*x^2*y - 12*X^2*Y^2*lm*x*y^2 + 8*X^2*Y^2*x^3*y +
      4*X^2*Y^2*y^3 - 8*X*Y^5*x + 12*X*Y^4*lm*x^2 + 8*X*Y^4*x*y + 16*X*Y^3*a₂*x^3 -
      24*X*Y^3*lm*x^2*y + 8*X*Y^3*x^4 + 8*X*Y^3*x*y^2 - 20*X*Y^2*a₂*lm*x^4 + 16*X*Y^2*a₂*x^3*y -
      12*X*Y^2*lm*x^5 + 12*X*Y^2*lm*x^2*y^2 + 8*X*Y^2*x^4*y - 8*X*Y^2*x*y^3 + 4*Y^5*x^2 -
      4*Y^4*lm*x^3 - 4*Y^4*x^2*y - 4*Y^3*a₂*x^4 + 8*Y^3*lm*x^3*y - 4*Y^3*x^5 - 4*Y^3*x^2*y^2 +
      4*Y^2*a₂*lm*x^5 - 4*Y^2*a₂*x^4*y + 4*Y^2*lm*x^6 - 4*Y^2*lm*x^3*y^2 - 4*Y^2*x^5*y +
      4*Y^2*x^2*y^3) * hm + (20*X^5*Y^2 + 24*X^5*a₂*x^2 + 24*X^5*a₄*x + 24*X^5*a₆ + 24*X^5*x^3 -
      24*X^5*y^2 + 12*X^4*Y^2*a₂ - 64*X^4*Y^2*x + 16*X^4*a₂^2*x^2 + 16*X^4*a₂*a₄*x + 16*X^4*a₂*a₆ -
      56*X^4*a₂*x^3 - 16*X^4*a₂*y^2 - 72*X^4*a₄*x^2 - 72*X^4*a₆*x - 72*X^4*x^4 + 72*X^4*x*y^2 -
      40*X^3*Y^2*a₂*x + 4*X^3*Y^2*a₄ + 68*X^3*Y^2*x^2 - 48*X^3*a₂^2*x^3 - 40*X^3*a₂*a₄*x^2 -
      48*X^3*a₂*a₆*x + 24*X^3*a₂*x^4 + 48*X^3*a₂*x*y^2 + 8*X^3*a₄^2*x + 8*X^3*a₄*a₆ + 80*X^3*a₄*x^3
      - 8*X^3*a₄*y^2 + 72*X^3*a₆*x^2 + 72*X^3*x^5 - 72*X^3*x^2*y^2 + 4*X^2*Y^4 + 52*X^2*Y^2*a₂*x^2 -
      8*X^2*Y^2*a₄*x + 4*X^2*Y^2*a₆ - 16*X^2*Y^2*x^3 - 8*X^2*Y^2*y^2 + 52*X^2*a₂^2*x^4 +
      32*X^2*a₂*a₄*x^3 + 56*X^2*a₂*a₆*x^2 + 32*X^2*a₂*x^5 - 56*X^2*a₂*x^2*y^2 - 20*X^2*a₄^2*x^2 -
      16*X^2*a₄*a₆*x - 40*X^2*a₄*x^4 + 16*X^2*a₄*x*y^2 + 4*X^2*a₆^2 - 16*X^2*a₆*x^3 - 8*X^2*a₆*y^2 -
      20*X^2*x^6 + 16*X^2*x^3*y^2 + 4*X^2*y^4 - 8*X*Y^4*x - 32*X*Y^2*a₂*x^3 + 4*X*Y^2*a₄*x^2 -
      8*X*Y^2*a₆*x - 16*X*Y^2*x^4 + 16*X*Y^2*x*y^2 - 24*X*a₂^2*x^5 - 8*X*a₂*a₄*x^4 - 32*X*a₂*a₆*x^3
      - 32*X*a₂*x^6 + 32*X*a₂*x^3*y^2 + 16*X*a₄^2*x^3 + 8*X*a₄*a₆*x^2 + 8*X*a₄*x^5 - 8*X*a₄*x^2*y^2
      - 8*X*a₆^2*x - 16*X*a₆*x^4 + 16*X*a₆*x*y^2 - 8*X*x^7 + 16*X*x^4*y^2 - 8*X*x*y^4 + 4*Y^4*x^2 +
      8*Y^2*a₂*x^4 + 4*Y^2*a₆*x^2 + 8*Y^2*x^5 - 8*Y^2*x^2*y^2 + 4*a₂^2*x^6 + 8*a₂*a₆*x^4 + 8*a₂*x^7
      - 8*a₂*x^4*y^2 - 4*a₄^2*x^4 + 4*a₆^2*x^2 + 8*a₆*x^5 - 8*a₆*x^2*y^2 + 4*x^8 - 8*x^5*y^2 +
      4*x^2*y^4) * hQ + (-24*X^8 - 40*X^7*a₂ + 72*X^7*x - 16*X^6*a₂^2 + 120*X^6*a₂*x - 32*X^6*a₄ -
      72*X^6*x^2 + 48*X^5*a₂^2*x - 24*X^5*a₂*a₄ - 124*X^5*a₂*x^2 + 92*X^5*a₄*x - 28*X^5*a₆ +
      20*X^5*x^3 + 4*X^5*y^2 - 52*X^4*a₂^2*x^2 + 68*X^4*a₂*a₄*x - 20*X^4*a₂*a₆ + 44*X^4*a₂*x^3 +
      4*X^4*a₂*y^2 - 8*X^4*a₄^2 - 88*X^4*a₄*x^2 + 80*X^4*a₆*x + 8*X^4*x^4 - 8*X^4*x*y^2 +
      24*X^3*a₂^2*x^3 - 68*X^3*a₂*a₄*x^2 + 56*X^3*a₂*a₆*x + 4*X^3*a₂*x^4 - 8*X^3*a₂*x*y^2 +
      20*X^3*a₄^2*x - 12*X^3*a₄*a₆ + 24*X^3*a₄*x^3 + 4*X^3*a₄*y^2 - 76*X^3*a₆*x^2 - 4*X^3*x^5 +
      4*X^3*x^2*y^2 - 4*X^2*a₂^2*x^4 + 28*X^2*a₂*a₄*x^3 - 56*X^2*a₂*a₆*x^2 - 4*X^2*a₂*x^5 +
      4*X^2*a₂*x^2*y^2 - 16*X^2*a₄^2*x^2 + 28*X^2*a₄*a₆*x + 8*X^2*a₄*x^4 - 8*X^2*a₄*x*y^2 -
      4*X^2*a₆^2 + 20*X^2*a₆*x^3 + 4*X^2*a₆*y^2 - 4*X*a₂*a₄*x^4 + 24*X*a₂*a₆*x^3 + 4*X*a₄^2*x^3 -
      20*X*a₄*a₆*x^2 - 4*X*a₄*x^5 + 4*X*a₄*x^2*y^2 + 8*X*a₆^2*x + 8*X*a₆*x^4 - 8*X*a₆*x*y^2 -
      4*a₂*a₆*x^4 + 4*a₄*a₆*x^3 - 4*a₆^2*x^2 - 4*a₆*x^5 + 4*a₆*x^2*y^2) * hP
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h four_ne_zero'
      · exact absurd h (pow_ne_zero _ hY)
    · exact absurd h (pow_ne_zero _ (sub_ne_zero.mpr hX))
  · exact sub_eq_zero.mp h

include hQ hP hX hp hm hmu in

theorem double_Y_mul (hY : Y ≠ 0) :
    2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (2 * Y) ^ 3 * (2 * y) =
      (x - X) ^ 4 * (((lm ^ 2 - a₂ - X - x) - X) ^ 2 * (2 * (-(lp * ((lp ^ 2 - a₂ - X - x) - X) +
        Y))) - (X - (lp ^ 2 - a₂ - X - x)) ^ 2 * (2 * (-(lm * ((lm ^ 2 - a₂ - X - x) - X) + Y)))) :=
        by
  have hD := chord_diff (a₂ := a₂) hX hp hm
  have hS := chord_sum hQ hP hX hp hm
  have hI2 := double_X hQ hmu hY
  have hI3 := double_Y hQ hmu hY
  have hI5 := double_X_sub hQ hP hX hp hm hmu hY
  have hL : (lp * ((lm ^ 2 - a₂ - X - x) - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) * (X - x) = Y *
    (((lm ^ 2 - a₂ - X - x) - X) + (X - (lp ^ 2 - a₂ - X - x))) - y * (((lm ^ 2 - a₂ - X - x) - X) -
    (X - (lp ^ 2 - a₂ - X - x))) := by
    linear_combination ((lm ^ 2 - a₂ - X - x) - X) * hp + (X - (lp ^ 2 - a₂ - X - x)) * hm
  have hA : (x - (mu ^ 2 - a₂ - 2 * X)) * (4 * Y ^ 2) = (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) *
    (x - X) + Ψ₃v a₂ a₄ a₆ X) := by
    linear_combination (-1 : F) * hI2 + 4 * (x - X) * hQ
  have hYpm : ((lm ^ 2 - a₂ - X - x) - X) ^ 2 * (2 * (-(lp * ((lp ^ 2 - a₂ - X - x) - X) + Y))) -
    (X - (lp ^ 2 - a₂ - X - x)) ^ 2 * (2 * (-(lm * ((lm ^ 2 - a₂ - X - x) - X) + Y))) =
      2 * ((lm ^ 2 - a₂ - X - x) - X) * (X - (lp ^ 2 - a₂ - X - x)) * (lp * ((lm ^ 2 - a₂ - X - x)
        - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) - 2 * Y * (((lm ^ 2 - a₂ - X - x) - X) ^ 2 - (X -
        (lp ^ 2 - a₂ - X - x)) ^ 2) := by ring
  have key : (X - x) * preΨ₄v a₂ a₄ a₆ X =
      (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂ a₄ a₆ X) * (4 * (X ^ 3 + a₂ * X ^
        2 + a₄ * X + a₆) - (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2)) - 4 * (X ^ 3 + a₂ * X ^ 2 + a₄
        * X + a₆) * (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2) * (X - x) := by
    unfold preΨ₄v Ψ₃v sumv; ring
  have h : (X - x) * (2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (2 * Y) ^ 3 * (2 * y) -
      (x - X) ^ 4 * (((lm ^ 2 - a₂ - X - x) - X) ^ 2 * (2 * (-(lp * ((lp ^ 2 - a₂ - X - x) - X) +
        Y))) - (X - (lp ^ 2 - a₂ - X - x)) ^ 2 * (2 * (-(lm * ((lm ^ 2 - a₂ - X - x) - X) + Y))))) =
        0 := by
    linear_combination 2 * y * (X - x) * hI3 - 2 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x -
      X) + Ψ₃v a₂ a₄ a₆ X) * Y * hD + 2 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂
      a₄ a₆ X) * y * hS
      - 8 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂ a₄ a₆ X) * y * hQ + 2 * (X
        - x) ^ 3 * (lp * ((lm ^ 2 - a₂ - X - x) - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) * hI5 - 2 *
        (X - x) ^ 3 * (lp * ((lm ^ 2 - a₂ - X - x) - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) * hA
      - 2 * (X - x) ^ 2 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂ a₄ a₆ X) * hL
        + 2 * Y * (X - x) * (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2) * hD
      + 2 * Y * (X - x) ^ 3 * (((lm ^ 2 - a₂ - X - x) - X) + (X - (lp ^ 2 - a₂ - X - x))) * hS + 8
        * y * (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2) * (X - x) * hQ - (X - x) ^ 5 * hYpm
      + 2 * y * key
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (sub_ne_zero.mpr hX)
  · exact sub_eq_zero.mp h

end

section

variable {a₂ a₄ a₆ X Y x y lam nu : F}
  (hQ : Y ^ 2 = X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) (hP : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
  (hX : X ≠ x) (hl : lam * (X - x) = Y - y) (hn : nu * (x - X) = y + Y)

include hQ hP hl hn in

theorem odd_Y :
    2 * (-(lam * ((lam ^ 2 - a₂ - X - x) - X) + Y)) * (X - x) ^ 3 *
        (2 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y))) =
      (x - X) * (4 * Y ^ 2 * ((nu ^ 2 - a₂ - x - X) - x) ^ 2 -
          4 * y ^ 2 * ((nu ^ 2 - a₂ - x - X) - X) ^ 2) +
        16 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y)) * Y * y * (Y - y) := by
  have h2Y : Y * 2 = (lam - nu) * (X - x) := by linear_combination (-1 : F) * hl - hn
  have h2y : y * 2 = -(lam + nu) * (X - x) := by linear_combination hl - hn
  have hg1 : (lam - nu) ^ 2 * (X - x) ^ 2 = 4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) := by
    linear_combination 4 * hQ - (2 * Y + (lam - nu) * (X - x)) * h2Y
  have hg2 : (lam + nu) ^ 2 * (X - x) ^ 2 = 4 * (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) := by
    linear_combination 4 * hP - (2 * y - (lam + nu) * (X - x)) * h2y
  have h : (32 : F) * (2 * (-(lam * ((lam ^ 2 - a₂ - X - x) - X) + Y)) * (X - x) ^ 3 *
        (2 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y))) -
      ((x - X) * (4 * Y ^ 2 * ((nu ^ 2 - a₂ - x - X) - x) ^ 2 -
          4 * y ^ 2 * ((nu ^ 2 - a₂ - x - X) - X) ^ 2) +
        16 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y)) * Y * y * (Y - y))) = 0 := by
    linear_combination (32*X^4*lam - 96*X^4*nu + 64*X^3*Y + 64*X^3*a₂*lam - 128*X^3*a₂*nu -
      64*X^3*lam*nu^2 +
      64*X^3*lam*x + 128*X^3*nu^3 + 64*X^3*y + 128*X^2*Y*a₂ - 128*X^2*Y*nu^2 + 192*X^2*Y*x +
      32*X^2*a₂^2*lam - 32*X^2*a₂^2*nu - 64*X^2*a₂*lam*nu^2 + 64*X^2*a₂*nu^3 + 192*X^2*a₂*nu*x +
      32*X^2*lam*nu^4 - 128*X^2*lam*nu*y - 96*X^2*lam*x^2 - 32*X^2*nu^5 - 192*X^2*nu^3*x +
      128*X^2*nu^2*y + 288*X^2*nu*x^2 - 192*X^2*x*y + 64*X*Y*a₂^2 - 128*X*Y*a₂*nu^2 + 128*X*Y*a₂*x +
      64*X*Y*nu^4 - 128*X*Y*nu^2*x - 256*X*Y*nu*y - 64*X*a₂^2*lam*x + 64*X*a₂^2*nu*x +
      128*X*a₂*lam*nu^2*x - 128*X*a₂*lam*nu*y - 192*X*a₂*lam*x^2 - 128*X*a₂*nu^3*x + 128*X*a₂*nu^2*y
      - 64*X*lam*nu^4*x + 128*X*lam*nu^3*y + 192*X*lam*nu^2*x^2 - 128*X*lam*nu*x*y - 128*X*lam*x^3 +
      128*X*lam*y^2 + 64*X*nu^5*x - 128*X*nu^4*y + 128*X*nu^2*x*y - 192*X*nu*x^3 + 128*X*nu*y^2 +
      192*X*x^2*y - 64*Y*a₂^2*x + 128*Y*a₂*nu^2*x - 256*Y*a₂*nu*y - 256*Y*a₂*x^2 - 64*Y*nu^4*x +
      256*Y*nu^3*y + 256*Y*nu^2*x^2 - 512*Y*nu*x*y - 256*Y*x^3 + 256*Y*y^2 + 32*a₂^2*lam*x^2 -
      32*a₂^2*nu*x^2 - 64*a₂*lam*nu^2*x^2 + 128*a₂*lam*nu*x*y + 128*a₂*lam*x^3 + 64*a₂*nu^3*x^2 -
      128*a₂*nu^2*x*y - 64*a₂*nu*x^3 + 256*a₂*nu*y^2 + 32*lam*nu^4*x^2 - 128*lam*nu^3*x*y -
      128*lam*nu^2*x^3 + 256*lam*nu*x^2*y + 128*lam*x^4 - 128*lam*x*y^2 - 32*nu^5*x^2 + 128*nu^4*x*y
      + 64*nu^3*x^3 - 256*nu^3*y^2 - 256*nu^2*x^2*y + 640*nu*x*y^2 - 64*x^3*y - 256*y^3) * h2Y +
      (32*X^4*lam + 96*X^4*nu + 64*X^3*a₂*lam + 128*X^3*a₂*nu - 128*X^3*lam^2*nu + 64*X^3*lam*nu^2 +
      64*X^3*lam*x - 128*X^3*nu^3 - 256*X^3*y + 32*X^2*a₂^2*lam + 32*X^2*a₂^2*nu -
      128*X^2*a₂*lam^2*nu + 64*X^2*a₂*lam*nu^2 - 64*X^2*a₂*nu^3 - 192*X^2*a₂*nu*x - 256*X^2*a₂*y +
      128*X^2*lam^2*nu^3 + 128*X^2*lam^2*y - 96*X^2*lam*nu^4 - 96*X^2*lam*x^2 + 32*X^2*nu^5 +
      192*X^2*nu^3*x + 128*X^2*nu^2*y - 288*X^2*nu*x^2 - 64*X*a₂^2*lam*x - 64*X*a₂^2*nu*x -
      64*X*a₂^2*y + 256*X*a₂*lam^2*nu*x - 128*X*a₂*lam*nu^2*x + 128*X*a₂*lam*nu*y - 192*X*a₂*lam*x^2
      + 128*X*a₂*nu^3*x + 128*X*a₂*x*y - 256*X*lam^2*nu^3*x + 384*X*lam^2*nu*x^2 - 256*X*lam^2*x*y +
      192*X*lam*nu^4*x - 128*X*lam*nu^3*y - 192*X*lam*nu^2*x^2 + 384*X*lam*nu*x*y - 128*X*lam*x^3 -
      128*X*lam*y^2 - 64*X*nu^5*x + 64*X*nu^4*y - 256*X*nu^2*x*y + 192*X*nu*x^3 + 128*X*nu*y^2 +
      192*X*x^2*y + 32*a₂^2*lam*x^2 + 32*a₂^2*nu*x^2 + 64*a₂^2*x*y - 128*a₂*lam^2*nu*x^2 +
      64*a₂*lam*nu^2*x^2 - 128*a₂*lam*nu*x*y + 128*a₂*lam*x^3 - 64*a₂*nu^3*x^2 + 64*a₂*nu*x^3 +
      128*a₂*x^2*y + 128*lam^2*nu^3*x^2 - 256*lam^2*nu*x^3 + 128*lam^2*x^2*y - 96*lam*nu^4*x^2 +
      128*lam*nu^3*x*y + 128*lam*nu^2*x^3 - 384*lam*nu*x^2*y + 128*lam*x^4 + 128*lam*x*y^2 +
      32*nu^5*x^2 - 64*nu^4*x*y - 64*nu^3*x^3 + 128*nu^2*x^2*y - 128*nu*x*y^2 + 64*x^3*y) * h2y
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h c32_ne_zero'
  · exact sub_eq_zero.mp h

end

section

variable {a₂ a₄ a₆ x y X Y nu : F}
  (hP : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) (hQ : Y ^ 2 = X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆)
  (hT : Y * (2 * y) = -2 * y ^ 2 - (3 * x ^ 2 + 2 * a₂ * x + a₄) * (X - x))
  (hD2 : X * (4 * y ^ 2) = (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 - 4 * y ^ 2 * (a₂ + 2 * x))
  (hn : nu * (X - x) = Y - y)

include hP hQ hT hD2 hn in

theorem three_Y (hy : y ≠ 0) :
    2 * (-(nu * ((nu ^ 2 - a₂ - X - x) - X) + Y)) * (x - X) ^ 3 =
      2 * y * (4 * y * Y - (x - X) ^ 3 - 4 * Y ^ 2) := by
  have hE : (128 : F) * y ^ 7 * ((Y - y) ^ 3 - (a₂ + 2 * X + x) * (Y - y) * (X - x) ^ 2 +
      Y * (X - x) ^ 3 - y * (4 * y * Y + (X - x) ^ 3 - 4 * Y ^ 2)) = 0 := by
    linear_combination (128*Y*y^7 + 128*y^8) * hQ + (128*X*a₂*x*y^6 + 64*X*a₄*y^6 + 192*X*x^2*y^6
      - 64*a₂*x^2*y^6 +
      64*a₆*y^6 - 128*x^3*y^6 - 64*y^8) * hT + (64*X^2*y^6 - 128*X*x*y^6 - 32*a₂^2*x^3*y^4 -
      48*a₂*a₄*x^2*y^4 - 32*a₂*a₆*x*y^4 - 80*a₂*x^4*y^4 + 32*a₂*x*y^6 - 16*a₄^2*x*y^4 - 16*a₄*a₆*y^4
      - 64*a₄*x^3*y^4 + 16*a₄*y^6 - 48*a₆*x^2*y^4 - 48*x^5*y^4 + 112*x^2*y^6) * hD2 +
      (128*a₂^3*x^3*y^4 + 192*a₂^2*a₄*x^2*y^4 + 576*a₂^2*x^4*y^4 - 128*a₂^2*x*y^6 + 96*a₂*a₄^2*x*y^4
      + 576*a₂*a₄*x^3*y^4 - 64*a₂*a₄*y^6 + 864*a₂*x^5*y^4 - 576*a₂*x^2*y^6 + 16*a₄^3*y^4 +
      144*a₄^2*x^2*y^4 + 432*a₄*x^4*y^4 - 192*a₄*x*y^6 + 432*x^6*y^4 - 576*x^3*y^6) * hP
  have hE' : (Y - y) ^ 3 - (a₂ + 2 * X + x) * (Y - y) * (X - x) ^ 2 +
      Y * (X - x) ^ 3 - y * (4 * y * Y + (X - x) ^ 3 - 4 * Y ^ 2) = 0 := by
    rcases mul_eq_zero.mp hE with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h c128_ne_zero'
      · exact absurd h (pow_ne_zero _ hy)
    · exact h
  linear_combination (-4*X^3 - 2*X^2*a₂ + 2*X^2*nu^2 + 6*X^2*x + 2*X*Y*nu + 4*X*a₂*x - 4*X*nu^2*x
    - 2*X*nu*y + 2*Y^2
    - 2*Y*nu*x - 4*Y*y - 2*a₂*x^2 + 2*nu^2*x^2 + 2*nu*x*y - 2*x^3 + 2*y^2) * hn + 2 * hE'

end

end Iut.Torsion.Ident

namespace Iut.Torsion

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F : Type*} [Field F] {W : Affine F}

open scoped Classical in

noncomputable def eds (W : Affine F) (x y : F) (n : ℤ) : F :=
  normEDS (2 * y) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n

open scoped Classical in

noncomputable def edsC (W : Affine F) (x y : F) (n : ℤ) : F :=
  complEDS₂ (2 * y) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n

section eds

variable (W : Affine F) (x y : F)

open scoped Classical in
@[simp] theorem eds_zero : eds W x y 0 = 0 := normEDS_zero ..
@[simp] theorem eds_one : eds W x y 1 = 1 := normEDS_one ..
@[simp] theorem eds_two : eds W x y 2 = 2 * y := normEDS_two ..
@[simp] theorem eds_three : eds W x y 3 = W.Ψ₃.eval x := normEDS_three ..
@[simp] theorem eds_four : eds W x y 4 = W.preΨ₄.eval x * (2 * y) := normEDS_four ..
@[simp] theorem eds_neg (n : ℤ) : eds W x y (-n) = -eds W x y n := normEDS_neg ..

open scoped Classical in
theorem eds_even (m : ℤ) : eds W x y (2 * m) * (2 * y) =
    eds W x y (m - 1) ^ 2 * eds W x y m * eds W x y (m + 2) -
      eds W x y (m - 2) * eds W x y m * eds W x y (m + 1) ^ 2 :=
  normEDS_even ..

open scoped Classical in
theorem eds_odd (m : ℤ) : eds W x y (2 * m + 1) =
    eds W x y (m + 2) * eds W x y m ^ 3 - eds W x y (m - 1) * eds W x y (m + 1) ^ 3 :=
  normEDS_odd ..

open scoped Classical in
theorem eds_mul_edsC (k : ℤ) : eds W x y k * edsC W x y k = eds W x y (2 * k) :=
  normEDS_mul_complEDS₂ ..

open scoped Classical in
theorem edsC_mul (k : ℤ) : edsC W x y k * (2 * y) =
    eds W x y (k - 1) ^ 2 * eds W x y (k + 2) - eds W x y (k - 2) * eds W x y (k + 1) ^ 2 :=
  complEDS₂_mul_b ..

open scoped Classical in
@[simp] theorem edsC_one : edsC W x y 1 = 2 * y := complEDS₂_one ..
@[simp] theorem edsC_two : edsC W x y 2 = W.preΨ₄.eval x := complEDS₂_two ..

open scoped Classical in

theorem eds_eq_evalEval (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (n : ℤ) :
    eds W x y n = (W.ψ n).evalEval x y := by
  rw [eds, WeierstrassCurve.ψ, ← coe_evalEvalRingHom, map_normEDS, coe_evalEvalRingHom,
    evalEval_C, evalEval_C, ψ₂, evalEval_polynomialY, ha₁, ha₃]
  ring_nf

open scoped Classical in

theorem eds_five : eds W x y 5 = W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3 := by
  have := eds_odd W x y 2
  norm_num at this
  linear_combination this

open scoped Classical in

theorem edsC_three_mul :
    edsC W x y 3 * (2 * y) =
      (2 * y) ^ 2 * (W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3) -
        (W.preΨ₄.eval x * (2 * y)) ^ 2 := by
  have := edsC_mul W x y 3
  norm_num at this
  rw [this, eds_five]

open scoped Classical in
theorem eds_two_mul_sub_one (m : ℤ) : eds W x y (2 * m - 1) =
    eds W x y (m + 1) * eds W x y (m - 1) ^ 3 - eds W x y (m - 2) * eds W x y m ^ 3 := by
  have := eds_odd W x y (m - 1)
  rw [show 2 * (m - 1) + 1 = 2 * m - 1 by ring, show m - 1 + 2 = m + 1 by ring,
    show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring] at this
  exact this

open scoped Classical in
theorem eds_two_mul_add_two (m : ℤ) :
    eds W x y (2 * m + 2) = eds W x y (m + 1) * edsC W x y (m + 1) := by
  rw [eds_mul_edsC, show 2 * (m + 1) = 2 * m + 2 by ring]

open scoped Classical in
theorem eds_two_mul_sub_two (m : ℤ) :
    eds W x y (2 * m - 2) = eds W x y (m - 1) * edsC W x y (m - 1) := by
  rw [eds_mul_edsC, show 2 * (m - 1) = 2 * m - 2 by ring]

open scoped Classical in
theorem edsC_two_mul (m : ℤ) : edsC W x y (2 * m) * (2 * y) =
    eds W x y (2 * m - 1) ^ 2 * eds W x y (2 * m + 2) -
      eds W x y (2 * m - 2) * eds W x y (2 * m + 1) ^ 2 :=
  edsC_mul W x y (2 * m)

open scoped Classical in
theorem edsC_two_mul_add_one (m : ℤ) : edsC W x y (2 * m + 1) * (2 * y) =
    eds W x y (2 * m) ^ 2 * eds W x y (2 * m + 3) -
      eds W x y (2 * m - 1) * eds W x y (2 * m + 2) ^ 2 := by
  have := edsC_mul W x y (2 * m + 1)
  rw [show 2 * m + 1 - 1 = 2 * m by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring,
    show 2 * m + 1 - 2 = 2 * m - 1 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring] at this
  exact this

open scoped Classical in
theorem eds_two_mul_add_three (m : ℤ) : eds W x y (2 * m + 3) =
    eds W x y (m + 3) * eds W x y (m + 1) ^ 3 - eds W x y m * eds W x y (m + 2) ^ 3 := by
  have := eds_odd W x y (m + 1)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show m + 1 + 2 = m + 3 by ring,
    show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at this
  exact this

end eds

section curve

variable [NeZero (2 : F)] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
include ha₁ ha₃

open scoped Classical in
omit [NeZero (2 : F)] in
theorem negY_eq (x y : F) : W.negY x y = -y := by
  simp [negY, ha₁, ha₃]

open scoped Classical in
omit [NeZero (2 : F)] in
theorem equation_iff₀ (x y : F) :
    W.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [equation_iff, ha₁, ha₃]; simp

open scoped Classical in
omit [NeZero (2 : F)] ha₃ in
theorem addX_eq (x₁ x₂ ℓ : F) : W.addX x₁ x₂ ℓ = ℓ ^ 2 - W.a₂ - x₁ - x₂ := by
  simp [addX, ha₁]

open scoped Classical in
omit [NeZero (2 : F)] in
theorem addY_eq (x₁ x₂ y₁ ℓ : F) :
    W.addY x₁ x₂ y₁ ℓ = -(ℓ * ((ℓ ^ 2 - W.a₂ - x₁ - x₂) - x₁) + y₁) := by
  simp [addY, negY, negAddY, addX, ha₁, ha₃]

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in
theorem slope_mul_of_X_ne {x₁ x₂ : F} (y₁ y₂ : F) (hx : x₁ ≠ x₂) :
    W.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
  rw [slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

open scoped Classical in
theorem slope_mul_of_Y_ne {x₁ y₁ : F} (hy : y₁ ≠ 0) :
    W.slope x₁ x₁ y₁ y₁ * (2 * y₁) = 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ := by
  have hy' : y₁ ≠ W.negY x₁ y₁ := by
    rw [negY_eq ha₁ ha₃]
    intro h
    apply hy
    have : (2 : F) * y₁ = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (NeZero.ne 2)
  rw [slope_of_Y_ne rfl hy', negY_eq ha₁ ha₃, ha₁]
  have h2 : y₁ - -y₁ = 2 * y₁ := by ring
  rw [h2, div_mul_cancel₀ _ (mul_ne_zero (NeZero.ne 2) hy)]
  ring

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Ψ₃_eval (x : F) : W.Ψ₃.eval x = Ident.Ψ₃v W.a₂ W.a₄ W.a₆ x := by
  simp only [WeierstrassCurve.Ψ₃, b₂, b₄, b₆, b₈, ha₁, ha₃, Ident.Ψ₃v]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  ring

open scoped Classical in
omit [NeZero (2 : F)] in
theorem preΨ₄_eval (x : F) : W.preΨ₄.eval x = Ident.preΨ₄v W.a₂ W.a₄ W.a₆ x := by
  simp only [WeierstrassCurve.preΨ₄, b₂, b₄, b₆, b₈, ha₁, ha₃, Ident.preΨ₄v]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  ring

open scoped Classical in

theorem ne_negY_iff (x y : F) : y ≠ W.negY x y ↔ y ≠ 0 := by
  rw [negY_eq ha₁ ha₃]
  constructor
  · intro h hy; exact h (by rw [hy, neg_zero])
  · intro hy h
    apply hy
    have : (2 : F) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (NeZero.ne 2)

end curve

section main

variable [NeZero (2 : F)] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {x y : F} (h : W.Nonsingular x y)

open scoped Classical in

def Good (n : ℕ) : Prop :=
  (eds W x y n = 0 → n • Point.some x y h = 0) ∧
  (eds W x y n ≠ 0 → ∃ (X Y : F) (hXY : W.Nonsingular X Y),
    n • Point.some x y h = Point.some X Y hXY ∧
    X * eds W x y n ^ 2 = x * eds W x y n ^ 2 - eds W x y (n + 1) * eds W x y (n - 1) ∧
    2 * Y * eds W x y n ^ 3 = edsC W x y n)

variable {h}

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Good.smul_eq_zero_iff {n : ℕ} (hg : Good h n) :
    n • Point.some x y h = 0 ↔ eds W x y n = 0 := by
  refine ⟨fun h0 => ?_, hg.1⟩
  by_contra hne
  obtain ⟨X, Y, hXY, hn, -, -⟩ := hg.2 hne
  rw [hn] at h0
  exact Point.some_ne_zero hXY h0

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Good.eds_ne_zero {n : ℕ} (hg : Good h n) (hn : n • Point.some x y h ≠ 0) :
    eds W x y n ≠ 0 :=
  fun h0 => hn (hg.1 h0)

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Good.eds_eq_zero {n : ℕ} (hg : Good h n) (hn : n • Point.some x y h = 0) :
    eds W x y n = 0 :=
  hg.smul_eq_zero_iff.mp hn

variable (h)

open scoped Classical in
omit [NeZero (2 : F)] in
theorem good_zero : Good h 0 := by
  refine ⟨fun _ => zero_smul ℕ _, fun h0 => absurd (by simp) h0⟩

open scoped Classical in
omit [NeZero (2 : F)] in
theorem good_one : Good h 1 := by
  refine ⟨fun h0 => absurd h0 (by simp), fun _ => ⟨x, y, h, one_smul ℕ _, by simp, by simp⟩⟩

include ha₁ ha₃

open scoped Classical in
omit [NeZero (2 : F)] in
theorem hQ_of (hXY : W.Nonsingular x y) :
    y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
  (equation_iff₀ ha₁ ha₃ x y).mp hXY.1

open scoped Classical in

theorem two_smul_eq (hy : y ≠ 0) :
    2 • Point.some x y h =
      Point.some (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y))
        (nonsingular_add h h fun hxy => ((ne_negY_iff ha₁ ha₃ x y).mpr hy) hxy.2) := by
  rw [two_nsmul, Point.add_self_of_Y_ne ((ne_negY_iff ha₁ ha₃ x y).mpr hy)]

open scoped Classical in
theorem good_two (hy : y ≠ 0) : Good h 2 := by
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero (NeZero.ne 2) hy
  refine ⟨fun h0 => absurd h0 (by simpa using hb), fun _ => ?_⟩
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have hI2 := Ident.double_X (hQ_of ha₁ ha₃ h) hμ hy
  have hI3 := Ident.double_Y (hQ_of ha₁ ha₃ h) hμ hy
  refine ⟨_, _, _, two_smul_eq ha₁ ha₃ h hy, ?_, ?_⟩
  · rw [addX_eq ha₁]
    simp only [Nat.cast_ofNat, eds_two, Int.reduceAdd, eds_three, Int.reduceSub, eds_one,
      Ψ₃_eval ha₁ ha₃]
    linear_combination hI2
  · rw [addY_eq ha₁ ha₃]
    simp only [Nat.cast_ofNat, eds_two, edsC_two, preΨ₄_eval ha₁ ha₃]
    linear_combination hI3

open scoped Classical in
include h in

theorem two_smul_X (hy : y ≠ 0) :
    W.addX x x (W.slope x x y y) * (2 * y) ^ 2 = x * (2 * y) ^ 2 - W.Ψ₃.eval x := by
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have hI2 := Ident.double_X (hQ_of ha₁ ha₃ h) hμ hy
  rw [addX_eq ha₁, Ψ₃_eval ha₁ ha₃]
  linear_combination hI2

open scoped Classical in
include h in

theorem two_smul_Y (hy : y ≠ 0) :
    2 * W.addY x x y (W.slope x x y y) * (2 * y) ^ 3 = W.preΨ₄.eval x := by
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have hI3 := Ident.double_Y (hQ_of ha₁ ha₃ h) hμ hy
  rw [addY_eq ha₁ ha₃, preΨ₄_eval ha₁ ha₃]
  linear_combination hI3

open scoped Classical in
theorem good_three (hy : y ≠ 0) : Good h 3 := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have h2P := two_smul_eq ha₁ ha₃ h hy
  have hX₂ := two_smul_X ha₁ ha₃ h hy
  have hY₂ := two_smul_Y ha₁ ha₃ h hy
  set μ := W.slope x x y y with hμdef
  set X₂ := W.addX x x μ with hX₂def
  set Y₂ := W.addY x x y μ with hY₂def
  obtain ⟨h₂, h2P⟩ : ∃ h₂ : W.Nonsingular X₂ Y₂, 2 • Point.some x y h = Point.some X₂ Y₂ h₂ :=
    ⟨_, h2P⟩
  have h3 : (3 : ℕ) • Point.some x y h = 2 • Point.some x y h + Point.some x y h := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul]
  have hc : (x - X₂) * (2 * y) ^ 2 = W.Ψ₃.eval x := by linear_combination -hX₂
  constructor
  · intro h0
    rw [Nat.cast_ofNat, eds_three] at h0
    have hX : X₂ = x := by
      have : (X₂ - x) * (2 * y) ^ 2 = 0 := by linear_combination -hc - h0
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' (pow_ne_zero _ hb)
    rcases (Point.X_eq_iff (h₁ := h₂) (h₂ := h)).mp hX with h1 | h1
    · exfalso
      have : 2 • Point.some x y h = Point.some x y h := by rw [h2P, h1]
      rw [two_nsmul, add_eq_right] at this
      exact Point.some_ne_zero h this
    · rw [h3, h2P, h1, neg_add_cancel]
  · intro hne
    rw [Nat.cast_ofNat, eds_three] at hne
    have hXx : X₂ ≠ x := by
      intro hX
      apply hne
      rw [← hc, hX, sub_self, zero_mul]
    have hp : W.slope X₂ x Y₂ y * (X₂ - x) = Y₂ - y := slope_mul_of_X_ne Y₂ y hXx
    have h3P : (3 : ℕ) • Point.some x y h =
        Point.some (W.addX X₂ x (W.slope X₂ x Y₂ y)) (W.addY X₂ x Y₂ (W.slope X₂ x Y₂ y))
          (nonsingular_add h₂ h fun hxy => hXx hxy.1) := by
      rw [h3, h2P, Point.add_of_X_ne hXx]
    
    have hm : W.slope X₂ x Y₂ (W.negY x y) * (X₂ - x) = Y₂ + y := by
      rw [slope_of_X_ne hXx, negY_eq ha₁ ha₃, div_mul_cancel₀ _ (sub_ne_zero.mpr hXx)]
      ring
    have hsub : Point.some X₂ Y₂ h₂ + -Point.some x y h = Point.some x y h := by
      rw [← h2P, two_nsmul, add_neg_cancel_right]
    rw [Point.neg_some, Point.add_of_X_ne hXx] at hsub
    have hsubX : W.addX X₂ x (W.slope X₂ x Y₂ (W.negY x y)) = x := (Point.some.inj hsub).1
    rw [addX_eq ha₁] at hsubX
    have hD := Ident.chord_diff (a₂ := W.a₂) hXx hp hm
    rw [hsubX] at hD
    set lp := W.slope X₂ x Y₂ y with hlp
    refine ⟨_, _, _, h3P, ?_, ?_⟩
    · 
      have e4 : eds W x y (3 + 1) = W.preΨ₄.eval x * (2 * y) := by norm_num
      have e2 : eds W x y (3 - 1) = 2 * y := by norm_num
      rw [Nat.cast_ofNat, eds_three, e4, e2, addX_eq ha₁, ← hc, ← hY₂]
      linear_combination (-16 * y ^ 4) * hD
    · 
      have hQ₂ := hQ_of ha₁ ha₃ h₂
      have hT : Y₂ * (2 * y) = -2 * y ^ 2 - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) * (X₂ - x) := by
        rw [hY₂def, hX₂def, addY_eq ha₁ ha₃, addX_eq ha₁]
        linear_combination (-(μ ^ 2 - W.a₂ - x - x - x)) * hμ
      have hD2 : X₂ * (4 * y ^ 2) =
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 - 4 * y ^ 2 * (W.a₂ + 2 * x) := by
        rw [hX₂def, addX_eq ha₁]
        linear_combination (μ * (2 * y) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) * hμ
      have hG3 := Ident.three_Y (hQ_of ha₁ ha₃ h) hQ₂ hT hD2 hp hy
      have hc3 : edsC W x y 3 = (2 * y) * (W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3) -
          (W.preΨ₄.eval x) ^ 2 * (2 * y) := by
        have := edsC_three_mul W x y
        have h' : (edsC W x y 3 - ((2 * y) * (W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3) -
            (W.preΨ₄.eval x) ^ 2 * (2 * y))) * (2 * y) = 0 := by linear_combination this
        rcases mul_eq_zero.mp h' with h' | h'
        · exact sub_eq_zero.mp h'
        · exact absurd h' hb
      rw [Nat.cast_ofNat, eds_three, hc3, addY_eq ha₁ ha₃, ← hc, ← hY₂]
      linear_combination (2 * y) ^ 6 * hG3

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in

theorem good_of_eq_zero {n : ℕ} (h0 : eds W x y n = 0) (hn : n • Point.some x y h = 0) :
    Good h n :=
  ⟨fun _ => hn, fun hne => absurd h0 hne⟩

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in
theorem smul_succ (k : ℕ) : (k + 1) • Point.some x y h = k • Point.some x y h + Point.some x y h :=
  succ_nsmul _ _

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in
theorem smul_pred {k : ℕ} (hk : 1 ≤ k) :
    (k - 1) • Point.some x y h = k • Point.some x y h - Point.some x y h := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, succ_nsmul, add_sub_cancel_right]

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in

theorem add_eq_of_X_ne {X Y : F} (hQ : W.Nonsingular X Y) (hX : X ≠ x) :
    Point.some X Y hQ + Point.some x y h =
      Point.some (W.addX X x (W.slope X x Y y)) (W.addY X x Y (W.slope X x Y y))
        (nonsingular_add hQ h fun hxy => hX hxy.1) :=
  Point.add_of_X_ne hX

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in

theorem sub_eq_of_X_ne {X Y : F} (hQ : W.Nonsingular X Y) (hX : X ≠ x) :
    Point.some X Y hQ - Point.some x y h =
      Point.some (W.addX X x (W.slope X x Y (W.negY x y)))
        (W.addY X x Y (W.slope X x Y (W.negY x y)))
        (nonsingular_add hQ ((nonsingular_neg ..).mpr h) fun hxy => hX hxy.1) := by
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hX]

open scoped Classical in
omit [NeZero (2 : F)] in

theorem slope_neg_mul {X Y : F} (hX : X ≠ x) :
    W.slope X x Y (W.negY x y) * (X - x) = Y + y := by
  rw [slope_of_X_ne hX, negY_eq ha₁ ha₃, div_mul_cancel₀ _ (sub_ne_zero.mpr hX)]
  ring

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in

theorem X_ne_of_smul {m : ℕ} (hm : 1 ≤ m) {X Y : F} {hQ : W.Nonsingular X Y}
    (hmP : m • Point.some x y h = Point.some X Y hQ)
    (h₁ : (m - 1) • Point.some x y h ≠ 0) (h₂ : (m + 1) • Point.some x y h ≠ 0) : X ≠ x := by
  intro hX
  rcases (Point.X_eq_iff (h₁ := hQ) (h₂ := h)).mp hX with h' | h'
  · apply h₁
    rw [smul_pred h hm, hmP, h', sub_self]
  · apply h₂
    rw [smul_succ h, hmP, h', neg_add_cancel]

open scoped Classical in

theorem neg_two_smul_eq (hy : y ≠ 0) :
    -(2 • Point.some x y h) =
      Point.some (W.addX x x (W.slope x x y y))
        (W.negY (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y)))
        ((nonsingular_neg ..).mpr
          (nonsingular_add h h fun hxy => ((ne_negY_iff ha₁ ha₃ x y).mpr hy) hxy.2)) := by
  rw [two_smul_eq ha₁ ha₃ h hy, Point.neg_some]

open scoped Classical in

theorem good_even (hy : y ≠ 0) (m : ℕ) (hm : 2 ≤ m)
    (g₁ : Good h (m - 1)) (g₂ : Good h m) (g₃ : Good h (m + 1)) : Good h (2 * m) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hm1' : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  have hm1'' : ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 := by omega
  have hm2 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
  have hm2' : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  have hsmul : (2 * m) • Point.some x y h = 2 • (m • Point.some x y h) := mul_nsmul' _ _ _
  have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  
  unfold Good at g₁ g₃
  push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at g₁ g₃
  rw [show (m : ℤ) + 1 + 1 = m + 2 by ring, show (m : ℤ) + 1 - 1 = m by ring] at g₃
  rw [show (m : ℤ) - 1 + 1 = m by ring, show (m : ℤ) - 1 - 1 = m - 2 by ring] at g₁
  
  have r_c : eds W x y m * edsC W x y m = eds W x y (2 * m) := eds_mul_edsC W x y m
  have r_odd1 := eds_odd W x y m
  have r_odd2 := eds_two_mul_sub_one W x y m
  have r_C := edsC_two_mul W x y m
  have r_p2 := eds_two_mul_add_two W x y m
  have r_m2 := eds_two_mul_sub_two W x y m
  have r_cm := edsC_mul W x y m
  have r_cp := edsC_mul W x y (m + 1)
  have r_cmm := edsC_mul W x y (m - 1)
  rw [show (m : ℤ) + 1 + 2 = m + 3 by ring, show (m : ℤ) + 1 - 1 = m by ring,
    show (m : ℤ) + 1 - 2 = m - 1 by ring, show (m : ℤ) + 1 + 1 = m + 2 by ring] at r_cp
  rw [show (m : ℤ) - 1 - 1 = m - 2 by ring, show (m : ℤ) - 1 + 2 = m + 1 by ring,
    show (m : ℤ) - 1 - 2 = m - 3 by ring, show (m : ℤ) - 1 + 1 = m by ring] at r_cmm
  
  have h2P := two_smul_eq ha₁ ha₃ h hy
  have hX₂ := two_smul_X ha₁ ha₃ h hy
  have hY₂ := two_smul_Y ha₁ ha₃ h hy
  have hn2P := neg_two_smul_eq ha₁ ha₃ h hy
  set x₂ := W.addX x x (W.slope x x y y) with hx₂def
  set y₂ := W.addY x x y (W.slope x x y y) with hy₂def
  obtain ⟨h₂, h2P⟩ : ∃ h₂ : W.Nonsingular x₂ y₂, 2 • Point.some x y h = Point.some x₂ y₂ h₂ :=
    ⟨_, h2P⟩
  obtain ⟨h₂', hn2P⟩ : ∃ h₂' : W.Nonsingular x₂ (W.negY x₂ y₂),
      -(2 • Point.some x y h) = Point.some x₂ (W.negY x₂ y₂) h₂' := ⟨_, hn2P⟩
  have hny₂ : W.negY x₂ y₂ = -y₂ := negY_eq ha₁ ha₃ _ _
  have h2P0 : 2 • Point.some x y h ≠ 0 := by rw [h2P]; exact Point.some_ne_zero _
  
  by_cases hem : eds W x y m = 0
  · refine good_of_eq_zero h ?_ ?_
    · rw [hcast, ← r_c, hem, zero_mul]
    · rw [hsmul, g₂.1 hem, smul_zero]
  obtain ⟨X, Y, hQ, hmP, hX, hY⟩ := g₂.2 hem
  have hmP0 : m • Point.some x y h ≠ 0 := by rw [hmP]; exact Point.some_ne_zero _
  
  have h3 : eds W x y (2 * m) = 2 * Y * eds W x y m ^ 4 := by
    linear_combination -r_c - eds W x y m * hY
  
  by_cases hY0 : Y = 0
  · refine good_of_eq_zero h ?_ ?_
    · rw [hcast, h3, hY0]; ring
    · rw [hsmul, hmP, two_nsmul, Point.add_self_of_Y_eq]
      rw [negY_eq ha₁ ha₃, hY0, neg_zero]
  have hQY : Y ≠ W.negY X Y := (ne_negY_iff ha₁ ha₃ X Y).mpr hY0
  have he2m : eds W x y (2 * m) ≠ 0 := by
    rw [h3]; exact mul_ne_zero (mul_ne_zero h2 hY0) (pow_ne_zero _ hem)
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := X) hY0
  have h2Q : (2 * m) • Point.some x y h =
      Point.some (W.addX X X (W.slope X X Y Y)) (W.addY X X Y (W.slope X X Y Y))
        (nonsingular_add hQ hQ fun hxy => hQY hxy.2) := by
    rw [hsmul, hmP, two_nsmul, Point.add_self_of_Y_ne hQY]
  set μ := W.slope X X Y Y with hμdef
  
  have hI2 := Ident.double_X (hQ_of ha₁ ha₃ hQ) hμ hY0
  suffices key : (μ ^ 2 - W.a₂ - X - X) * eds W x y (2 * m) ^ 2 =
      x * eds W x y (2 * m) ^ 2 - eds W x y (2 * m + 1) * eds W x y (2 * m - 1) ∧
      2 * (-(μ * ((μ ^ 2 - W.a₂ - X - X) - X) + Y)) * eds W x y (2 * m) ^ 3 =
        edsC W x y (2 * m) by
    refine ⟨fun h0 => absurd h0 (by rwa [hcast]), fun _ => ⟨_, _, _, h2Q, ?_, ?_⟩⟩
    · rw [hcast, addX_eq ha₁]; exact key.1
    · rw [hcast, addY_eq ha₁ ha₃]; exact key.2
  have hc : (x - x₂) * (2 * y) ^ 2 = W.Ψ₃.eval x := by linear_combination -hX₂
  
  set E1 := eds W x y m with hE1
  set E2 := eds W x y (m + 1) with hE2
  set E0 := eds W x y (m - 1) with hE0
  set E3 := eds W x y (m + 2) with hE3
  set Em1 := eds W x y (m - 2) with hEm1
  set Em := eds W x y (2 * m) with hEm
  set Ep := eds W x y (2 * m + 1) with hEp
  set Emm := eds W x y (2 * m - 1) with hEmm
  set Ep2 := eds W x y (2 * m + 2) with hEp2
  set Em2 := eds W x y (2 * m - 2) with hEm2
  set C1 := edsC W x y m with hC1
  set C2 := edsC W x y (m + 1) with hC2
  set C0 := edsC W x y (m - 1) with hC0
  set Cm := edsC W x y (2 * m) with hCm
  by_cases hep : E2 = 0
  · 
    have hm1P : (m + 1) • Point.some x y h = 0 := g₃.1 hep
    have hQP0 : Point.some X Y hQ = -Point.some x y h := by
      rw [← hmP]; exact eq_neg_of_add_eq_zero_left (by rw [← smul_succ h]; exact hm1P)
    have hQP := hQP0
    rw [Point.neg_some] at hQP
    obtain ⟨hXx, hYy⟩ := Point.some.inj hQP
    rw [negY_eq ha₁ ha₃] at hYy
    have hmm : (m - 1) • Point.some x y h = -(2 • Point.some x y h) := by
      rw [smul_pred h (by omega), hmP, hQP0, two_nsmul, neg_add, sub_eq_add_neg]
    have hmm0 : (m - 1) • Point.some x y h ≠ 0 := by rw [hmm, neg_ne_zero]; exact h2P0
    have hem1 : E0 ≠ 0 := by
      intro h0; apply hmm0; apply g₁.1; exact h0
    obtain ⟨Xm, Ym, hQm, hmmP, hXm, hYm⟩ := g₁.2 hem1
    rw [hmmP, hn2P] at hmm
    obtain ⟨hXm', hYm'⟩ := Point.some.inj hmm
    
    have h2Q' : (2 * m) • Point.some x y h = Point.some x₂ (W.negY x₂ y₂) h₂' := by
      rw [hsmul, hmP, hQP0, smul_neg, hn2P]
    rw [h2Q] at h2Q'
    obtain ⟨hxq, hyq⟩ := Point.some.inj h2Q'
    rw [addX_eq ha₁] at hxq
    rw [addY_eq ha₁ ha₃] at hyq
    rw [hyq, hxq, hny₂]
    
    rw [hep] at r_odd1 r_odd2 r_cm
    rw [hYy] at hY h3
    rw [hXm'] at hXm
    rw [hYm', hny₂] at hYm
    have hE3' : E0 ^ 2 * E3 = -(2 * y) ^ 2 * E1 ^ 3 := by
      linear_combination -r_cm - (2 * y) * hY
    have hEm1' : E1 * Em1 * (2 * y) ^ 2 = W.Ψ₃.eval x * E0 ^ 2 := by
      linear_combination (2 * y) ^ 2 * hXm + E0 ^ 2 * hc
    have hE : E3 * Em1 = -W.Ψ₃.eval x * E1 ^ 2 := by
      have hne : E1 * E0 ^ 2 * (2 * y) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hem (pow_ne_zero _ hem1)) (pow_ne_zero _ hb)
      have : (E3 * Em1 - -W.Ψ₃.eval x * E1 ^ 2) * (E1 * E0 ^ 2 * (2 * y) ^ 2) = 0 := by
        linear_combination E1 * Em1 * (2 * y) ^ 2 * hE3' + E1 ^ 3 * (-(2 * y) ^ 2) * hEm1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    constructor
    · rw [h3, r_odd1, r_odd2]
      linear_combination (-E1 ^ 8) * hc - E1 ^ 6 * hE
    · have hEp2' : Ep2 = 0 := by rw [r_p2, hep, zero_mul]
      have hEm2' : Em2 = -(2 * y₂) * E0 ^ 4 := by linear_combination r_m2 - E0 * hYm
      rw [hEp2', hEm2', r_odd1, r_odd2] at r_C
      have : (2 * -y₂ * Em ^ 3 - Cm) * (2 * y) = 0 := by
        rw [h3]
        linear_combination -r_C + 2 * y₂ * E1 ^ 6 * ((2 * y) ^ 2 * E1 ^ 3 - E0 ^ 2 * E3) * hE3'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  by_cases hem1 : E0 = 0
  · 
    have hm1P : (m - 1) • Point.some x y h = 0 := g₁.1 hem1
    have hQP : Point.some X Y hQ = Point.some x y h := by
      rw [← hmP]
      have := hm1P
      rw [smul_pred h (by omega)] at this
      exact sub_eq_zero.mp this
    obtain ⟨hXx, hYy⟩ := Point.some.inj hQP
    have hpp : (m + 1) • Point.some x y h = 2 • Point.some x y h := by
      rw [smul_succ h, hmP, hQP, two_nsmul]
    obtain ⟨Xp, Yp, hQp, hpP, hXp, hYp⟩ := g₃.2 hep
    rw [hpP, h2P] at hpp
    obtain ⟨hXp', hYp'⟩ := Point.some.inj hpp
    have h2Q' : (2 * m) • Point.some x y h = Point.some x₂ y₂ h₂ := by
      rw [hsmul, hmP, hQP, h2P]
    rw [h2Q] at h2Q'
    obtain ⟨hxq, hyq⟩ := Point.some.inj h2Q'
    rw [addX_eq ha₁] at hxq
    rw [addY_eq ha₁ ha₃] at hyq
    rw [hyq, hxq]
    rw [hem1] at r_odd1 r_odd2 r_cm
    rw [hYy] at hY h3
    rw [hXp'] at hXp
    rw [hYp'] at hYp
    have hEm1' : Em1 * E2 ^ 2 = -(2 * y) ^ 2 * E1 ^ 3 := by
      linear_combination r_cm + (2 * y) * hY
    have hE3' : E3 * E1 * (2 * y) ^ 2 = W.Ψ₃.eval x * E2 ^ 2 := by
      linear_combination (2 * y) ^ 2 * hXp + E2 ^ 2 * hc
    have hE : E3 * Em1 = -W.Ψ₃.eval x * E1 ^ 2 := by
      have hne : E1 * E2 ^ 2 * (2 * y) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hem (pow_ne_zero _ hep)) (pow_ne_zero _ hb)
      have : (E3 * Em1 - -W.Ψ₃.eval x * E1 ^ 2) * (E1 * E2 ^ 2 * (2 * y) ^ 2) = 0 := by
        linear_combination E3 * E1 * (2 * y) ^ 2 * hEm1' + E1 ^ 3 * (-(2 * y) ^ 2) * hE3'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    constructor
    · rw [h3, r_odd1, r_odd2]
      linear_combination (-E1 ^ 8) * hc - E1 ^ 6 * hE
    · have hEm2' : Em2 = 0 := by rw [r_m2, hem1, zero_mul]
      have hEp2' : Ep2 = 2 * y₂ * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
      rw [hEp2', hEm2', r_odd1, r_odd2] at r_C
      have : (2 * y₂ * Em ^ 3 - Cm) * (2 * y) = 0 := by
        rw [h3]
        linear_combination -r_C + 2 * y₂ * E1 ^ 6 * ((2 * y) ^ 2 * E1 ^ 3 - Em1 * E2 ^ 2) * hEm1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  
  have hmm0 : (m - 1) • Point.some x y h ≠ 0 := by
    intro h0
    obtain ⟨X', Y', h', hh, -, -⟩ := g₁.2 hem1
    rw [hh] at h0
    exact Point.some_ne_zero h' h0
  have hpp0 : (m + 1) • Point.some x y h ≠ 0 := by
    intro h0
    obtain ⟨X', Y', h', hh, -, -⟩ := g₃.2 hep
    rw [hh] at h0
    exact Point.some_ne_zero h' h0
  have hXx : X ≠ x := X_ne_of_smul h (by omega) hmP hmm0 hpp0
  obtain ⟨Xp, Yp, hQp, hpP, hXp, hYp⟩ := g₃.2 hep
  obtain ⟨Xm, Ym, hQm, hmmP, hXm, hYm⟩ := g₁.2 hem1
  have hpP' := hpP
  rw [smul_succ h, hmP, add_eq_of_X_ne h hQ hXx] at hpP'
  obtain ⟨hXp', hYp'⟩ := Point.some.inj hpP'
  have hmmP' := hmmP
  rw [smul_pred h (by omega), hmP, sub_eq_of_X_ne h hQ hXx] at hmmP'
  obtain ⟨hXm', hYm'⟩ := Point.some.inj hmmP'
  rw [addX_eq ha₁] at hXp' hXm'
  rw [addY_eq ha₁ ha₃] at hYp' hYm'
  have hp : W.slope X x Y y * (X - x) = Y - y := slope_mul_of_X_ne Y y hXx
  have hmn : W.slope X x Y (W.negY x y) * (X - x) = Y + y := slope_neg_mul ha₁ ha₃ hXx
  have hI5 := Ident.double_X_sub (hQ_of ha₁ ha₃ hQ) (hQ_of ha₁ ha₃ h) hXx hp hmn hμ hY0
  have hI6 := Ident.double_Y_mul (hQ_of ha₁ ha₃ hQ) (hQ_of ha₁ ha₃ h) hXx hp hmn hμ hY0
  rw [hYp', hYm', hXp', hXm'] at hI6
  rw [hXp', hXm'] at hI5
  have h1 : Ep = E1 ^ 2 * E2 ^ 2 * (X - Xp) := by
    linear_combination r_odd1 + E1 ^ 2 * hXp - E2 ^ 2 * hX
  have h2 : Emm = E1 ^ 2 * E0 ^ 2 * (Xm - X) := by
    linear_combination r_odd2 + E0 ^ 2 * hX - E1 ^ 2 * hXm
  have h4 : Ep2 = 2 * Yp * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
  have h5 : Em2 = 2 * Ym * E0 ^ 4 := by linear_combination r_m2 - E0 * hYm
  constructor
  · rw [h1, h2, h3]
    linear_combination (-E1 ^ 8) * hI5 +
      E1 ^ 4 * (X - Xp) * (Xm - X) * (E2 * E0 + E1 ^ 2 * (x - X)) * hX
  · rw [h1, h2, h4, h5] at r_C
    have : (2 * (-(μ * ((μ ^ 2 - W.a₂ - X - X) - X) + Y)) * Em ^ 3 - Cm) * (2 * y) = 0 := by
      rw [h3]
      linear_combination E1 ^ 12 * hI6 - r_C -
        E1 ^ 4 * (E1 ^ 2 * (x - X) + E0 * E2) * ((E1 ^ 2 * (x - X)) ^ 2 + (E0 * E2) ^ 2) *
          ((Xm - X) ^ 2 * (2 * Yp) - (X - Xp) ^ 2 * (2 * Ym)) * hX
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)

open scoped Classical in

theorem good_odd (hy : y ≠ 0) (m : ℕ) (hm : 2 ≤ m) (g₁ : Good h (m - 1)) (g₂ : Good h m)
    (g₃ : Good h (m + 1)) (g₄ : Good h (m + 2)) : Good h (2 * m + 1) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hsmul : (2 * m + 1) • Point.some x y h =
      m • Point.some x y h + (m + 1) • Point.some x y h := by
    rw [← add_nsmul]; congr 1; omega
  have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  
  unfold Good at g₁ g₃ g₄ ⊢
  push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at g₁ g₃ g₄
  rw [show (m : ℤ) + 1 + 1 = m + 2 by ring, show (m : ℤ) + 1 - 1 = m by ring] at g₃
  rw [show (m : ℤ) - 1 + 1 = m by ring, show (m : ℤ) - 1 - 1 = m - 2 by ring] at g₁
  rw [show (m : ℤ) + 2 + 1 = m + 3 by ring, show (m : ℤ) + 2 - 1 = m + 1 by ring] at g₄
  rw [hcast, show 2 * (m : ℤ) + 1 + 1 = 2 * m + 2 by ring, show 2 * (m : ℤ) + 1 - 1 = 2 * m by ring]
  
  have r_c : eds W x y m * edsC W x y m = eds W x y (2 * m) := eds_mul_edsC W x y m
  have r_odd1 := eds_odd W x y m
  have r_odd2 := eds_two_mul_sub_one W x y m
  have r_C := edsC_two_mul_add_one W x y m
  have r_3 := eds_two_mul_add_three W x y m
  have r_p2 := eds_two_mul_add_two W x y m
  have r_cm := edsC_mul W x y m
  have r_cp := edsC_mul W x y (m + 1)
  rw [show (m : ℤ) + 1 + 2 = m + 3 by ring, show (m : ℤ) + 1 - 1 = m by ring,
    show (m : ℤ) + 1 - 2 = m - 1 by ring, show (m : ℤ) + 1 + 1 = m + 2 by ring] at r_cp
  
  set E1 := eds W x y m with hE1
  set E2 := eds W x y (m + 1) with hE2
  set E0 := eds W x y (m - 1) with hE0
  set E3 := eds W x y (m + 2) with hE3
  set E4 := eds W x y (m + 3) with hE4
  set Em1 := eds W x y (m - 2) with hEm1
  set Em := eds W x y (2 * m) with hEm
  set Ep := eds W x y (2 * m + 1) with hEp
  set Emm := eds W x y (2 * m - 1) with hEmm
  set Ep2 := eds W x y (2 * m + 2) with hEp2
  set E2m3 := eds W x y (2 * m + 3) with hE2m3
  set C1 := edsC W x y m with hC1
  set C2 := edsC W x y (m + 1) with hC2
  set Cp := edsC W x y (2 * m + 1) with hCp
  
  by_cases hem : E1 = 0
  · have hmP : m • Point.some x y h = 0 := g₂.1 hem
    have hpP : (m + 1) • Point.some x y h = Point.some x y h := by
      rw [smul_succ h, hmP, zero_add]
    have hmm : (m - 1) • Point.some x y h = -Point.some x y h := by
      rw [smul_pred h (by omega), hmP, zero_sub]
    have hem1 : E0 ≠ 0 := by
      intro h0
      have := g₁.1 h0
      rw [hmm, neg_eq_zero] at this
      exact Point.some_ne_zero h this
    have hep : E2 ≠ 0 := by
      intro h0
      have := g₃.1 h0
      rw [hpP] at this
      exact Point.some_ne_zero h this
    obtain ⟨Xp, Yp, hQp, hpP', hXp, hYp⟩ := g₃.2 hep
    rw [hpP] at hpP'
    obtain ⟨hXp', hYp'⟩ := Point.some.inj hpP'
    rw [hem] at r_odd1 r_odd2 r_c
    rw [← hYp'] at hYp
    have hEp' : Ep = -E0 * E2 ^ 3 := by rw [r_odd1]; ring
    have hEp0 : Ep ≠ 0 := by
      rw [hEp']; exact mul_ne_zero (neg_ne_zero.mpr hem1) (pow_ne_zero _ hep)
    refine ⟨fun h0 => absurd h0 hEp0, fun _ => ⟨x, y, h, ?_, ?_, ?_⟩⟩
    · rw [hsmul, hmP, hpP, zero_add]
    · rw [← r_c]; ring
    · rw [hEp']
      have hEp2' : Ep2 = 2 * y * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
      have hEm' : Em = 0 := by rw [← r_c, zero_mul]
      rw [hEp2', hEm', r_odd2] at r_C
      have : (2 * y * (-E0 * E2 ^ 3) ^ 3 - Cp) * (2 * y) = 0 := by linear_combination -r_C
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  obtain ⟨X, Y, hQ, hmP, hX, hY⟩ := g₂.2 hem
  
  have h3 : Em = 2 * Y * E1 ^ 4 := by linear_combination -r_c - E1 * hY
  
  by_cases hep : E2 = 0
  · have hpP : (m + 1) • Point.some x y h = 0 := g₃.1 hep
    have hQP0 : Point.some X Y hQ = -Point.some x y h := by
      rw [← hmP]; exact eq_neg_of_add_eq_zero_left (by rw [← smul_succ h]; exact hpP)
    have hQP := hQP0
    rw [Point.neg_some] at hQP
    obtain ⟨hXx, hYy⟩ := Point.some.inj hQP
    rw [negY_eq ha₁ ha₃] at hYy
    have hp2 : (m + 2) • Point.some x y h = Point.some x y h := by
      rw [show m + 2 = m + 1 + 1 from rfl, smul_succ h, hpP, zero_add]
    have hep2 : E3 ≠ 0 := by
      intro h0
      have := g₄.1 h0
      rw [hp2] at this
      exact Point.some_ne_zero h this
    rw [hep] at r_odd1 r_3 r_p2
    rw [hYy] at h3
    have hEp' : Ep = E3 * E1 ^ 3 := by rw [r_odd1]; ring
    have hEp0 : Ep ≠ 0 := by rw [hEp']; exact mul_ne_zero hep2 (pow_ne_zero _ hem)
    refine ⟨fun h0 => absurd h0 hEp0, fun _ => ⟨X, Y, hQ, ?_, ?_, ?_⟩⟩
    · rw [hsmul, hmP, hpP, add_zero]
    · rw [r_p2, hXx]; ring
    · rw [hEp', hYy]
      have hE2m3 : E2m3 = -E1 * E3 ^ 3 := by rw [r_3]; ring
      have hEp2' : Ep2 = 0 := by rw [r_p2, zero_mul]
      rw [hE2m3, hEp2', h3] at r_C
      have : (2 * -y * (E3 * E1 ^ 3) ^ 3 - Cp) * (2 * y) = 0 := by linear_combination -r_C
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  obtain ⟨Xp, Yp, hQp, hpP, hXp, hYp⟩ := g₃.2 hep
  have h1 : Ep = E1 ^ 2 * E2 ^ 2 * (X - Xp) := by
    linear_combination r_odd1 + E1 ^ 2 * hXp - E2 ^ 2 * hX
  have h4 : Ep2 = 2 * Yp * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
  have hQQ : Point.some X Y hQ + Point.some Xp Yp hQp = (2 * m + 1) • Point.some x y h := by
    rw [hsmul, hmP, hpP]
  
  by_cases hXX : X = Xp
  · refine ⟨fun _ => ?_, fun hne => absurd (by rw [h1, hXX, sub_self, mul_zero]) hne⟩
    rw [← hQQ]
    rcases (Point.X_eq_iff (h₁ := hQ) (h₂ := hQp)).mp hXX with h' | h'
    · exfalso
      have : Point.some x y h = 0 := by
        have := hpP
        rw [smul_succ h, hmP, h', add_eq_left] at this
        exact this
      exact Point.some_ne_zero h this
    · rw [h', neg_add_cancel]
  
  have hEp0 : Ep ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hem) (pow_ne_zero _ hep)) (sub_ne_zero.mpr hXX)
  rw [Point.add_of_X_ne hXX] at hQQ
  
  have hsub : Point.some X Y hQ - Point.some Xp Yp hQp = -Point.some x y h := by
    rw [← hmP, ← hpP, smul_succ h]; abel
  rw [sub_eq_of_X_ne hQp hQ hXX, Point.neg_some] at hsub
  obtain ⟨hsx, -⟩ := Point.some.inj hsub
  have hsub' : Point.some Xp Yp hQp - Point.some X Y hQ = Point.some x y h := by
    rw [← hmP, ← hpP, smul_succ h]; abel
  rw [sub_eq_of_X_ne hQ hQp (Ne.symm hXX)] at hsub'
  obtain ⟨hsx', hsy'⟩ := Point.some.inj hsub'
  rw [addX_eq ha₁] at hsx hsx'
  rw [addY_eq ha₁ ha₃] at hsy'
  have hl : W.slope X Xp Y Yp * (X - Xp) = Y - Yp := slope_mul_of_X_ne Y Yp hXX
  have hn : W.slope Xp X Yp (W.negY X Y) * (Xp - X) = Yp + Y :=
    slope_neg_mul ha₁ ha₃ (Ne.symm hXX)
  have hn' : W.slope X Xp Y (W.negY Xp Yp) * (X - Xp) = Y + Yp := slope_neg_mul ha₁ ha₃ hXX
  have hL4 := Ident.odd_Y (hQ_of ha₁ ha₃ hQ) (hQ_of ha₁ ha₃ hQp) hl hn
  rw [hsy', hsx'] at hL4
  have hD := Ident.chord_diff (a₂ := W.a₂) hXX hl hn'
  rw [hsx] at hD
  
  have hA : E2 ^ 2 * Emm = E1 ^ 6 * (4 * Y * y + (x - X) ^ 2 * (Xp - X)) := by
    have : (E2 ^ 2 * Emm - E1 ^ 6 * (4 * Y * y + (x - X) ^ 2 * (Xp - X))) * (E1 * E2 ^ 5) = 0 := by
      linear_combination (E1 * E2 ^ 7) * r_odd2 + (-E1 ^ 4 * E2 ^ 5) * r_cm
        - (2 * E1 ^ 4 * E2 ^ 5 * y) * hY + (-E0 ^ 2 * E1 ^ 3 * E2 ^ 5) * hXp
        + (E0 ^ 2 * E1 * E2 ^ 7 - E0 * E1 ^ 3 * E2 ^ 6 * X + E0 * E1 ^ 3 * E2 ^ 6 * Xp
          + E1 ^ 5 * E2 ^ 5 * X ^ 2 - E1 ^ 5 * E2 ^ 5 * X * Xp - E1 ^ 5 * E2 ^ 5 * X * x
          + E1 ^ 5 * E2 ^ 5 * Xp * x) * hX
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right
      (mul_ne_zero hem (pow_ne_zero _ hep)))
  have hB : E1 ^ 2 * E2m3 = E2 ^ 6 * (4 * Yp * y + (x - Xp) ^ 2 * (Xp - X)) := by
    have : (E1 ^ 2 * E2m3 - E2 ^ 6 * (4 * Yp * y + (x - Xp) ^ 2 * (Xp - X))) *
        (E1 ^ 5 * E2) = 0 := by
      linear_combination (E1 ^ 7 * E2) * r_3 - (E1 ^ 5 * E2 ^ 4) * r_cp
        - (2 * E1 ^ 5 * E2 ^ 4 * y) * hYp + (E1 ^ 5 * E2 ^ 3 * E3 ^ 2) * hX
        + (-E1 ^ 7 * E2 * E3 ^ 2 - E1 ^ 6 * E2 ^ 3 * E3 * X + E1 ^ 6 * E2 ^ 3 * E3 * Xp
          + E1 ^ 5 * E2 ^ 5 * X * Xp - E1 ^ 5 * E2 ^ 5 * X * x - E1 ^ 5 * E2 ^ 5 * Xp ^ 2
          + E1 ^ 5 * E2 ^ 5 * Xp * x) * hXp
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right
      (mul_ne_zero (pow_ne_zero _ hem) hep))
  refine ⟨fun h0 => absurd h0 hEp0, fun _ => ⟨_, _, _, hQQ.symm, ?_, ?_⟩⟩
  · rw [addX_eq ha₁, h1, h4, h3]
    linear_combination (-E1 ^ 4 * E2 ^ 4) * hD
  · rw [addY_eq ha₁ ha₃, h1]
    rw [h3, h4] at r_C
    have hne : (2 * y * (E1 ^ 2 * E2 ^ 2)) ≠ 0 :=
      mul_ne_zero hb (mul_ne_zero (pow_ne_zero _ hem) (pow_ne_zero _ hep))
    have : (2 * (-(W.slope X Xp Y Yp * ((W.slope X Xp Y Yp ^ 2 - W.a₂ - X - Xp) - X) + Y)) *
        (E1 ^ 2 * E2 ^ 2 * (X - Xp)) ^ 3 - Cp) * (2 * y * (E1 ^ 2 * E2 ^ 2)) = 0 := by
      linear_combination E1 ^ 8 * E2 ^ 8 * hL4 - E1 ^ 2 * E2 ^ 2 * r_C
        - 4 * Y ^ 2 * E1 ^ 8 * E2 ^ 2 * hB + 4 * Yp ^ 2 * E1 ^ 2 * E2 ^ 8 * hA
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in

theorem preNormEDS'_odd_ne_zero {c d : F} (hc : c ≠ 0) (k : ℕ) :
    preNormEDS' (0 : F) c d (2 * k + 1) ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | _ | j
  · simp
  · simpa using hc
  · rw [show 2 * (j + 2) + 1 = 2 * (j + 2) + 1 from rfl, preNormEDS'_odd]
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [if_pos (even_two_mul i), if_pos (even_two_mul i)]
      have h1 := ih i (by omega)
      have h2 := ih (i + 1) (by omega)
      rw [show 2 * i + 1 = 2 * i + 1 from rfl] at h1
      rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring] at h2
      rw [show 2 * i + 1 = 2 * i + 1 from rfl, show 2 * i + 3 = 2 * i + 3 from rfl]
      simp only [mul_zero, mul_one, zero_sub, neg_ne_zero]
      exact mul_ne_zero h1 (pow_ne_zero _ h2)
    · have hodd : ¬Even (2 * i + 1) := Nat.not_even_iff_odd.mpr ⟨i, rfl⟩
      rw [if_neg hodd, if_neg hodd]
      have h1 := ih (i + 1) (by omega)
      have h2 := ih (i + 2) (by omega)
      rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring] at h1
      rw [show 2 * (i + 2) + 1 = 2 * i + 1 + 4 by ring] at h2
      simp only [mul_one, mul_zero, sub_zero]
      exact mul_ne_zero h2 (pow_ne_zero _ h1)

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in

theorem eds_eq_zero_of_even (hy : y = 0) {n : ℤ} (hn : Even n) : eds W x y n = 0 := by
  rw [eds, normEDS, if_pos hn, hy]; ring

open scoped Classical in
include h in
omit [NeZero (2 : F)] in

theorem Ψ₃_ne_zero_of_y_eq_zero (hy : y = 0) : W.Ψ₃.eval x ≠ 0 := by
  have hf := hQ_of ha₁ ha₃ h
  rw [hy] at hf
  have hf' : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
    rcases h.2 with h' | h'
    · rw [evalEval_polynomialX, ha₁] at h'
      intro h0; apply h'; rw [h0]; ring
    · rw [evalEval_polynomialY, ha₁, ha₃, hy] at h'
      exact absurd (by ring) h'
  rw [Ψ₃_eval ha₁ ha₃]
  have : Ident.Ψ₃v W.a₂ W.a₄ W.a₆ x =
      (12 * x + 4 * W.a₂) * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) -
        (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
    unfold Ident.Ψ₃v; ring
  rw [this, ← hf, zero_pow two_ne_zero, mul_zero, zero_sub, neg_ne_zero]
  exact pow_ne_zero _ hf'

open scoped Classical in
include h in
omit [NeZero (2 : F)] in

theorem eds_ne_zero_of_odd (hy : y = 0) (k : ℕ) : eds W x y (2 * k + 1) ≠ 0 := by
  have hc := Ψ₃_ne_zero_of_y_eq_zero ha₁ ha₃ h hy
  have hodd : ¬Even (2 * (k : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
  rw [eds, normEDS, if_neg hodd, mul_one, hy, mul_zero,
    show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, preNormEDS_ofNat]
  simpa using preNormEDS'_odd_ne_zero hc k

open scoped Classical in
omit [NeZero (2 : F)] in

theorem good_of_y_eq_zero (hy : y = 0) (n : ℕ) : Good h n := by
  have h2P : 2 • Point.some x y h = 0 := by
    rw [two_nsmul, Point.add_self_of_Y_eq]
    rw [negY_eq ha₁ ha₃, hy, neg_zero]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine good_of_eq_zero h (eds_eq_zero_of_even hy ⟨k, by push_cast; ring⟩) ?_
    rw [mul_nsmul, h2P, smul_zero]
  · have hne := eds_ne_zero_of_odd ha₁ ha₃ h hy k
    refine ⟨fun h0 => absurd (by exact h0) hne, fun _ => ⟨x, y, h, ?_, ?_, ?_⟩⟩
    · rw [succ_nsmul, mul_nsmul, h2P, smul_zero, zero_add]
    · have e1 : eds W x y (((2 * k + 1 : ℕ) : ℤ) + 1) = 0 :=
        eds_eq_zero_of_even hy ⟨k + 1, by push_cast; ring⟩
      rw [e1, zero_mul, sub_zero]
    · rw [hy, edsC, complEDS₂, if_neg (Int.not_even_iff_odd.mpr ⟨k, by push_cast; ring⟩)]; ring

open scoped Classical in

theorem good (n : ℕ) : Good h n := by
  by_cases hy : y = 0
  · exact good_of_y_eq_zero ha₁ ha₃ h hy n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | _ | _ | n
  · exact good_zero h
  · exact good_one h
  · exact good_two ha₁ ha₃ h hy
  · exact good_three ha₁ ha₃ h hy
  · rcases Nat.even_or_odd' (n + 4) with ⟨m, hm | hm⟩
    · rw [hm]
      exact good_even ha₁ ha₃ h hy m (by omega) (ih _ (by omega)) (ih _ (by omega))
        (ih _ (by omega))
    · rw [hm]
      exact good_odd ha₁ ha₃ h hy m (by omega) (ih _ (by omega)) (ih _ (by omega))
        (ih _ (by omega)) (ih _ (by omega))

open scoped Classical in

theorem smul_eq_zero_iff_eds (n : ℕ) : n • Point.some x y h = 0 ↔ eds W x y n = 0 :=
  (good ha₁ ha₃ h n).smul_eq_zero_iff

end main

end Iut.Torsion

namespace Iut.Torsion

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K] [NeZero (2 : K)] {W : Affine K} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)

section univariate

include ha₁ ha₃

open scoped Classical in
omit [NeZero (2 : K)] in
theorem Ψ₂Sq_eval (x : K) :
    W.Ψ₂Sq.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  simp only [Ψ₂Sq, b₂, b₄, b₆, ha₁, ha₃, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

variable {x y : K} (h : W.Nonsingular x y)
include h

open scoped Classical in
theorem Ψ₂Sq_eval_eq : W.Ψ₂Sq.eval x = (2 * y) ^ 2 := by
  rw [Ψ₂Sq_eval ha₁ ha₃, ← hQ_of ha₁ ha₃ h]; ring

open scoped Classical in
theorem preΨ_eval (n : ℤ) :
    (W.preΨ n).eval x = preNormEDS ((2 * y) ^ 4) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n := by
  rw [preΨ, ← coe_evalRingHom, map_preNormEDS, coe_evalRingHom, eval_pow, Ψ₂Sq_eval_eq ha₁ ha₃ h,
    ← pow_mul]

open scoped Classical in
theorem eds_sq_eq (n : ℤ) : eds W x y n ^ 2 = (W.ΨSq n).eval x := by
  rw [eds, normEDS, ΨSq, eval_mul, eval_pow, preΨ_eval ha₁ ha₃ h, mul_pow, ite_pow, one_pow,
    apply_ite (eval x), eval_one, Ψ₂Sq_eval_eq ha₁ ha₃ h]

open scoped Classical in
theorem eds_succ_mul_pred (n : ℤ) : eds W x y (n + 1) * eds W x y (n - 1) =
    (W.preΨ (n + 1) * W.preΨ (n - 1) * if Even n then 1 else W.Ψ₂Sq).eval x := by
  simp only [eds, normEDS, eval_mul, preΨ_eval ha₁ ha₃ h, apply_ite (eval x), eval_one,
    Ψ₂Sq_eval_eq ha₁ ha₃ h, Int.even_add_one, Int.even_sub_one]
  split_ifs <;> ring

open scoped Classical in
theorem Φ_eval (n : ℤ) :
    (W.Φ n).eval x = x * (W.ΨSq n).eval x - eds W x y (n + 1) * eds W x y (n - 1) := by
  rw [WeierstrassCurve.Φ, eval_sub, eval_mul, eval_X, eds_succ_mul_pred ha₁ ha₃ h]

open scoped Classical in
theorem smul_eq_zero_iff_ΨSq (n : ℕ) :
    n • Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0 := by
  rw [smul_eq_zero_iff_eds ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, pow_eq_zero_iff two_ne_zero]

open scoped Classical in
theorem smul_eq_of_ΨSq_ne_zero (n : ℕ) (hne : (W.ΨSq n).eval x ≠ 0) :
    ∃ (X Y : K) (hXY : W.Nonsingular X Y), n • Point.some x y h = Point.some X Y hXY ∧
      X * (W.ΨSq n).eval x = (W.Φ n).eval x := by
  have he : eds W x y n ≠ 0 := by
    intro h0; apply hne; rw [← eds_sq_eq ha₁ ha₃ h, h0]; ring
  obtain ⟨X, Y, hXY, hn, hX, -⟩ := (good ha₁ ha₃ h n).2 he
  refine ⟨X, Y, hXY, hn, ?_⟩
  rw [Φ_eval ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, hX]

end univariate

end Iut.Torsion

namespace Mo275852

open Polynomial

section Alg

variable {K : Type*} [Field K]

theorem alg_add {L dL x1 x2 u1 u2 m1 m2 du1 du2 k : K} (h2 : (2 : K) ≠ 0) (hL : L ≠ 0)
    (hx : x1 ≠ x2) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (R1 : L * u1 ^ 2 = x1 ^ 3 - x1) (R2 : L * u2 ^ 2 = x2 ^ 3 - x2)
    (hk : k = (u1 - u2) / (x1 - x2))
    (hdu1 : 2 * L * u1 * du1 = (3 * x1 ^ 2 - 1) * (m1 * u1) - dL * u1 ^ 2)
    (hdu2 : 2 * L * u2 * du2 = (3 * x2 ^ 2 - 1) * (m2 * u2) - dL * u2 ^ 2) :
    dL * k ^ 2 + 2 * L * k * ((du1 - du2) / (x1 - x2) - k * (m1 * u1 - m2 * u2) / (x1 - x2))
        - m1 * u1 - m2 * u2
      = (m1 + m2) * (-(k * (L * k ^ 2 - x1 - x2 - x1) + u1)) := by
  have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have e1 : du1 = ((3 * x1 ^ 2 - 1) * m1 - dL * u1) / (2 * L) := by
    rw [eq_div_iff (mul_ne_zero h2 hL)]
    apply mul_left_cancel₀ hu1
    linear_combination hdu1
  have e2 : du2 = ((3 * x2 ^ 2 - 1) * m2 - dL * u2) / (2 * L) := by
    rw [eq_div_iff (mul_ne_zero h2 hL)]
    apply mul_left_cancel₀ hu2
    linear_combination hdu2
  subst hk e1 e2
  linear_combination (norm := (field_simp; ring))
    ((m1 - m2) * (u1 - u2) / (x1 - x2) ^ 3) * R2 - ((m1 - m2) * (u1 - u2) / (x1 - x2) ^ 3) * R1

theorem alg_three {L x1 x2 u1 u2 k : K} (hx : x1 ≠ x2)
    (R1 : L * u1 ^ 2 = x1 ^ 3 - x1) (R2 : L * u2 ^ 2 = x2 ^ 3 - x2)
    (hk : k = (u1 - u2) / (x1 - x2)) :
    (x1 - x2) ^ 2 * (L * k ^ 2 - x1 - x2) ^ 2 - 2 * (x1 * x2 - 1) * (x1 + x2) * (L * k ^ 2 - x1 - x2)
      + (x1 * x2 + 1) ^ 2 = 0 := by
  have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  subst hk
  linear_combination (norm := (field_simp; ring))
    (-(-L * u1 ^ 2 + 4 * L * u1 * u2 - 6 * L * u2 ^ 2 + x1 ^ 3 - x1 + 2 * x2 ^ 3 - 2 * x2)
        / (x1 - x2) ^ 2) * R1
    + ((-4 * L * u1 * u2 + L * u2 ^ 2 + 4 * x1 ^ 3 - 4 * x1 - x2 ^ 3 + x2) / (x1 - x2) ^ 2) * R2

theorem alg_dbl {L dL x1 u1 m1 du1 k : K} (h2 : (2 : K) ≠ 0) (hL : L ≠ 0) (hu1 : u1 ≠ 0)
    (hk : k = (3 * x1 ^ 2 - 1) / (2 * L * u1))
    (hdu1 : 2 * L * u1 * du1 = (3 * x1 ^ 2 - 1) * (m1 * u1) - dL * u1 ^ 2) :
    dL * k ^ 2 + 2 * L * k *
        ((6 * x1 * (m1 * u1) * (2 * L * u1) - (3 * x1 ^ 2 - 1) * (2 * (dL * u1 + L * du1)))
          / (2 * L * u1) ^ 2)
        - 2 * (m1 * u1)
      = (2 * m1) * (-(k * (L * k ^ 2 - 2 * x1 - x1) + u1)) := by
  have e1 : du1 = ((3 * x1 ^ 2 - 1) * m1 - dL * u1) / (2 * L) := by
    rw [eq_div_iff (mul_ne_zero h2 hL)]
    apply mul_left_cancel₀ hu1
    linear_combination hdu1
  subst hk e1
  field_simp
  ring

end Alg

structure IsDer {K : Type*} [Field K] (D : K → K) : Prop where
  add : ∀ x y, D (x + y) = D x + D y
  mul : ∀ x y, D (x * y) = x * D y + y * D x

namespace IsDer

variable {K : Type*} [Field K] {D : K → K} (hD : IsDer D)
include hD

theorem zero : D 0 = 0 := by
  have h := hD.add 0 0
  rw [add_zero] at h
  linear_combination -h

theorem one : D 1 = 0 := by
  have h := hD.mul 1 1
  rw [mul_one] at h
  linear_combination -h

theorem neg (x : K) : D (-x) = -D x := by
  have h := hD.add x (-x)
  rw [add_neg_cancel, hD.zero] at h
  linear_combination -h

theorem sub (x y : K) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, hD.add, hD.neg]; ring

theorem two : D 2 = 0 := by
  have h := hD.add 1 1
  rw [hD.one, one_add_one_eq_two] at h
  linear_combination h

theorem three : D 3 = 0 := by
  have h := hD.add 2 1
  rw [hD.one, hD.two, two_add_one_eq_three] at h
  linear_combination h

theorem sq (x : K) : D (x ^ 2) = 2 * x * D x := by
  rw [pow_two, hD.mul]; ring

theorem cube (x : K) : D (x ^ 3) = 3 * x ^ 2 * D x := by
  rw [show x ^ 3 = x ^ 2 * x by ring, hD.mul, hD.sq]; ring

theorem div (x y : K) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  have h := hD.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  obtain ⟨w, hw⟩ : ∃ w, w = D (x / y) := ⟨_, rfl⟩
  rw [← hw] at h ⊢
  rw [eq_div_iff (pow_ne_zero 2 hy), h]
  field_simp
  ring

end IsDer

section Der

variable {F : Type*} [Field F]

noncomputable def dfun (f : RatFunc F) : RatFunc F :=
  (algebraMap F[X] (RatFunc F) (derivative f.num) * algebraMap F[X] (RatFunc F) f.denom
    - algebraMap F[X] (RatFunc F) f.num * algebraMap F[X] (RatFunc F) (derivative f.denom))
    / (algebraMap F[X] (RatFunc F) f.denom) ^ 2

theorem dfun_mk (n d : F[X]) (hd : d ≠ 0) :
    dfun (algebraMap F[X] (RatFunc F) n / algebraMap F[X] (RatFunc F) d) =
    (algebraMap F[X] (RatFunc F) (derivative n) * algebraMap F[X] (RatFunc F) d
      - algebraMap F[X] (RatFunc F) n * algebraMap F[X] (RatFunc F) (derivative d))
      / (algebraMap F[X] (RatFunc F) d) ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : RatFunc F,
      f = algebraMap F[X] (RatFunc F) n / algebraMap F[X] (RatFunc F) d := ⟨_, rfl⟩
  rw [← hf]
  have hd' : algebraMap F[X] (RatFunc F) d ≠ 0 := RatFunc.algebraMap_ne_zero hd
  have hM : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have e : f.num * d = n * f.denom := by
    apply RatFunc.algebraMap_injective F
    have h1 : algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom
        = algebraMap F[X] (RatFunc F) n / algebraMap F[X] (RatFunc F) d :=
      (RatFunc.num_div_denom f).trans hf
    rw [div_eq_div_iff hM hd'] at h1
    rw [map_mul, map_mul]
    exact h1
  have e' := congrArg derivative e
  simp only [derivative_mul] at e'
  have E := congrArg (algebraMap F[X] (RatFunc F)) e
  have E' := congrArg (algebraMap F[X] (RatFunc F)) e'
  simp only [map_mul, map_add] at E E'
  unfold dfun
  rw [div_eq_div_iff (pow_ne_zero 2 hM) (pow_ne_zero 2 hd')]
  linear_combination (algebraMap F[X] (RatFunc F) d * algebraMap F[X] (RatFunc F) f.denom) * E'
    - (algebraMap F[X] (RatFunc F) (derivative f.denom) * algebraMap F[X] (RatFunc F) d
      + algebraMap F[X] (RatFunc F) (derivative d) * algebraMap F[X] (RatFunc F) f.denom) * E

theorem dfun_algebraMap (n : F[X]) :
    dfun (algebraMap F[X] (RatFunc F) n) = algebraMap F[X] (RatFunc F) (derivative n) := by
  have h := dfun_mk n 1 one_ne_zero
  simpa using h

theorem dfun_zero : dfun (0 : RatFunc F) = 0 := by
  have h := dfun_algebraMap (0 : F[X])
  simpa using h

theorem dfun_add (x y : RatFunc F) : dfun (x + y) = dfun x + dfun y := by
  have hx := RatFunc.num_div_denom x
  have hy := RatFunc.num_div_denom y
  have hdx : algebraMap F[X] (RatFunc F) x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hdy : algebraMap F[X] (RatFunc F) y.denom ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have hxy : x + y = algebraMap F[X] (RatFunc F) (x.num * y.denom + y.num * x.denom)
      / algebraMap F[X] (RatFunc F) (x.denom * y.denom) := by
    calc x + y = algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom
          + algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom := by
            rw [hx, hy]
      _ = _ := by
            simp only [map_add, map_mul]
            field_simp
  rw [hxy, dfun_mk _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)]
  unfold dfun
  simp only [derivative_add, derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem dfun_mul (x y : RatFunc F) : dfun (x * y) = x * dfun y + y * dfun x := by
  have hx := RatFunc.num_div_denom x
  have hy := RatFunc.num_div_denom y
  have hdx : algebraMap F[X] (RatFunc F) x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hdy : algebraMap F[X] (RatFunc F) y.denom ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have hxy : x * y = algebraMap F[X] (RatFunc F) (x.num * y.num)
      / algebraMap F[X] (RatFunc F) (x.denom * y.denom) := by
    calc x * y = (algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom)
          * (algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom) := by
            rw [hx, hy]
      _ = _ := by
            simp only [map_mul]
            field_simp
  rw [hxy, dfun_mk _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)]
  have hx2 : x = algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom := hx.symm
  have hy2 : y = algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom := hy.symm
  have hr : x * dfun y + y * dfun x =
      (algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom) * dfun y
      + (algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom) * dfun x := by
    rw [hx, hy]
  rw [hr]
  unfold dfun
  simp only [derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem dfun_isDer : IsDer (dfun (F := F)) := ⟨dfun_add, dfun_mul⟩

end Der

section PthPower

variable (p : ℕ) [Fact p.Prime]

theorem exists_pow_of_dfun_eq_zero (f : RatFunc (ZMod p)) (h : dfun f = 0) :
    ∃ n d : (ZMod p)[X], d ≠ 0 ∧ IsCoprime n d ∧
      f = (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) n
        / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) d) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hM : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have h0 : derivative f.num * f.denom = f.num * derivative f.denom := by
    apply RatFunc.algebraMap_injective (ZMod p)
    rw [dfun, div_eq_zero_iff] at h
    rcases h with h | h
    · rw [map_mul, map_mul]
      exact sub_eq_zero.mp h
    · exact absurd h (pow_ne_zero 2 hM)
  have hcop : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
  have hdvd : f.denom ∣ derivative f.denom := by
    have h1 : f.denom ∣ f.num * derivative f.denom := ⟨derivative f.num, by rw [← h0]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hd0 : derivative f.denom = 0 := by
    by_contra hne
    have hlt := Polynomial.degree_derivative_lt f.denom_ne_zero
    exact hne (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt)
  have hn0 : derivative f.num = 0 := by
    rw [hd0, mul_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right f.denom_ne_zero
  have e1 : f.num = (contract p f.num) ^ p := by
    rw [← ZMod.expand_card, expand_contract p hn0 hp]
  have e2 : f.denom = (contract p f.denom) ^ p := by
    rw [← ZMod.expand_card, expand_contract p hd0 hp]
  refine ⟨contract p f.num, contract p f.denom, ?_, ?_, ?_⟩
  · intro h3
    rw [h3, zero_pow hp] at e2
    exact f.denom_ne_zero e2
  · have h4 : IsCoprime ((contract p f.num) ^ p) ((contract p f.denom) ^ p) := by
      rw [← e1, ← e2]; exact hcop
    exact (IsCoprime.pow_iff (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hp)).mp h4
  · rw [div_pow, ← map_pow, ← map_pow, ← e1, ← e2]
    exact (RatFunc.num_div_denom f).symm

end PthPower

end Mo275852

namespace Mo275852

open Polynomial

noncomputable def tX (F : Type*) [Field F] : RatFunc F := algebraMap F[X] (RatFunc F) X


section PolyStage

variable (p a : ℕ) [Fact p.Prime]

theorem poly_stage (hpa : p = a ^ 2 + 1) (hp2 : p ≠ 2) (Ψ Φ : (ZMod p)[X])
    (hΨdeg : Ψ.natDegree ≤ a ^ 2 - 1) (hΦdeg : Φ.natDegree ≤ a ^ 2)
    (h0 : ∀ x₀ ∈ ({0, 1, -1} : Finset (ZMod p)), Ψ.eval x₀ = 0 ∧ Φ.eval x₀ ≠ 0)
    (hgen : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Φ
        = -(tX (ZMod p)) * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Ψ ∨
      ∃ ξ₃ : RatFunc (ZMod p), dfun ξ₃ = 0 ∧
        (tX (ZMod p) * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Ψ
            + algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Φ) ^ 2 * ξ₃ ^ 2
          - 2 * (-(tX (ZMod p)) * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Φ
              - algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Ψ)
            * (-(tX (ZMod p)) * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Ψ
              + algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Φ) * ξ₃
          + (-(tX (ZMod p)) * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Φ
              + algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Ψ) ^ 2 = 0) :
    ∀ x₀ : ZMod p,
      Ψ.eval x₀ * ((x₀ ^ 2 + 1) ^ 2 * Ψ.eval x₀ + 4 * (x₀ ^ 3 - x₀) * Φ.eval x₀) = 0 := by
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hF : ∀ z : ZMod p, z ^ p = z := ZMod.pow_card
  have hone := h0 1 (by simp)
  have hA : X * Ψ + Φ ≠ 0 := by
    intro h
    have h1 := congrArg (eval 1) h
    simp only [eval_add, eval_mul, eval_X, eval_zero, hone.1] at h1
    exact hone.2 (by linear_combination h1)
  have hC : -X * Φ + Ψ ≠ 0 := by
    intro h
    have h1 := congrArg (eval 1) h
    simp only [eval_add, eval_mul, eval_neg, eval_X, eval_zero, hone.1] at h1
    exact hone.2 (by linear_combination -h1)
  rcases hgen with hdeg | ⟨ξ₃, hd, hid⟩
  · exfalso
    apply hA
    apply RatFunc.algebraMap_injective (ZMod p)
    rw [map_add, map_mul, map_zero, hdeg, tX]
    ring
  · obtain ⟨n, d, hd0, hcop, hξ⟩ := exists_pow_of_dfun_eq_zero p ξ₃ hd
    have hdK : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) d ≠ 0 := RatFunc.algebraMap_ne_zero hd0
    have hpoly : (X * Ψ + Φ) ^ 2 * (n ^ p) ^ 2 - 2 * (-X * Φ - Ψ) * (-X * Ψ + Φ) * (n ^ p * d ^ p)
        + (-X * Φ + Ψ) ^ 2 * (d ^ p) ^ 2 = 0 := by
      apply RatFunc.algebraMap_injective (ZMod p)
      rw [hξ, tX] at hid
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_zero, map_ofNat]
      rw [div_pow] at hid
      have hdp : (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) d) ^ p ≠ 0 := pow_ne_zero p hdK
      linear_combination (norm := (field_simp; ring))
        ((algebraMap (ZMod p)[X] (RatFunc (ZMod p)) d) ^ p) ^ 2 * hid
    have hn_dvd : n ^ p ∣ (-X * Φ + Ψ) ^ 2 := by
      have h1 : n ^ p ∣ (-X * Φ + Ψ) ^ 2 * (d ^ p) ^ 2 :=
        ⟨-((X * Ψ + Φ) ^ 2 * n ^ p) + 2 * (-X * Φ - Ψ) * (-X * Ψ + Φ) * d ^ p, by
          linear_combination hpoly⟩
      have c1 : IsCoprime (n ^ p) d := hcop.pow_left
      have c2 : IsCoprime (n ^ p) (d ^ p) := c1.pow_right
      have c3 : IsCoprime (n ^ p) ((d ^ p) ^ 2) := c2.pow_right
      exact c3.dvd_of_dvd_mul_right h1
    have hd_dvd : d ^ p ∣ (X * Ψ + Φ) ^ 2 := by
      have h1 : d ^ p ∣ (X * Ψ + Φ) ^ 2 * (n ^ p) ^ 2 :=
        ⟨2 * (-X * Φ - Ψ) * (-X * Ψ + Φ) * n ^ p - (-X * Φ + Ψ) ^ 2 * d ^ p, by
          linear_combination hpoly⟩
      have c1 : IsCoprime (d ^ p) n := hcop.symm.pow_left
      have c2 : IsCoprime (d ^ p) (n ^ p) := c1.pow_right
      have c3 : IsCoprime (d ^ p) ((n ^ p) ^ 2) := c2.pow_right
      exact c3.dvd_of_dvd_mul_right h1
    have hXΨ : (X * Ψ).natDegree ≤ a ^ 2 := by
      have h1 := natDegree_mul_le (p := (X : (ZMod p)[X])) (q := Ψ)
      have h2 : (X : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X_le
      have ha : 1 ≤ a ^ 2 := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h; subst hpa; exact absurd hp (by norm_num)
        · exact Nat.one_le_pow _ _ h
      omega
    have hXΦ : (-X * Φ).natDegree ≤ a ^ 2 + 1 := by
      have h1 := natDegree_mul_le (p := (-X : (ZMod p)[X])) (q := Φ)
      have h2 : (-X : (ZMod p)[X]).natDegree ≤ 1 := by rw [natDegree_neg]; exact natDegree_X_le
      omega
    have hAdeg : ((X * Ψ + Φ) ^ 2).natDegree ≤ 2 * a ^ 2 := by
      have h1 : (X * Ψ + Φ).natDegree ≤ a ^ 2 :=
        natDegree_add_le_of_degree_le hXΨ hΦdeg
      have h2 := natDegree_pow_le (p := X * Ψ + Φ) (n := 2)
      omega
    have hCdeg : ((-X * Φ + Ψ) ^ 2).natDegree ≤ 2 * (a ^ 2 + 1) := by
      have h1 : (-X * Φ + Ψ).natDegree ≤ a ^ 2 + 1 :=
        natDegree_add_le_of_degree_le hXΦ (by omega)
      have h2 := natDegree_pow_le (p := -X * Φ + Ψ) (n := 2)
      omega
    have hndeg : n.natDegree ≤ 2 := by
      have h1 := natDegree_le_of_dvd hn_dvd (pow_ne_zero 2 hC)
      rw [natDegree_pow] at h1
      have h2 : p * n.natDegree ≤ p * 2 := by omega
      exact Nat.le_of_mul_le_mul_left h2 hp.pos
    have hddeg : d.natDegree ≤ 1 := by
      have h1 := natDegree_le_of_dvd hd_dvd (pow_ne_zero 2 hA)
      rw [natDegree_pow] at h1
      by_contra hcon
      have h2 : p * 2 ≤ p * d.natDegree := Nat.mul_le_mul_left p (by omega)
      omega
    have hq : n + X * d = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (n + X * d)
        ({0, 1, -1} : Finset (ZMod p))
      · intro x₀ hx₀
        obtain ⟨hΨ0, hΦ0⟩ := h0 x₀ hx₀
        have hev := congrArg (eval x₀) hpoly
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_zero,
          eval_ofNat, hΨ0, hF] at hev
        have h5 : (Φ.eval x₀) ^ 2 * (n.eval x₀ + x₀ * d.eval x₀) ^ 2 = 0 := by
          linear_combination hev
        rcases mul_eq_zero.mp h5 with h6 | h6
        · exact absurd ((pow_eq_zero_iff (two_ne_zero)).mp h6) hΦ0
        · have h7 := (pow_eq_zero_iff (two_ne_zero)).mp h6
          simp only [eval_add, eval_mul, eval_X]
          exact h7
      · have h2z : (2 : ZMod p) ≠ 0 := by
          intro h
          have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
          rw [ZMod.natCast_eq_zero_iff] at h1
          have := Nat.le_of_dvd (by norm_num) h1
          have := hp.two_le
          omega
        have hc : ({0, 1, -1} : Finset (ZMod p)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]
            intro h
            apply h2z
            linear_combination h
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact zero_ne_one h
            · have : (1 : ZMod p) = 0 := by linear_combination h
              exact one_ne_zero this
        rw [hc]
        have h1 : (X * d).natDegree ≤ 2 := by
          have h3 := natDegree_mul_le (p := (X : (ZMod p)[X])) (q := d)
          have h4 : (X : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X_le
          omega
        have h3 : (n + X * d).natDegree ≤ 2 := natDegree_add_le_of_degree_le hndeg h1
        omega
    have hn : n = -(X * d) := by linear_combination hq
    have e2 : (-(X * d)) ^ p = -(X ^ p * d ^ p) := by
      rw [Odd.neg_pow hodd, mul_pow]
    rw [hn, e2] at hpoly
    have hfin : (d ^ p) ^ 2 * ((X * Ψ + Φ) ^ 2 * (X ^ p) ^ 2
        + 2 * (-X * Φ - Ψ) * (-X * Ψ + Φ) * X ^ p + (-X * Φ + Ψ) ^ 2) = 0 := by
      linear_combination hpoly
    have hfin2 := (mul_eq_zero.mp hfin).resolve_left (pow_ne_zero 2 (pow_ne_zero p hd0))
    intro x₀
    have hev := congrArg (eval x₀) hfin2
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_zero,
      eval_ofNat, hF] at hev
    linear_combination hev

end PolyStage


end Mo275852

namespace Mo275852

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

def Wc (F : Type*) [Field F] : Affine F := ⟨0, 0, 0, -1, 0⟩

section Basic

variable {F : Type*} [Field F]

theorem Wc_a₁ : (Wc F).a₁ = 0 := rfl
theorem Wc_a₂ : (Wc F).a₂ = 0 := rfl
theorem Wc_a₃ : (Wc F).a₃ = 0 := rfl
theorem Wc_a₄ : (Wc F).a₄ = -1 := rfl
theorem Wc_a₆ : (Wc F).a₆ = 0 := rfl

theorem Wc_equation (x y : F) : (Wc F).Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [Affine.equation_iff, Wc_a₁, Wc_a₂, Wc_a₃, Wc_a₄, Wc_a₆]
  constructor <;> intro h <;> linear_combination h

theorem Wc_nonsingular (h2 : (2 : F) ≠ 0) {x y : F} (h : y ^ 2 = x ^ 3 - x) :
    (Wc F).Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  refine ⟨(Wc_equation x y).mpr h, ?_⟩
  rw [Wc_a₁, Wc_a₂, Wc_a₃, Wc_a₄]
  by_cases hy : y = 0
  · left
    intro h3
    have hx : x * (x ^ 2 - 1) = 0 := by
      have : x ^ 3 - x = 0 := by rw [← h, hy]; ring
      linear_combination this
    have h3' : 3 * x ^ 2 = 1 := by linear_combination -h3
    rcases mul_eq_zero.mp hx with h0 | h1
    · rw [h0] at h3'
      norm_num at h3'
    · apply h2
      linear_combination h3' - 3 * h1
  · right
    intro h3
    apply hy
    have : (2 : F) * y = 0 := by linear_combination h3
    exact (mul_eq_zero.mp this).resolve_left h2

theorem some_congr {W : Affine F} {x y x' y' : F} (h : W.Nonsingular x y) (hx : x = x')
    (hy : y = y') : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

end Basic

section Twist

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NeZero (2 : L)]
  {D : K → K} (hD : IsDer D) {lam : K} {s : L} (hs : s ^ 2 = algebraMap K L lam)

include hs in
omit [NeZero (2 : L)] in
theorem tw_rel {ξ υ : K}
    (h : (Wc L).Nonsingular (algebraMap K L ξ) (s * algebraMap K L υ)) :
    lam * υ ^ 2 = ξ ^ 3 - ξ := by
  have he := (Wc_equation _ _).mp h.1
  apply (algebraMap K L).injective
  rw [map_mul, map_pow, map_sub, map_pow, ← hs]
  linear_combination he

omit [NeZero (2 : L)] in
theorem two_ne_zero_base (h2 : (2 : L) ≠ 0) : (2 : K) ≠ 0 := by
  intro h
  apply h2
  have h3 := congrArg (algebraMap K L) h
  rw [map_ofNat, map_zero] at h3
  exact h3

open scoped Classical in
include hD hs in
theorem tw_add (hlam : lam ≠ 0) {ξ₁ υ₁ ξ₂ υ₂ m₁ m₂ : K}
    (h₁ : (Wc L).Nonsingular (algebraMap K L ξ₁) (s * algebraMap K L υ₁))
    (h₂ : (Wc L).Nonsingular (algebraMap K L ξ₂) (s * algebraMap K L υ₂))
    (hυ₁ : υ₁ ≠ 0) (hυ₂ : υ₂ ≠ 0) (hne : ξ₁ ≠ ξ₂)
    (M₁ : D ξ₁ = m₁ * υ₁) (M₂ : D ξ₂ = m₂ * υ₂) :
    ∃ (ξ₃ υ₃ : K) (h₃ : (Wc L).Nonsingular (algebraMap K L ξ₃) (s * algebraMap K L υ₃)),
      Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ ∧ D ξ₃ = (m₁ + m₂) * υ₃ ∧
      (ξ₁ - ξ₂) ^ 2 * ξ₃ ^ 2 - 2 * (ξ₁ * ξ₂ - 1) * (ξ₁ + ξ₂) * ξ₃ + (ξ₁ * ξ₂ + 1) ^ 2 = 0 := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_base (L := L) (NeZero.ne 2)
  have R₁ := tw_rel hs h₁
  have R₂ := tw_rel hs h₂
  obtain ⟨k, hk⟩ : ∃ k : K, k = (υ₁ - υ₂) / (ξ₁ - ξ₂) := ⟨_, rfl⟩
  have hneL : algebraMap K L ξ₁ ≠ algebraMap K L ξ₂ :=
    fun h => hne ((algebraMap K L).injective h)
  have hsl : (Wc L).slope (algebraMap K L ξ₁) (algebraMap K L ξ₂) (s * algebraMap K L υ₁)
      (s * algebraMap K L υ₂) = s * algebraMap K L k := by
    rw [slope_of_X_ne hneL, hk, map_div₀, map_sub, map_sub]
    ring
  have hX : (Wc L).addX (algebraMap K L ξ₁) (algebraMap K L ξ₂)
      ((Wc L).slope (algebraMap K L ξ₁) (algebraMap K L ξ₂) (s * algebraMap K L υ₁)
        (s * algebraMap K L υ₂)) = algebraMap K L (lam * k ^ 2 - ξ₁ - ξ₂) := by
    rw [hsl, Iut.Torsion.addX_eq (W := Wc L) Wc_a₁, Wc_a₂]
    simp only [map_sub, map_mul, map_pow]
    linear_combination (algebraMap K L k) ^ 2 * hs
  have hY : (Wc L).addY (algebraMap K L ξ₁) (algebraMap K L ξ₂) (s * algebraMap K L υ₁)
      ((Wc L).slope (algebraMap K L ξ₁) (algebraMap K L ξ₂) (s * algebraMap K L υ₁)
        (s * algebraMap K L υ₂))
      = s * algebraMap K L (-(k * ((lam * k ^ 2 - ξ₁ - ξ₂) - ξ₁) + υ₁)) := by
    rw [hsl, Iut.Torsion.addY_eq (W := Wc L) Wc_a₁ Wc_a₃, Wc_a₂]
    simp only [map_neg, map_add, map_sub, map_mul, map_pow]
    linear_combination (-s * (algebraMap K L k) ^ 3) * hs
  obtain ⟨h₃, e₃⟩ := some_congr (nonsingular_add h₁ h₂ fun hxy => hneL hxy.left) hX hY
  refine ⟨lam * k ^ 2 - ξ₁ - ξ₂, -(k * ((lam * k ^ 2 - ξ₁ - ξ₂) - ξ₁) + υ₁), h₃, ?_, ?_, ?_⟩
  · rw [Point.add_of_X_ne hneL]
    exact e₃
  · have hdu₁ : 2 * lam * υ₁ * D υ₁ = (3 * ξ₁ ^ 2 - 1) * (m₁ * υ₁) - D lam * υ₁ ^ 2 := by
      have h := congrArg D R₁
      rw [hD.mul, hD.sq, hD.sub, hD.cube, M₁] at h
      linear_combination h
    have hdu₂ : 2 * lam * υ₂ * D υ₂ = (3 * ξ₂ ^ 2 - 1) * (m₂ * υ₂) - D lam * υ₂ ^ 2 := by
      have h := congrArg D R₂
      rw [hD.mul, hD.sq, hD.sub, hD.cube, M₂] at h
      linear_combination h
    have hDk : D k = (D υ₁ - D υ₂) / (ξ₁ - ξ₂) - k * (m₁ * υ₁ - m₂ * υ₂) / (ξ₁ - ξ₂) := by
      have hx' : ξ₁ - ξ₂ ≠ 0 := sub_ne_zero.mpr hne
      rw [hk, hD.div _ _ hx', hD.sub, hD.sub, M₁, M₂]
      field_simp
    have hD3 : D (lam * k ^ 2 - ξ₁ - ξ₂)
        = D lam * k ^ 2 + 2 * lam * k * D k - m₁ * υ₁ - m₂ * υ₂ := by
      rw [hD.sub, hD.sub, hD.mul, hD.sq, M₁, M₂]
      ring
    rw [hD3, hDk]
    have key := alg_add (dL := D lam) h2K hlam hne hυ₁ hυ₂ R₁ R₂ hk hdu₁ hdu₂
    linear_combination key
  · exact alg_three hne R₁ R₂ hk

open scoped Classical in
include hD hs in
theorem tw_dbl (hlam : lam ≠ 0) {ξ υ m : K}
    (h : (Wc L).Nonsingular (algebraMap K L ξ) (s * algebraMap K L υ))
    (hυ : υ ≠ 0) (M : D ξ = m * υ) :
    ∃ (ξ₃ υ₃ : K) (h₃ : (Wc L).Nonsingular (algebraMap K L ξ₃) (s * algebraMap K L υ₃)),
      Point.some _ _ h + Point.some _ _ h = Point.some _ _ h₃ ∧ D ξ₃ = (2 * m) * υ₃ := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_base (L := L) (NeZero.ne 2)
  have R := tw_rel hs h
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    have h1 : algebraMap K L lam = 0 := by rw [← hs]; ring
    exact hlam ((_root_.map_eq_zero _).mp h1)
  obtain ⟨k, hk⟩ : ∃ k : K, k = (3 * ξ ^ 2 - 1) / (2 * lam * υ) := ⟨_, rfl⟩
  have hden : 2 * lam * υ ≠ 0 := mul_ne_zero (mul_ne_zero h2K hlam) hυ
  have hy0 : s * algebraMap K L υ ≠ 0 := mul_ne_zero hs0 ((_root_.map_ne_zero _).mpr hυ)
  have hkK : k * (2 * lam * υ) = 3 * ξ ^ 2 - 1 := by
    rw [hk, div_mul_cancel₀ _ hden]
  have hkL : algebraMap K L k * (2 * algebraMap K L lam * algebraMap K L υ)
      = 3 * (algebraMap K L ξ) ^ 2 - 1 := by
    have h1 := congrArg (algebraMap K L) hkK
    simpa only [map_mul, map_sub, map_pow, map_one, map_ofNat] using h1
  have hyne : s * algebraMap K L υ ≠ (Wc L).negY (algebraMap K L ξ) (s * algebraMap K L υ) := by
    rw [Iut.Torsion.negY_eq (W := Wc L) Wc_a₁ Wc_a₃]
    intro h3
    have : (2 : L) * (s * algebraMap K L υ) = 0 := by linear_combination h3
    exact hy0 ((mul_eq_zero.mp this).resolve_left (NeZero.ne 2))
  have hsl : (Wc L).slope (algebraMap K L ξ) (algebraMap K L ξ) (s * algebraMap K L υ)
      (s * algebraMap K L υ) = s * algebraMap K L k := by
    have h1 := Iut.Torsion.slope_mul_of_Y_ne (W := Wc L) Wc_a₁ Wc_a₃
      (x₁ := algebraMap K L ξ) hy0
    rw [Wc_a₂, Wc_a₄] at h1
    have h2' : (2 : L) * (s * algebraMap K L υ) ≠ 0 := mul_ne_zero (NeZero.ne 2) hy0
    apply mul_right_cancel₀ h2'
    rw [h1]
    linear_combination -hkL - (2 * algebraMap K L k * algebraMap K L υ) * hs
  have hX : (Wc L).addX (algebraMap K L ξ) (algebraMap K L ξ)
      ((Wc L).slope (algebraMap K L ξ) (algebraMap K L ξ) (s * algebraMap K L υ)
        (s * algebraMap K L υ)) = algebraMap K L (lam * k ^ 2 - 2 * ξ) := by
    rw [hsl, Iut.Torsion.addX_eq (W := Wc L) Wc_a₁, Wc_a₂]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (algebraMap K L k) ^ 2 * hs
  have hY : (Wc L).addY (algebraMap K L ξ) (algebraMap K L ξ) (s * algebraMap K L υ)
      ((Wc L).slope (algebraMap K L ξ) (algebraMap K L ξ) (s * algebraMap K L υ)
        (s * algebraMap K L υ))
      = s * algebraMap K L (-(k * (lam * k ^ 2 - 2 * ξ - ξ) + υ)) := by
    rw [hsl, Iut.Torsion.addY_eq (W := Wc L) Wc_a₁ Wc_a₃, Wc_a₂]
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (-s * (algebraMap K L k) ^ 3) * hs
  obtain ⟨h₃, e₃⟩ := some_congr (nonsingular_add h h fun hxy => hyne hxy.right) hX hY
  refine ⟨lam * k ^ 2 - 2 * ξ, -(k * (lam * k ^ 2 - 2 * ξ - ξ) + υ), h₃, ?_, ?_⟩
  · rw [Point.add_self_of_Y_ne hyne]
    exact e₃
  · have hdu : 2 * lam * υ * D υ = (3 * ξ ^ 2 - 1) * (m * υ) - D lam * υ ^ 2 := by
      have h := congrArg D R
      rw [hD.mul, hD.sq, hD.sub, hD.cube, M] at h
      linear_combination h
    have hDk : D k = (6 * ξ * (m * υ) * (2 * lam * υ)
        - (3 * ξ ^ 2 - 1) * (2 * (D lam * υ + lam * D υ))) / (2 * lam * υ) ^ 2 := by
      rw [hk, hD.div _ _ hden]
      simp only [hD.mul, hD.sub, hD.sq, hD.one, hD.two, hD.three, M]
      ring
    have hD3 : D (lam * k ^ 2 - 2 * ξ) = D lam * k ^ 2 + 2 * lam * k * D k - 2 * (m * υ) := by
      rw [hD.sub, hD.mul, hD.sq, hD.mul, hD.two, M]
      ring
    rw [hD3, hDk]
    have key := alg_dbl (dL := D lam) h2K hlam hυ hk hdu
    linear_combination key

end Twist

end Mo275852

namespace Mo275852

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Generic

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra (RatFunc F) L] [Algebra F L]
  [IsScalarTower F (RatFunc F) L]

theorem Wc_map : Wc L = (Wc F).map (algebraMap F L) := by
  ext <;> simp [Wc, WeierstrassCurve.map]

theorem eval_map_gen (P : F[X]) :
    (P.map (algebraMap F L)).eval (algebraMap (RatFunc F) L (tX F))
      = algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) P) := by
  have h1 : algebraMap F L
      = ((algebraMap (RatFunc F) L).comp (algebraMap F[X] (RatFunc F))).comp C := by
    ext c
    simp only [RingHom.comp_apply]
    rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F (RatFunc F) L]
  calc (P.map (algebraMap F L)).eval (algebraMap (RatFunc F) L (tX F))
      = P.eval₂ (algebraMap F L) (algebraMap (RatFunc F) L (tX F)) := eval_map _ _
    _ = P.eval₂ (((algebraMap (RatFunc F) L).comp (algebraMap F[X] (RatFunc F))).comp C)
          (((algebraMap (RatFunc F) L).comp (algebraMap F[X] (RatFunc F))) X) := by
        rw [← h1]; rfl
    _ = ((algebraMap (RatFunc F) L).comp (algebraMap F[X] (RatFunc F))) (P.eval₂ C X) :=
        (hom_eval₂ P C _ X).symm
    _ = algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) P) := by
        rw [eval₂_C_X]; rfl

theorem ΨSq_ne_zero_of_cast (n : ℕ) (hn : (n : F) ≠ 0) : (Wc F).ΨSq (n : ℤ) ≠ 0 := by
  intro h0
  have hn' : (((n : ℤ) : F)) ≠ 0 := by simpa using hn
  have h1 := (Wc F).leadingCoeff_ΨSq hn'
  rw [h0, leadingCoeff_zero] at h1
  exact (pow_ne_zero 2 hn') h1.symm

variable [NeZero (2 : L)]

open scoped Classical in
theorem gen_nsmul_ne_zero {y : L}
    (hG : (Wc L).Nonsingular (algebraMap (RatFunc F) L (tX F)) y)
    (n : ℕ) (hn : (n : F) ≠ 0) : n • Point.some _ _ hG ≠ 0 := by
  intro h
  rw [Iut.Torsion.smul_eq_zero_iff_ΨSq (W := Wc L) Wc_a₁ Wc_a₃ hG n, Wc_map (F := F), map_ΨSq,
    eval_map_gen] at h
  have h1 := (_root_.map_eq_zero _).mp h
  have h2 : (Wc F).ΨSq (n : ℤ) = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [h1, map_zero]
  exact ΨSq_ne_zero_of_cast n hn h2

open scoped Classical in
theorem tw_nsmul {D : RatFunc F → RatFunc F} (hD : IsDer D) {t : RatFunc F} (hDt : D t = 1)
    (hlam : t ^ 3 - t ≠ 0) {s : L} (hs : s ^ 2 = algebraMap (RatFunc F) L (t ^ 3 - t))
    (hG : (Wc L).Nonsingular (algebraMap (RatFunc F) L t) (s * algebraMap (RatFunc F) L 1))
    (N : ℕ) (NZ : ∀ n : ℕ, 1 ≤ n → n ≤ N → n • Point.some _ _ hG ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → 2 * k + 2 ≤ N →
      ∃ (ξ υ : RatFunc F)
        (h : (Wc L).Nonsingular (algebraMap (RatFunc F) L ξ) (s * algebraMap (RatFunc F) L υ)),
        k • Point.some _ _ hG = Point.some _ _ h ∧ υ ≠ 0 ∧ D ξ = (k : RatFunc F) * υ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    exact ⟨t, 1, hG, one_nsmul _, one_ne_zero, by rw [hDt]; simp⟩
  | succ k hk ih =>
    intro hN
    obtain ⟨ξ, υ, h, hkP, hυ, hDξ⟩ := ih (by omega)
    have hD1 : D t = (1 : RatFunc F) * 1 := by rw [hDt]; ring
    have key : ∃ (ξ₃ υ₃ : RatFunc F)
        (h₃ : (Wc L).Nonsingular (algebraMap (RatFunc F) L ξ₃)
          (s * algebraMap (RatFunc F) L υ₃)),
        (k + 1) • Point.some _ _ hG = Point.some _ _ h₃ ∧
          D ξ₃ = ((k + 1 : ℕ) : RatFunc F) * υ₃ := by
      by_cases hx : ξ = t
      · have hk1 : k = 1 := by
          by_contra hne
          have h1 := NZ (k - 1) (by omega) (by omega)
          have h2 := NZ (k + 1) (by omega) (by omega)
          have h3 := Iut.Torsion.X_ne_of_smul (W := Wc L) hG hk hkP h1 h2
          exact h3 (by rw [hx])
        subst hk1
        obtain ⟨ξ₃, υ₃, h₃, e, hd⟩ := tw_dbl hD hs hlam hG one_ne_zero hD1
        refine ⟨ξ₃, υ₃, h₃, ?_, ?_⟩
        · rw [two_nsmul]
          exact e
        · rw [hd]
          push_cast
          ring
      · obtain ⟨ξ₃, υ₃, h₃, e, hd, -⟩ := tw_add hD hs hlam h hG hυ one_ne_zero hx hDξ hD1
        refine ⟨ξ₃, υ₃, h₃, ?_, ?_⟩
        · rw [succ_nsmul, hkP]
          exact e
        · rw [hd]
          push_cast
          ring
    obtain ⟨ξ₃, υ₃, h₃, e, hd⟩ := key
    refine ⟨ξ₃, υ₃, h₃, e, ?_, hd⟩
    intro h0
    apply NZ (2 * (k + 1)) (by omega) (by omega)
    rw [two_mul, add_nsmul, e]
    apply Point.add_self_of_Y_eq
    rw [Iut.Torsion.negY_eq (W := Wc L) Wc_a₁ Wc_a₃, h0]
    simp

open scoped Classical in
theorem gen_main (a : ℕ) (ha1 : 1 ≤ a) (hi : ((a : F)) ^ 2 = -1)
    (hN : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * a + 2 → (n : F) ≠ 0) (s : L)
    (hs : s ^ 2 = algebraMap (RatFunc F) L ((tX F) ^ 3 - tX F)) :
    algebraMap F[X] (RatFunc F) ((Wc F).Φ (a : ℤ))
        = -(tX F) * algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ)) ∨
    ∃ ξ₃ : RatFunc F, dfun ξ₃ = 0 ∧
      (tX F * algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ))
          + algebraMap F[X] (RatFunc F) ((Wc F).Φ (a : ℤ))) ^ 2 * ξ₃ ^ 2
        - 2 * (-(tX F) * algebraMap F[X] (RatFunc F) ((Wc F).Φ (a : ℤ))
            - algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ)))
          * (-(tX F) * algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ))
            + algebraMap F[X] (RatFunc F) ((Wc F).Φ (a : ℤ))) * ξ₃
        + (-(tX F) * algebraMap F[X] (RatFunc F) ((Wc F).Φ (a : ℤ))
            + algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ))) ^ 2 = 0 := by
  have hD : IsDer (dfun (F := F)) := dfun_isDer
  have hDt : dfun (tX F) = 1 := by
    rw [tX, dfun_algebraMap, derivative_X, map_one]
  have hlam : (tX F) ^ 3 - tX F ≠ 0 := by
    have h1 : (X ^ 3 - X : F[X]) ≠ 0 := by
      intro h
      have h3 := congrArg (fun q : F[X] => q.coeff 3) h
      simp [coeff_X] at h3
    intro h
    apply h1
    apply RatFunc.algebraMap_injective F
    rw [map_sub, map_pow, map_zero]
    exact h
  have h2L : (2 : L) ≠ 0 := NeZero.ne 2
  have hG : (Wc L).Nonsingular (algebraMap (RatFunc F) L (tX F))
      (s * algebraMap (RatFunc F) L 1) :=
    Wc_nonsingular h2L (by rw [map_one, mul_one, hs, map_sub, map_pow])
  have NZ : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * a + 2 → n • Point.some _ _ hG ≠ 0 :=
    fun n h1 h2 => gen_nsmul_ne_zero hG n (hN n h1 h2)
  obtain ⟨ξa, υa, ha, hsm, hυa, hDξa⟩ :=
    tw_nsmul hD hDt hlam hs hG (2 * a + 2) NZ a ha1 le_rfl
  have hΨne : ((Wc L).ΨSq (a : ℤ)).eval (algebraMap (RatFunc F) L (tX F)) ≠ 0 := by
    intro h
    exact NZ a ha1 (by omega)
      ((Iut.Torsion.smul_eq_zero_iff_ΨSq (W := Wc L) Wc_a₁ Wc_a₃ hG a).mpr h)
  obtain ⟨X', Y', hXY, hsm', hXΨ⟩ :=
    Iut.Torsion.smul_eq_of_ΨSq_ne_zero (W := Wc L) Wc_a₁ Wc_a₃ hG a hΨne
  have hXeq : X' = algebraMap (RatFunc F) L ξa := by
    have h1 := hsm'.symm.trans hsm
    rw [Point.some.injEq] at h1
    exact h1.1
  have hrel : ξa * algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ))
      = algebraMap F[X] (RatFunc F) ((Wc F).Φ (a : ℤ)) := by
    have e1 : ((Wc L).ΨSq (a : ℤ)).eval (algebraMap (RatFunc F) L (tX F))
        = algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ))) := by
      rw [Wc_map (F := F), map_ΨSq, eval_map_gen]
    have e2 : ((Wc L).Φ (a : ℤ)).eval (algebraMap (RatFunc F) L (tX F))
        = algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) ((Wc F).Φ (a : ℤ))) := by
      rw [Wc_map (F := F), map_Φ, eval_map_gen]
    apply (algebraMap (RatFunc F) L).injective
    rw [map_mul, ← e1, ← e2, ← hXeq]
    exact hXΨ
  have haK : ((a : RatFunc F)) ^ 2 = -1 := by
    have h1 := congrArg (algebraMap F (RatFunc F)) hi
    simpa using h1
  have haK0 : (a : RatFunc F) ≠ 0 := by
    intro h0
    rw [h0] at haK
    simp at haK
  have hι : (Wc L).Nonsingular (algebraMap (RatFunc F) L (-(tX F)))
      (s * algebraMap (RatFunc F) L (a : RatFunc F)) :=
    Wc_nonsingular h2L (by
      rw [mul_pow, hs, ← map_pow, haK]
      simp only [map_neg, map_sub, map_pow, map_one]
      ring)
  have hDι : dfun (-(tX F)) = (a : RatFunc F) * (a : RatFunc F) := by
    rw [hD.neg, hDt]
    linear_combination -haK
  have hneg : (Wc L).Nonsingular (algebraMap (RatFunc F) L ξa)
      (s * algebraMap (RatFunc F) L (-υa)) :=
    Wc_nonsingular h2L (by
      have h1 := (Wc_equation _ _).mp ha.1
      rw [map_neg]
      linear_combination h1)
  have hDneg : dfun ξa = (-(a : RatFunc F)) * (-υa) := by
    rw [hDξa]; ring
  by_cases hx : -(tX F) = ξa
  · left
    rw [← hrel, ← hx]
  · right
    obtain ⟨ξ₃, υ₃, h₃, -, hd, h3⟩ :=
      tw_add hD hs hlam hι hneg haK0 (neg_ne_zero.mpr hυa) hx hDι hDneg
    refine ⟨ξ₃, ?_, ?_⟩
    · rw [hd]; ring
    · rw [← hrel]
      linear_combination (algebraMap F[X] (RatFunc F) ((Wc F).ΨSq (a : ℤ))) ^ 2 * h3

end Generic


end Mo275852

namespace Mo275852

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Iota

variable {F : Type*} [Field F] [NeZero (2 : F)]

theorem iota_ns (i : F) (hi : i ^ 2 = -1) {x y : F} (h : (Wc F).Nonsingular x y) :
    (Wc F).Nonsingular (-x) (i * y) :=
  Wc_nonsingular (NeZero.ne 2) (by
    have h1 := (Wc_equation x y).mp h.1
    linear_combination y ^ 2 * hi - h1)

noncomputable def iotaFun (i : F) (hi : i ^ 2 = -1) : (Wc F).Point → (Wc F).Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (iota_ns i hi h)

theorem iota_zero (i : F) (hi : i ^ 2 = -1) : iotaFun i hi 0 = 0 := rfl

theorem iota_some (i : F) (hi : i ^ 2 = -1) {x y : F} (h : (Wc F).Nonsingular x y) :
    iotaFun i hi (Point.some x y h) = Point.some (-x) (i * y) (iota_ns i hi h) := rfl

theorem iota_addX (i k x₁ x₂ : F) (hi : i ^ 2 = -1) :
    (Wc F).addX (-x₁) (-x₂) (-(i * k)) = -((Wc F).addX x₁ x₂ k) := by
  rw [Iut.Torsion.addX_eq (W := Wc F) Wc_a₁, Iut.Torsion.addX_eq (W := Wc F) Wc_a₁]
  simp only [Wc_a₂]
  linear_combination k ^ 2 * hi

theorem iota_addY (i k x₁ x₂ y₁ : F) (hi : i ^ 2 = -1) :
    (Wc F).addY (-x₁) (-x₂) (i * y₁) (-(i * k)) = i * (Wc F).addY x₁ x₂ y₁ k := by
  rw [Iut.Torsion.addY_eq (W := Wc F) Wc_a₁ Wc_a₃, Iut.Torsion.addY_eq (W := Wc F) Wc_a₁ Wc_a₃]
  simp only [Wc_a₂]
  linear_combination i * k ^ 3 * hi

open scoped Classical in
theorem iota_add (i : F) (hi : i ^ 2 = -1) (P Q : (Wc F).Point) :
    iotaFun i hi (P + Q) = iotaFun i hi P + iotaFun i hi Q := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have i0 : i ≠ 0 := by
    rintro rfl
    have : (1 : F) = 0 := by linear_combination hi
    exact one_ne_zero this
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show iotaFun i hi (0 + Q) = 0 + iotaFun i hi Q
    rw [zero_add, zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show iotaFun i hi (Point.some x₁ y₁ h₁ + 0) = iotaFun i hi (Point.some x₁ y₁ h₁) + 0
    rw [add_zero, add_zero]
  rw [iota_some, iota_some]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = (Wc F).negY x₂ y₂
    · rw [Point.add_of_Y_eq hx hy, iota_zero]
      symm
      apply Point.add_of_Y_eq (by rw [hx])
      rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃] at hy ⊢
      rw [hy]
      ring
    · have hyy : y₁ = y₂ := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
      subst hx
      subst hyy
      have hy0 : y₁ ≠ 0 := by
        intro h0
        apply hy
        rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃, h0]
        simp
      have hy' : i * y₁ ≠ (Wc F).negY (-x₁) (i * y₁) := by
        rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃]
        intro h0
        have h3 : 2 * (i * y₁) = 0 := by linear_combination h0
        exact mul_ne_zero h2 (mul_ne_zero i0 hy0) h3
      have hk := Iut.Torsion.slope_mul_of_Y_ne (W := Wc F) Wc_a₁ Wc_a₃ (x₁ := x₁) hy0
      have hk' := Iut.Torsion.slope_mul_of_Y_ne (W := Wc F) Wc_a₁ Wc_a₃ (x₁ := -x₁)
        (mul_ne_zero i0 hy0)
      rw [Wc_a₂, Wc_a₄] at hk hk'
      have e : (Wc F).slope (-x₁) (-x₁) (i * y₁) (i * y₁)
          = -(i * (Wc F).slope x₁ x₁ y₁ y₁) := by
        obtain ⟨k, hkd⟩ : ∃ k, k = (Wc F).slope x₁ x₁ y₁ y₁ := ⟨_, rfl⟩
        obtain ⟨k', hkd'⟩ : ∃ k, k = (Wc F).slope (-x₁) (-x₁) (i * y₁) (i * y₁) := ⟨_, rfl⟩
        rw [← hkd] at hk ⊢
        rw [← hkd'] at hk' ⊢
        apply mul_right_cancel₀ (mul_ne_zero h2 (mul_ne_zero i0 hy0))
        linear_combination hk' - hk + k * (2 * y₁) * hi
      rw [Point.add_self_of_Y_ne hy, Point.add_self_of_Y_ne hy', iota_some, Point.some.injEq, e]
      exact ⟨(iota_addX i _ x₁ x₁ hi).symm, (iota_addY i _ x₁ x₁ y₁ hi).symm⟩
  · have hx' : -x₁ ≠ -x₂ := fun h => hx (neg_injective h)
    have e : (Wc F).slope (-x₁) (-x₂) (i * y₁) (i * y₂)
        = -(i * (Wc F).slope x₁ x₂ y₁ y₂) := by
      rw [slope_of_X_ne hx', slope_of_X_ne hx]
      have h3 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have h4 : -x₁ - -x₂ ≠ 0 := sub_ne_zero.mpr hx'
      field_simp
      ring
    rw [Point.add_of_X_ne hx, Point.add_of_X_ne hx', iota_some, Point.some.injEq, e]
    exact ⟨(iota_addX i _ x₁ x₂ hi).symm, (iota_addY i _ x₁ x₂ y₁ hi).symm⟩

open scoped Classical in
noncomputable def iota (i : F) (hi : i ^ 2 = -1) : (Wc F).Point →+ (Wc F).Point where
  toFun := iotaFun i hi
  map_zero' := rfl
  map_add' := iota_add i hi

open scoped Classical in
theorem iota_apply (i : F) (hi : i ^ 2 = -1) (P : (Wc F).Point) :
    iota i hi P = iotaFun i hi P := rfl

open scoped Classical in
theorem iota_iota (i : F) (hi : i ^ 2 = -1) (P : (Wc F).Point) :
    iota i hi (iota i hi P) = -P := by
  rw [iota_apply, iota_apply]
  rcases P with _ | ⟨x, y, h⟩
  · show iotaFun i hi (iotaFun i hi 0) = -0
    rw [neg_zero]
    rfl
  · rw [iota_some, iota_some, Point.neg_some, Point.some.injEq,
      Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

open scoped Classical in
theorem dbl_X {x y : F} (h : (Wc F).Nonsingular x y) (hy : y ≠ 0) :
    ∃ (X Y : F) (h' : (Wc F).Nonsingular X Y),
      2 • Point.some x y h = Point.some X Y h' ∧ X * (4 * y ^ 2) = (x ^ 2 + 1) ^ 2 := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hy' : y ≠ (Wc F).negY x y := by
    rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃]
    intro h0
    have h3 : 2 * y = 0 := by linear_combination h0
    exact mul_ne_zero h2 hy h3
  have e := Point.add_self_of_Y_ne (h₁ := h) hy'
  rw [← two_nsmul] at e
  refine ⟨_, _, _, e, ?_⟩
  have hk := Iut.Torsion.slope_mul_of_Y_ne (W := Wc F) Wc_a₁ Wc_a₃ (x₁ := x) hy
  rw [Wc_a₂, Wc_a₄] at hk
  have h1 := (Wc_equation x y).mp h.1
  rw [Iut.Torsion.addX_eq (W := Wc F) Wc_a₁, Wc_a₂]
  obtain ⟨k, hkd⟩ : ∃ k, k = (Wc F).slope x x y y := ⟨_, rfl⟩
  rw [← hkd] at hk ⊢
  linear_combination (k * (2 * y) + (3 * x ^ 2 - 1)) * hk - 8 * x * h1

open scoped Classical in
theorem two_tors {x₀ : F} (hx : x₀ ^ 3 - x₀ = 0) :
    ∃ h : (Wc F).Nonsingular x₀ 0, 2 • Point.some x₀ 0 h = 0 := by
  refine ⟨Wc_nonsingular (NeZero.ne 2) (by linear_combination -hx), ?_⟩
  rw [two_nsmul]
  apply Point.add_self_of_Y_eq
  rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃]
  simp

open scoped Classical in
theorem Psi_Phi_two_tors (a : ℕ) (hae : Even a) (ha1 : 1 ≤ a) {x₀ : F} (hx : x₀ ^ 3 - x₀ = 0) :
    ((Wc F).ΨSq (a : ℤ)).eval x₀ = 0 ∧ ((Wc F).Φ (a : ℤ)).eval x₀ ≠ 0 := by
  obtain ⟨h, h2⟩ := two_tors hx
  have key : ∀ n : ℕ, Even n → n • Point.some x₀ 0 h = 0 := by
    rintro n ⟨m, rfl⟩
    rw [← two_mul, mul_comm, mul_nsmul', h2, nsmul_zero]
  have odd : ∀ n : ℕ, Odd n → n • Point.some x₀ 0 h ≠ 0 := by
    rintro n ⟨m, rfl⟩
    rw [add_nsmul, key (2 * m) (even_two_mul m), zero_add, one_nsmul]
    exact Point.some_ne_zero h
  have hΨ : ((Wc F).ΨSq (a : ℤ)).eval x₀ = 0 :=
    (Iut.Torsion.smul_eq_zero_iff_ΨSq (W := Wc F) Wc_a₁ Wc_a₃ h a).mp (key a hae)
  refine ⟨hΨ, ?_⟩
  rw [Iut.Torsion.Φ_eval (W := Wc F) Wc_a₁ Wc_a₃ h (a : ℤ), hΨ, mul_zero, zero_sub, neg_ne_zero]
  apply mul_ne_zero
  · have h3 := odd (a + 1) hae.add_one
    rw [Ne, Iut.Torsion.smul_eq_zero_iff_eds (W := Wc F) Wc_a₁ Wc_a₃ h (a + 1)] at h3
    push_cast at h3
    exact h3
  · have h3 := odd (a - 1) (Nat.Even.sub_odd ha1 hae odd_one)
    rw [Ne, Iut.Torsion.smul_eq_zero_iff_eds (W := Wc F) Wc_a₁ Wc_a₃ h (a - 1)] at h3
    rw [Nat.cast_sub ha1] at h3
    push_cast at h3
    exact h3

open scoped Classical in
theorem pt_core (a : ℕ) (h4 : 4 ∣ a) (i : F) (hi : i ^ 2 = -1)
    (hps : ∀ x₀ : F, ((Wc F).ΨSq (a : ℤ)).eval x₀ * ((x₀ ^ 2 + 1) ^ 2 * ((Wc F).ΨSq (a : ℤ)).eval x₀
      + 4 * (x₀ ^ 3 - x₀) * ((Wc F).Φ (a : ℤ)).eval x₀) = 0)
    (hLag : ∀ P : (Wc F).Point, (a * a) • P = 0) :
    ∀ P : (Wc F).Point, a • P = 0 := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  obtain ⟨m, hm⟩ := h4
  intro P0
  rcases P0 with _ | ⟨x, y, h⟩
  · exact nsmul_zero a
  by_contra hne
  have hΨne : ((Wc F).ΨSq (a : ℤ)).eval x ≠ 0 := fun h0 =>
    hne ((Iut.Torsion.smul_eq_zero_iff_ΨSq (W := Wc F) Wc_a₁ Wc_a₃ h a).mpr h0)
  obtain ⟨X', Y', hXY, hsm, hXΨ⟩ :=
    Iut.Torsion.smul_eq_of_ΨSq_ne_zero (W := Wc F) Wc_a₁ Wc_a₃ h a hΨne
  have hy : y ≠ 0 := by
    intro hy0
    apply hne
    have h2P : 2 • Point.some x y h = 0 := by
      rw [two_nsmul]
      apply Point.add_self_of_Y_eq
      rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃, hy0]
      simp
    rw [hm, show 4 * m = (2 * m) * 2 by ring, mul_nsmul', h2P, nsmul_zero]
  obtain ⟨X₂, Y₂, h₂, h2P, hX₂⟩ := dbl_X h hy
  have h1 := (Wc_equation x y).mp h.1
  have hXrel : X' = -X₂ := by
    have e1 := (mul_eq_zero.mp (hps x)).resolve_left hΨne
    rw [← hXΨ] at e1
    have e2 : (4 * y ^ 2 * ((Wc F).ΨSq (a : ℤ)).eval x) * (X' + X₂) = 0 := by
      linear_combination e1 + ((Wc F).ΨSq (a : ℤ)).eval x * hX₂
        + 4 * X' * ((Wc F).ΨSq (a : ℤ)).eval x * h1
    have e3 : (4 * y ^ 2 * ((Wc F).ΨSq (a : ℤ)).eval x) ≠ 0 := by
      have h4 : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this]
        exact mul_ne_zero h2 h2
      exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hy)) hΨne
    have e4 := (mul_eq_zero.mp e2).resolve_left e3
    linear_combination e4
  obtain ⟨P, hP⟩ : ∃ P, P = Point.some x y h := ⟨_, rfl⟩
  rw [← hP] at hsm h2P hne
  have hι2 : iota i hi (2 • P) = Point.some (-X₂) (i * Y₂) (iota_ns i hi h₂) := by
    rw [h2P]
    rfl
  have hιι : ∀ Q, iota i hi (iota i hi Q) = -Q := iota_iota i hi
  have hLagP : a • (a • P) = 0 := by
    rw [← mul_nsmul']
    exact hLag P
  have hcase := (Point.X_eq_iff (h₁ := hXY) (h₂ := iota_ns i hi h₂)).mp hXrel
  have h22 : 2 • (2 • P) = 0 := by
    rcases hcase with hc | hc
    · have hQ : a • P = iota i hi (2 • P) := by rw [hsm, hc, hι2]
      have e : a • (a • P) = -(2 • (2 • P)) := by
        calc a • (a • P) = a • iota i hi (2 • P) := by rw [hQ]
          _ = iota i hi (2 • (a • P)) := by rw [← map_nsmul, nsmul_left_comm]
          _ = iota i hi (2 • iota i hi (2 • P)) := by rw [hQ]
          _ = iota i hi (iota i hi (2 • (2 • P))) := by rw [← map_nsmul]
          _ = -(2 • (2 • P)) := hιι _
      rw [hLagP] at e
      exact neg_eq_zero.mp e.symm
    · have hQ : a • P = -(iota i hi (2 • P)) := by rw [hsm, hc, hι2]
      have e : a • (a • P) = -(2 • (2 • P)) := by
        calc a • (a • P) = a • -(iota i hi (2 • P)) := by rw [hQ]
          _ = -(iota i hi (2 • (a • P))) := by rw [smul_neg, ← map_nsmul, nsmul_left_comm]
          _ = -(iota i hi (2 • -(iota i hi (2 • P)))) := by rw [hQ]
          _ = iota i hi (iota i hi (2 • (2 • P))) := by
              rw [smul_neg, map_neg, neg_neg, ← map_nsmul]
          _ = -(2 • (2 • P)) := hιι _
      rw [hLagP] at e
      exact neg_eq_zero.mp e.symm
  apply hne
  rw [hm, show 4 * m = m * (2 * 2) by ring, mul_nsmul', mul_nsmul', h22, nsmul_zero]

end Iota

section HPS

variable (p a : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)]

theorem pt_hps (hpa : p = a ^ 2 + 1) (h4 : 4 ∣ a) :
    ∀ x₀ : ZMod p, ((Wc (ZMod p)).ΨSq (a : ℤ)).eval x₀ *
      ((x₀ ^ 2 + 1) ^ 2 * ((Wc (ZMod p)).ΨSq (a : ℤ)).eval x₀
        + 4 * (x₀ ^ 3 - x₀) * ((Wc (ZMod p)).Φ (a : ℤ)).eval x₀) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := h4
  have ha4 : 4 ≤ a := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      subst hm
      subst hpa
      exact absurd hp (by norm_num)
    · omega
  have hsq : 4 * a ≤ a ^ 2 := by nlinarith
  have hae : Even a := ⟨2 * m, by omega⟩
  have hi : ((a : ZMod p)) ^ 2 = -1 := by
    have h1 : ((a ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
      rw [← hpa]
      exact ZMod.natCast_self p
    push_cast at h1
    linear_combination h1
  have hN : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * a + 2 → (n : ZMod p) ≠ 0 := by
    intro n h1 h2 h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h3 := Nat.le_of_dvd (by omega) h0
    linarith
  have hp2 : p ≠ 2 := by
    intro h
    linarith
  have h2L : (2 : AlgebraicClosure (RatFunc (ZMod p))) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := NeZero.ne 2
    intro h
    apply h2
    apply (algebraMap (ZMod p) (AlgebraicClosure (RatFunc (ZMod p)))).injective
    rw [map_ofNat, map_zero]
    exact h
  haveI : NeZero (2 : AlgebraicClosure (RatFunc (ZMod p))) := ⟨h2L⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))
      (tX (ZMod p) ^ 3 - tX (ZMod p))) (n := 2) (by norm_num)
  have hgen := gen_main (F := ZMod p) (L := AlgebraicClosure (RatFunc (ZMod p))) a (by omega)
    hi hN s hs
  have hΨdeg : ((Wc (ZMod p)).ΨSq (a : ℤ)).natDegree ≤ a ^ 2 - 1 := by
    simpa using natDegree_ΨSq_le (Wc (ZMod p)) (a : ℤ)
  have hΦdeg : ((Wc (ZMod p)).Φ (a : ℤ)).natDegree ≤ a ^ 2 := by
    simpa using natDegree_Φ_le (Wc (ZMod p)) (a : ℤ)
  have h0 : ∀ x₀ ∈ ({0, 1, -1} : Finset (ZMod p)),
      ((Wc (ZMod p)).ΨSq (a : ℤ)).eval x₀ = 0 ∧ ((Wc (ZMod p)).Φ (a : ℤ)).eval x₀ ≠ 0 := by
    intro x₀ hx₀
    apply Psi_Phi_two_tors a hae (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀
    rcases hx₀ with rfl | rfl | rfl <;> ring
  exact poly_stage p a hpa hp2 _ _ hΨdeg hΦdeg h0 hgen

end HPS

end Mo275852

namespace Mo275852

section C4

variable {G : Type*} [AddCommGroup G]

theorem fib_bound [DecidableEq G] (n B : ℕ)
    (hT : ∀ s : Finset G, (∀ g ∈ s, n • g = 0) → s.card ≤ B) (s : Finset G) :
    s.card ≤ B * (s.image (fun g => n • g)).card := by
  apply Finset.card_le_mul_card_image
  intro b hb
  obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hb
  rw [← Finset.card_image_of_injective _ (sub_left_injective (b := g₀))]
  apply hT
  intro g hg
  obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hg
  have h1 : n • g' = n • g₀ := (Finset.mem_filter.mp hg').2
  show n • (g' - g₀) = 0
  rw [nsmul_sub, h1, sub_self]

theorem tors_bound (a : ℕ) (ha : 0 < a)
    (htors : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → ∀ s : Finset G, (∀ g ∈ s, ℓ • g = 0) → s.card ≤ ℓ ^ 2) :
    ∀ n : ℕ, n ∣ a → ∀ s : Finset G, (∀ g ∈ s, n • g = 0) → s.card ≤ n ^ 2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hna s hs
    by_cases h1 : n = 1
    · subst h1
      have hsub : s ⊆ {0} := by
        intro g hg
        have h2 := hs g hg
        rw [one_nsmul] at h2
        rw [Finset.mem_singleton]
        exact h2
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h3
      omega
    · have hn0 : n ≠ 0 := by
        rintro rfl
        exact ha.ne' (zero_dvd_iff.mp hna)
      have hℓ := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      generalize n.minFac = ℓ at hℓ hm
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hn0 (by rw [hm, mul_zero])
      have hmn : m < n := by
        rw [hm]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hℓ.one_lt
      have hma : m ∣ a := Dvd.dvd.trans ⟨ℓ, by rw [hm, mul_comm]⟩ hna
      have hℓa : ℓ ∣ a := Dvd.dvd.trans ⟨m, hm⟩ hna
      have h2 := fib_bound ℓ (ℓ ^ 2) (htors ℓ hℓ hℓa) s
      have h3 : (s.image (fun g => ℓ • g)).card ≤ m ^ 2 := by
        apply ih m hmn hma
        intro g hg
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hg
        show m • (ℓ • g') = 0
        rw [← mul_nsmul, ← hm]
        exact hs g' hg'
      calc s.card ≤ ℓ ^ 2 * (s.image (fun g => ℓ • g)).card := h2
        _ ≤ ℓ ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ h3
        _ = n ^ 2 := by rw [hm]; ring

theorem c4 [Finite G] (a : ℕ) (ha : 0 < a) (hcard : Nat.card G = a ^ 2)
    (hexp : ∀ g : G, a • g = 0)
    (htors : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → ∀ s : Finset G, (∀ g ∈ s, ℓ • g = 0) → s.card ≤ ℓ ^ 2) :
    Nonempty (G ≃+ ZMod a × ZMod a) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : NeZero a := ⟨ha.ne'⟩
  have hT := tors_bound a ha htors
  have hcardU : (Finset.univ : Finset G).card = a ^ 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  have hEE : AddMonoid.ExponentExists G := ⟨a, ha, hexp⟩
  obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent hEE
  have hea : AddMonoid.exponent G ∣ a := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hexp
  have hxa : addOrderOf x = a := by
    rw [hx]
    have h1 := hT _ hea Finset.univ (fun g _ => AddMonoid.exponent_nsmul_eq_zero g)
    rw [hcardU] at h1
    have h2 : a ≤ AddMonoid.exponent G := by
      by_contra hlt
      push_neg at hlt
      exact lt_irrefl _ (lt_of_le_of_lt h1 (Nat.pow_lt_pow_left hlt (by norm_num)))
    exact Nat.le_antisymm (Nat.le_of_dvd ha hea) h2
  have hHcard : Nat.card (AddSubgroup.zmultiples x) = a := by
    rw [Nat.card_zmultiples, hxa]
  have hQcard : Nat.card (G ⧸ AddSubgroup.zmultiples x) = a := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples x)
    rw [hcard, hHcard] at h1
    have h2 : a * a = Nat.card (G ⧸ AddSubgroup.zmultiples x) * a := by
      rw [← h1]
      ring
    exact (Nat.eq_of_mul_eq_mul_right ha h2).symm
  have hQcyc : IsAddCyclic (G ⧸ AddSubgroup.zmultiples x) := by
    rw [IsAddCyclic.iff_exponent_eq_card, hQcard]
    obtain ⟨n, hn⟩ : ∃ n, n = AddMonoid.exponent (G ⧸ AddSubgroup.zmultiples x) := ⟨_, rfl⟩
    rw [← hn]
    have hna : n ∣ a := by
      rw [hn]
      apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
      intro q
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← QuotientAddGroup.mk_nsmul, hexp]
      rfl
    obtain ⟨c, hc⟩ := hna
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [zero_mul] at hc
      omega)
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [mul_zero] at hc
      omega)
    have hnG : ∀ g : G, n • g ∈ AddSubgroup.zmultiples x := by
      intro g
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hn]
      exact AddMonoid.exponent_nsmul_eq_zero _
    have h1 := fib_bound n (n ^ 2) (hT n ⟨c, hc⟩) (Finset.univ : Finset G)
    have h2 : ((Finset.univ : Finset G).image (fun g => n • g)).card ≤ c := by
      obtain ⟨img, himg⟩ : ∃ img, img = (Finset.univ : Finset G).image (fun g => n • g) :=
        ⟨_, rfl⟩
      rw [← himg]
      have hmem : ∀ y ∈ img, y ∈ AddSubgroup.zmultiples x := by
        intro y hy
        rw [himg] at hy
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
        exact hnG g
      have e1 : (img.subtype (· ∈ AddSubgroup.zmultiples x)).card = img.card := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem hmem]
      have e3 := IsAddCyclic.card_nsmul_eq_zero_le (α := AddSubgroup.zmultiples x) hc0
      have e2 : img.subtype (· ∈ AddSubgroup.zmultiples x) ⊆
          (Finset.univ.filter (fun h : AddSubgroup.zmultiples x => c • h = 0)) := by
        intro h hh
        rw [Finset.mem_subtype, himg] at hh
        obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hh
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        have h5 : (h : G) = n • g := hg.symm
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, h5, ← mul_nsmul, ← hc]
        exact hexp g
      exact le_trans (le_of_eq e1.symm) (le_trans (Finset.card_le_card e2) e3)
    rw [hcardU] at h1
    have h3 : a ^ 2 ≤ n ^ 2 * c := le_trans h1 (Nat.mul_le_mul_left _ h2)
    rw [hc] at h3 ⊢
    have h4 : n ^ 2 * (c * c) ≤ n ^ 2 * c := by
      calc n ^ 2 * (c * c) = (n * c) ^ 2 := by ring
        _ ≤ n ^ 2 * c := h3
    have h5 : c * c ≤ c := Nat.le_of_mul_le_mul_left h4 (by positivity)
    have h6 : c ≤ 1 := by
      by_contra hlt
      push_neg at hlt
      nlinarith
    have h7 : c = 1 := by omega
    rw [h7, mul_one]
  obtain ⟨q, hq⟩ := IsAddCyclic.exists_generator (α := G ⧸ AddSubgroup.zmultiples x)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hza : ∀ g : G, (zmultiplesHom G g) (a : ℤ) = 0 := by
    intro g
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact hexp g
  obtain ⟨fx, hfx⟩ : ∃ f : ZMod a →+ G, ∀ j : ℤ, f (j : ZMod a) = j • x :=
    ⟨ZMod.lift a ⟨zmultiplesHom G x, hza x⟩, fun j => by
      rw [ZMod.lift_coe]
      exact zmultiplesHom_apply G x j⟩
  obtain ⟨fy, hfy⟩ : ∃ f : ZMod a →+ G, ∀ j : ℤ, f (j : ZMod a) = j • y :=
    ⟨ZMod.lift a ⟨zmultiplesHom G y, hza y⟩, fun j => by
      rw [ZMod.lift_coe]
      exact zmultiplesHom_apply G y j⟩
  have hsurj : Function.Surjective (fx.coprod fy) := by
    intro g
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (hq (g : G ⧸ AddSubgroup.zmultiples x))
    have h1 : g - k • y ∈ AddSubgroup.zmultiples x := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul,
        hk, sub_self]
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
    refine ⟨((j : ZMod a), (k : ZMod a)), ?_⟩
    rw [AddMonoidHom.coprod_apply, hfx, hfy, hj]
    abel
  have hbij : Function.Bijective (fx.coprod fy) := by
    apply hsurj.bijective_of_nat_card_le
    rw [Nat.card_prod, Nat.card_zmod, hcard]
    exact le_of_eq (by ring)
  exact ⟨(AddEquiv.ofBijective (fx.coprod fy) hbij).symm⟩

end C4

end Mo275852

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/37962a97cef7fa3fdce9d231af3486aebd2bb08e/proofs/CongruentNumber.Tunnell_odd.R1.H2.R2.H2.lean#L2350-L2638 (via LTS Wiki)
namespace OMACM2

section CharSum
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem cm2B_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))).symm
      _ = ∑ x : F, -quadraticChar F (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hf, ← neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := Finset.sum_neg_distrib _
  omega

theorem cm2B_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

theorem cm2B_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp only [cm2B_quadraticChar_sq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]

theorem cm2B_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  have h1 : ∀ k : F, quadraticChar F (k * (k + c)) =
      quadraticChar F (1 + c * k⁻¹) - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, sub_zero]
      have : k * (k + c) = k ^ 2 * (1 + c * k⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hk, one_mul]
  have h2 : ∑ k : F, quadraticChar F (1 + c * k⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp ((Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)))
      (fun k => quadraticChar F k)
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, Finset.sum_ite_eq']
  simp

theorem cm2B_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    rw [← cm2B_sum_quadraticChar_sq,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F k ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, sq]
    rfl
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [← cm2B_sum_char_mul_add hF hc,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F (k * (k + (b - a))))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : (k + a) * (k + b) = (Equiv.addRight a) k * ((Equiv.addRight a) k + (b - a)) := by
      simp only [Equiv.coe_addRight]
      ring
    rw [this]

theorem cm2B_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + k * t ^ 2)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have : (Equiv.mulLeft₀ t ht) z * ((Equiv.mulLeft₀ t ht) z ^ 2 + k * t ^ 2) =
      t ^ 2 * (t * (z * (z ^ 2 + k))) := by
    simp only [Equiv.mulLeft₀_apply]
    ring
  rw [this, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

theorem cm2B_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : x * (x ^ 2 + 0) = x ^ 2 * x := by ring
    rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]

theorem cm2B_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

theorem cm2B_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char one_ne_zero hk
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hk0).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using ht)
  have hkt : k = 1 * t ^ 2 := by rw [ht]; ring
  rw [hkt, cm2B_jac_scale 1 ht0, mul_pow, quadraticChar_sq_one ht0, one_mul]

theorem cm2B_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  have hg0 : g ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hg
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hk
  have h1 : quadraticChar F (k * g) = 1 := by
    rw [map_mul, hg, hk]
    norm_num
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk0 hg0)).mp h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hk0 hg0) (by simpa using ht)
  have hu : t * g⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hg0)
  have hkt : k = g * (t * g⁻¹) ^ 2 := by
    field_simp
    rw [ht]
    ring
  rw [hkt, cm2B_jac_scale g hu, mul_pow, quadraticChar_sq_one hu, one_mul]

theorem cm2B_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have h1 : ∀ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [add_comm k, add_comm k]
    simp only [map_mul]
    ring
  have h2 : ∀ x : F, ∑ k : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, cm2B_sum_char_add_mul_add hF]
  have h3 : ∀ x y : F, quadraticChar F x * quadraticChar F y *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : -x ≠ x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h)
      by_cases hy1 : y = x
      · subst hy1
        rw [if_pos rfl, if_pos rfl, if_neg hxx.symm]
        ring
      · by_cases hy2 : y = -x
        · subst hy2
          rw [if_pos (by ring), if_neg hy1, if_pos rfl]
          ring
        · have hne : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
            · exact hy1 h.symm
            · exact hy2 (by rw [h, neg_neg])
          rw [if_neg hne, if_neg hy1, if_neg hy2]
          ring
  have h4 : ∀ x : F, ∑ y : F, ((Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y) =
      2 * (Fintype.card F : ℤ) * quadraticChar F x ^ 2 -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ y : F, ((if y = x then (1 : ℤ) else 0) + (if y = -x then 1 else 0)) *
        quadraticChar F y = 2 * quadraticChar F x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← neg_one_mul x, map_mul, hneg]
      ring
    rw [h5]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => h2 x),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h3 x y)),
    Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
  ring

theorem cm2B_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have key : ∀ k : F, 2 * (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (quadraticChar F k ^ 2 + quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (quadraticChar F k ^ 2 - quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [cm2B_jac_zero hF, quadraticChar_zero]
      ring
    · rcases quadraticChar_dichotomy hk with h | h
      · rw [h, cm2B_jac_sq_of_one h]
        ring
      · rw [h, cm2B_jac_sq_of_neg_one hg h]
        ring
  have hsum : 2 * ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
    ring
  rw [cm2B_sum_jac_sq hF hneg] at hsum
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h : ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * (Fintype.card F : ℤ)) := by
    linarith
  exact mul_left_cancel₀ hq h
end CharSum

theorem cm2B_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = 2 * d + b % 2 := ⟨b / 2, by omega⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨by omega, by omega⟩
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + d ^ 2 + d - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 + d - n) = -2 := by linear_combination h
    omega

theorem cm2B_exists_sq_add_sq_jac {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {k : F} (hk : k ≠ 0) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) = -(2 * A) := by
  rcases quadraticChar_dichotomy hk with h | h
  ·
    obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
    have hmain := cm2B_jac_main hF hneg hg
    rw [← cm2B_jac_sq_of_one h] at hmain
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
  ·
    have hmain := cm2B_jac_main hF hneg h
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
end OMACM2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/37962a97cef7fa3fdce9d231af3486aebd2bb08e/proofs/CongruentNumber.Tunnell_odd.R1.H2.R2.H2.lean#L2644-L2721 (via LTS Wiki)
namespace OMACM2

theorem cm2C_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

theorem cm2C_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) (x y : ZMod p) :
    ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Nonsingular
      x y ↔ y ^ 2 = x ^ 3 - (d : ZMod p) * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have e1 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e2 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e3 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e4 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₄ = -(d : ZMod p) := Int.cast_neg d
  have e6 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := map_zero (Int.castRingHom (ZMod p))
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) * (d : ZMod p) * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hd)
    have : (d : ZMod p) = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact hd this

theorem cm2C_sum_ite_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  rw [Finset.mem_filter, Set.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

theorem cm2C_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have e : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight
        (fun xy => cm2C_nonsingular_iff p hp2 d hd xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one, Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p,
      ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - (d : ZMod p) * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) + 1 := fun x => cm2C_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring


end OMACM2


namespace Mo275852

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section C3

variable {F : Type*} [Field F] [NeZero (2 : F)]

def xfun : (Wc F).Point → F
  | .zero => 0
  | .some x _ _ => x

theorem xfun_some {x y : F} (h : (Wc F).Nonsingular x y) : xfun (Point.some x y h) = x := rfl

open scoped Classical in
theorem card_le_erase_add_one (s : Finset (Wc F).Point) :
    s.card ≤ (s.erase 0).card + 1 := by
  have hsub : s ⊆ insert 0 (s.erase 0) := by
    intro P hP
    by_cases h : P = 0
    · rw [h]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hP⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

open scoped Classical in
theorem c3_odd (ℓ : ℕ) (hodd : ¬ Even ℓ) (hℓF : (ℓ : F) ≠ 0) (s : Finset (Wc F).Point)
    (hs : ∀ P ∈ s, ℓ • P = 0) : s.card ≤ ℓ ^ 2 := by
  have hR : (Wc F).preΨ' ℓ ≠ 0 := (Wc F).preΨ'_ne_zero hℓF
  have hdeg : ((Wc F).preΨ' ℓ).natDegree ≤ (ℓ ^ 2 - 1) / 2 := by
    have h1 := (Wc F).natDegree_preΨ'_le ℓ
    rwa [if_neg hodd] at h1
  have himg : ((s.erase 0).image xfun) ⊆ ((Wc F).preΨ' ℓ).roots.toFinset := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hP0, hPs⟩ := Finset.mem_erase.mp hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP0
    · rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def, xfun_some]
      have h1 := (Iut.Torsion.smul_eq_zero_iff_ΨSq (W := Wc F) Wc_a₁ Wc_a₃ h ℓ).mp (hs _ hPs)
      rw [ΨSq_ofNat, if_neg hodd, mul_one, eval_pow] at h1
      exact (pow_eq_zero_iff (two_ne_zero)).mp h1
  have hfib : ∀ x ∈ (s.erase 0).image xfun,
      ((s.erase 0).filter (fun P => xfun P = x)).card ≤ 2 := by
    intro x hx
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hx
    have hsub : (s.erase 0).filter (fun P => xfun P = xfun P₀) ⊆ {P₀, -P₀} := by
      intro P hP
      obtain ⟨hPe, hPx⟩ := Finset.mem_filter.mp hP
      have hP0 := (Finset.mem_erase.mp hPe).1
      have hP₀0 := (Finset.mem_erase.mp hP₀).1
      rcases P with _ | ⟨x, y, h⟩
      · exact absurd rfl hP0
      rcases P₀ with _ | ⟨x₀, y₀, h₀⟩
      · exact absurd rfl hP₀0
      rw [xfun_some, xfun_some] at hPx
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact Point.X_eq_iff.mp hPx
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have h1 := Finset.card_le_mul_card_image (s.erase 0) 2 hfib
  have h2 : ((s.erase 0).image xfun).card ≤ (ℓ ^ 2 - 1) / 2 :=
    le_trans (Finset.card_le_card himg)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  have h3 : s.card ≤ (s.erase 0).card + 1 := card_le_erase_add_one s
  have h4 : 1 ≤ ℓ ^ 2 := by
    have h5 : ℓ ≠ 0 := by
      rintro rfl
      exact hodd (by simp)
    exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero h5)
  omega

open scoped Classical in
theorem c3_two (s : Finset (Wc F).Point) (hs : ∀ P ∈ s, 2 • P = 0) : s.card ≤ 2 ^ 2 := by
  have hR : (X ^ 3 - X : F[X]) ≠ 0 := by
    intro h
    have h3 := congrArg (fun q : F[X] => q.coeff 3) h
    simp [coeff_X] at h3
  have hdeg : (X ^ 3 - X : F[X]).natDegree ≤ 3 :=
    le_trans (natDegree_sub_le _ _)
      (max_le (natDegree_X_pow_le 3) (le_trans natDegree_X_le (by norm_num)))
  have hy0 : ∀ (x y : F) (h : (Wc F).Nonsingular x y), Point.some x y h ∈ s → y = 0 := by
    intro x y h hP
    by_contra hy
    have h2P := hs _ hP
    obtain ⟨X', Y', h', e, -⟩ := dbl_X h hy
    rw [e] at h2P
    exact Point.some_ne_zero h' h2P
  have hmaps : Set.MapsTo xfun (↑(s.erase 0) : Set (Wc F).Point)
      (↑((X ^ 3 - X : F[X]).roots.toFinset) : Set F) := by
    intro P hP
    rw [Finset.mem_coe] at hP ⊢
    obtain ⟨hP0, hPs⟩ := Finset.mem_erase.mp hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP0
    · have hy := hy0 x y h hPs
      have h1 := (Wc_equation x y).mp h.1
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def, xfun_some]
      simp only [eval_sub, eval_pow, eval_X]
      rw [hy] at h1
      linear_combination -h1
  have hinj : Set.InjOn xfun (↑(s.erase 0) : Set (Wc F).Point) := by
    intro P hP Q hQ hPQ
    rw [Finset.mem_coe] at hP hQ
    obtain ⟨hP0, hPs⟩ := Finset.mem_erase.mp hP
    obtain ⟨hQ0, hQs⟩ := Finset.mem_erase.mp hQ
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP0
    rcases Q with _ | ⟨x', y', h'⟩
    · exact absurd rfl hQ0
    rw [xfun_some, xfun_some] at hPQ
    rw [Point.some.injEq]
    exact ⟨hPQ, by rw [hy0 x y h hPs, hy0 x' y' h' hQs]⟩
  have h1 := Finset.card_le_card_of_injOn xfun hmaps hinj
  have h2 : (X ^ 3 - X : F[X]).roots.toFinset.card ≤ 3 :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg)
  have h3 : s.card ≤ (s.erase 0).card + 1 := card_le_erase_add_one s
  omega

open scoped Classical in
theorem c3 (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓF : (ℓ : F) ≠ 0) (s : Finset (Wc F).Point)
    (hs : ∀ P ∈ s, ℓ • P = 0) : s.card ≤ ℓ ^ 2 := by
  rcases hℓ.eq_two_or_odd' with rfl | hodd
  · exact c3_two s hs
  · exact c3_odd ℓ (Nat.not_even_iff_odd.mpr hodd) hℓF s hs

end C3

section C1

theorem two_sq_aux (a A B u : ℤ) (h : A ^ 2 + B ^ 2 = a ^ 2 + 1)
    (hu : a * B - A = (a ^ 2 + 1) * u) : A ^ 2 = 1 ∨ A ^ 2 = a ^ 2 := by
  have hpos : (0 : ℤ) < a ^ 2 + 1 := by positivity
  have e : (a * A + B) ^ 2 + (a * B - A) ^ 2 = (a ^ 2 + 1) ^ 2 := by
    linear_combination (a ^ 2 + 1) * h
  have key : (a * A + B) ^ 2 = (a ^ 2 + 1) ^ 2 * (1 - u ^ 2) := by
    rw [hu] at e
    linear_combination e
  have hu2 : u ^ 2 ≤ 1 := by
    by_contra hc
    push_neg at hc
    have h1 : (1 - u ^ 2) ≤ -1 := by linarith
    have h2 : (a ^ 2 + 1) ^ 2 * (1 - u ^ 2) ≤ (a ^ 2 + 1) ^ 2 * (-1) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h3 := sq_nonneg (a * A + B)
    have h4 : (0 : ℤ) < (a ^ 2 + 1) ^ 2 := by positivity
    linarith
  have hu' : u = 0 ∨ u ^ 2 = 1 := by
    have h1 : -1 ≤ u := by nlinarith
    have h2 : u ≤ 1 := by nlinarith
    interval_cases u <;> simp
  have hp0 : (a ^ 2 + 1 : ℤ) ≠ 0 := hpos.ne'
  rcases hu' with rfl | hu1
  · right
    have hA : A = a * B := by linear_combination -hu
    have hB : (a ^ 2 + 1) * (B ^ 2 - 1) = 0 := by
      rw [hA] at h
      linear_combination h
    have hB1 : B ^ 2 = 1 := by
      have h5 := (mul_eq_zero.mp hB).resolve_left hp0
      linarith
    rw [hA, mul_pow, hB1, mul_one]
  · left
    have h0 : (a * A + B) ^ 2 = 0 := by
      rw [key, hu1]
      ring
    have hB : B = -(a * A) := by
      have h5 := (pow_eq_zero_iff (two_ne_zero)).mp h0
      linarith
    have hA : (a ^ 2 + 1) * (A ^ 2 - 1) = 0 := by
      rw [hB] at h
      linear_combination h
    have h5 := (mul_eq_zero.mp hA).resolve_left hp0
    linarith

theorem two_sq_unique (a : ℕ) (hp : (a ^ 2 + 1).Prime) (A B : ℤ)
    (h : A ^ 2 + B ^ 2 = (a : ℤ) ^ 2 + 1) : A ^ 2 = 1 ∨ A ^ 2 = (a : ℤ) ^ 2 := by
  have hpZ : Prime ((a : ℤ) ^ 2 + 1) := by
    have h1 := Nat.prime_iff_prime_int.mp hp
    push_cast at h1
    exact h1
  have hdvd : ((a : ℤ) ^ 2 + 1) ∣ (a * B - A) * (a * B + A) :=
    ⟨B ^ 2 - 1, by linear_combination -h⟩
  rcases hpZ.dvd_or_dvd hdvd with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact two_sq_aux a A B u h hu
  · have h' : (-A) ^ 2 + B ^ 2 = (a : ℤ) ^ 2 + 1 := by
      rw [neg_sq]
      exact h
    have h5 := two_sq_aux a (-A) B u h' (by rw [← hu]; ring)
    rwa [neg_sq] at h5

open scoped Classical in
theorem eight_dvd {F : Type*} [Field F] [NeZero (2 : F)] (i : F) (hi : i ^ 2 = -1) :
    8 ∣ Nat.card (Wc F).Point := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hi1 : 1 - i ≠ 0 := by
    intro h
    have h3 : i = 1 := by linear_combination -h
    rw [h3] at hi
    apply h2
    linear_combination hi
  have hP : (Wc F).Nonsingular i (1 - i) :=
    Wc_nonsingular h2 (by linear_combination (1 - i) * hi)
  obtain ⟨X', Y', hS, e, hX⟩ := dbl_X hP hi1
  have h4 : (4 : F) * (1 - i) ^ 2 ≠ 0 := by
    have h44 : (4 : F) = 2 * 2 := by norm_num
    rw [h44]
    exact mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 2 hi1)
  have hX0 : X' = 0 := by
    have h5 : X' * (4 * (1 - i) ^ 2) = 0 := by
      rw [hX, hi]
      ring
    exact (mul_eq_zero.mp h5).resolve_right h4
  subst hX0
  have hY0 : Y' = 0 := by
    have h5 := (Wc_equation _ _).mp hS.1
    have h6 : Y' ^ 2 = 0 := by
      rw [h5]
      ring
    exact (pow_eq_zero_iff (two_ne_zero)).mp h6
  subst hY0
  have hS2' : 2 • Point.some 0 0 hS = 0 := by
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃]
    simp
  obtain ⟨P, hPdef⟩ : ∃ P, P = Point.some i (1 - i) hP := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = Point.some 0 0 hS := ⟨_, rfl⟩
  rw [← hPdef, ← hSdef] at e
  have hS2 : 2 • S = 0 := by
    rw [hSdef]
    exact hS2'
  have hS0 : S ≠ 0 := by
    rw [hSdef]
    exact Point.some_ne_zero hS
  have hord : addOrderOf P = 4 := by
    have h5 := addOrderOf_eq_prime_pow (p := 2) (n := 1) (x := P)
      (by rw [pow_one, e]; exact hS0)
      (by rw [pow_succ, pow_one, mul_smul, e]; exact hS2)
    norm_num at h5
    exact h5
  have hT : (Wc F).Nonsingular 1 0 := Wc_nonsingular h2 (by ring)
  obtain ⟨T, hTdef⟩ : ∃ T, T = Point.some 1 0 hT := ⟨_, rfl⟩
  have hT2 : 2 • T = 0 := by
    rw [hTdef, two_nsmul]
    apply Point.add_self_of_Y_eq
    rw [Iut.Torsion.negY_eq (W := Wc F) Wc_a₁ Wc_a₃]
    simp
  have hT0 : T ≠ 0 := by
    rw [hTdef]
    exact Point.some_ne_zero hT
  have hTS : T ≠ S := by
    rw [hTdef, hSdef]
    intro h
    rw [Point.some.injEq] at h
    exact one_ne_zero h.1
  have hTH : T ∉ AddSubgroup.zmultiples P := by
    intro hmem
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have h5 : (2 * k) • P = 0 := by
      rw [mul_smul, hk, two_zsmul, ← two_nsmul, hT2]
    have h6 : ((addOrderOf P : ℕ) : ℤ) ∣ 2 * k := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h5
    rw [hord] at h6
    obtain ⟨c, hc⟩ := h6
    have hk2 : k = 2 * c := by
      push_cast at hc
      omega
    have h2P : (2 : ℤ) • P = S := by rw [two_zsmul, ← two_nsmul, e]
    have h2S : (2 : ℤ) • S = 0 := by rw [two_zsmul, ← two_nsmul, hS2]
    have h7 : T = c • S := by
      rw [← hk, hk2, mul_comm, mul_smul, h2P]
    rcases Int.even_or_odd' c with ⟨d, hd | hd⟩
    · apply hT0
      rw [h7, hd, mul_comm, mul_smul, h2S, smul_zero]
    · apply hTS
      rw [h7, hd, add_smul, mul_comm, mul_smul, h2S, smul_zero, zero_add, one_smul]
  have hq : addOrderOf (QuotientAddGroup.mk (s := AddSubgroup.zmultiples P) T) = 2 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, hT2]
      rfl
    · rw [Ne, QuotientAddGroup.eq_zero_iff]
      exact hTH
  have h8 := addOrderOf_dvd_natCard (QuotientAddGroup.mk (s := AddSubgroup.zmultiples P) T)
  have h9 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples P)
  rw [Nat.card_zmultiples, hord] at h9
  rw [hq] at h8
  obtain ⟨c, hc⟩ := h8
  rw [h9, hc]
  exact ⟨c, by ring⟩

theorem c1 (p a : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)] (hpa : p = a ^ 2 + 1) (h4 : 4 ∣ a) :
    Nat.card (Wc (ZMod p)).Point = a ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := h4
  have ha4 : 4 ≤ a := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      subst hm
      subst hpa
      exact absurd hp (by norm_num)
    · omega
  have hsq : 4 * a ≤ a ^ 2 := by nlinarith
  have hp2 : p ≠ 2 := by
    intro h
    linarith
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have hi : ((a : ZMod p)) ^ 2 = -1 := by
    have h1 : ((a ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
      rw [← hpa]
      exact ZMod.natCast_self p
    push_cast at h1
    linear_combination h1
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hi
    have h1 : (1 : ZMod p) = 0 := by linear_combination hi
    exact one_ne_zero h1
  have hneg : quadraticChar (ZMod p) (-1) = 1 := by
    rw [← hi]
    exact quadraticChar_sq_one' ha0
  obtain ⟨A, B, hAB, hsum⟩ := OMACM2.cm2B_exists_sq_add_sq_jac hF hneg (k := (-1 : ZMod p))
    (neg_ne_zero.mpr one_ne_zero)
  rw [ZMod.card] at hAB
  have hcurve : ((⟨0, 0, 0, -(1 : ℤ), 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))) = Wc (ZMod p) := by
    ext <;> simp [Wc, WeierstrassCurve.map]
  have hcount := OMACM2.cm2C_card_point_eq p hp2 1 (by simp)
  rw [hcurve] at hcount
  have hsum' : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - ((1 : ℤ) : ZMod p) * x)
      = -(2 * A) := by
    rw [← hsum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    push_cast
    ring
  rw [hsum'] at hcount
  have h8 := eight_dvd (a : ZMod p) hi
  have hA := two_sq_unique a (by rw [← hpa]; exact hp) A B (by rw [hAB]; exact_mod_cast hpa)
  have hpZ : (p : ℤ) = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hpa
  have hcast : (Nat.card (Wc (ZMod p)).Point : ℤ) = (a : ℤ) ^ 2 + 2 - 2 * A := by
    linarith [hcount, hpZ]
  obtain ⟨c, hc⟩ := h8
  have hc' : (Nat.card (Wc (ZMod p)).Point : ℤ) = 8 * c := by exact_mod_cast hc
  have haZ : (a : ℤ) = 4 * m := by exact_mod_cast hm
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (m : ℤ) ^ 2 := ⟨_, rfl⟩
  have hA1 : A = 1 := by
    rcases hA with h1 | h1
    · have h2 : (A - 1) * (A + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exfalso
        have hA' : A = -1 := by linarith
        rw [hA', haZ] at hcast
        have h5 : (8 : ℤ) * c = 16 * M + 4 := by
          rw [← hc', hcast, hM]
          ring
        omega
    · have h2 : (A - a) * (A + a) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exfalso
        have hA' : A = a := by linarith
        rw [hA', haZ] at hcast
        have h5 : (8 : ℤ) * c = 16 * M - 8 * m + 2 := by
          rw [← hc', hcast, hM]
          ring
        omega
      · exfalso
        have hA' : A = -a := by linarith
        rw [hA', haZ] at hcast
        have h5 : (8 : ℤ) * c = 16 * M + 8 * m + 2 := by
          rw [← hc', hcast, hM]
          ring
        omega
  rw [hA1] at hcast
  have h6 : (Nat.card (Wc (ZMod p)).Point : ℤ) = ((a ^ 2 : ℕ) : ℤ) := by
    rw [hcast]
    push_cast
    ring
  exact_mod_cast h6

end C1

section Final

open scoped Classical in
theorem main_generic {F : Type*} [Field F] [NeZero (2 : F)] (a : ℕ) (ha : 0 < a)
    (hcard : Nat.card (Wc F).Point = a ^ 2) (h4 : 4 ∣ a) (i : F) (hi : i ^ 2 = -1)
    (hps : ∀ x₀ : F, ((Wc F).ΨSq (a : ℤ)).eval x₀ *
      ((x₀ ^ 2 + 1) ^ 2 * ((Wc F).ΨSq (a : ℤ)).eval x₀
        + 4 * (x₀ ^ 3 - x₀) * ((Wc F).Φ (a : ℤ)).eval x₀) = 0)
    (hℓ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → (ℓ : F) ≠ 0) :
    Nonempty ((Wc F).Point ≃+ (ZMod a × ZMod a)) := by
  haveI : Finite (Wc F).Point :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 ha.ne')
  have hLag : ∀ P : (Wc F).Point, (a * a) • P = 0 := by
    intro P
    rw [← pow_two, ← hcard]
    exact card_nsmul_eq_zero'
  have hexp := pt_core a h4 i hi hps hLag
  exact c4 a ha hcard hexp (fun ℓ hℓp hℓa s hs => c3 ℓ hℓp (hℓ ℓ hℓp hℓa) s hs)

theorem main_inst (p a : ℕ) [Fact p.Prime] [inst : DecidableEq (ZMod p)] (h8 : p % 8 = 1)
    (hpa : p = a ^ 2 + 1) : Nonempty ((Wc (ZMod p)).Point ≃+ (ZMod a × ZMod a)) := by
  obtain rfl : inst = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h3 := Nat.le_of_dvd (by norm_num) h1
    have h5 := hp.two_le
    omega
  haveI : NeZero (2 : ZMod p) := ⟨h2⟩
  have h4 : 4 ∣ a := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ a = 4 * q + r :=
      ⟨a / 4, a % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 4).symm⟩
    have e : (4 * q + r) ^ 2 + 1 = 8 * (2 * q ^ 2 + q * r) + (r ^ 2 + 1) := by ring
    rw [e] at hpa
    interval_cases r <;> omega
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      subst hpa
      exact absurd hp (by norm_num)
    · exact h
  have hi : ((a : ZMod p)) ^ 2 = -1 := by
    have h1 : ((a ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
      rw [← hpa]
      exact ZMod.natCast_self p
    push_cast at h1
    linear_combination h1
  have hℓ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → (ℓ : ZMod p) ≠ 0 := by
    intro ℓ hℓp hℓa h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 := Nat.le_of_dvd hℓp.pos h0
    have h3 := Nat.le_of_dvd ha0 hℓa
    nlinarith
  exact main_generic (F := ZMod p) a ha0 (c1 p a hpa h4) h4 (a : ZMod p) hi
    (pt_hps p a hpa h4) hℓ

end Final

end Mo275852

theorem OMA.solution : type_of% @OMA.S_mo_275852.main := by
  intro p a hF h8 hpa
  exact Mo275852.main_inst p a h8 hpa
