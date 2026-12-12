import OMAReductions.R_mo_196609_R1

-- Reduction mo-196609.R1.H4.R1 of step mo-196609.R1.H4
-- Credit: @theopavlove

namespace OMA.R_mo_196609_R1_H4_R1

-- Lift a smaller D(-1) triple, according to the rank of the new entry m.
-- Only the three shifted square tests remain on the lift.
def H1 : Prop :=
  ∀ a b m d u v : ℤ, 13 ≤ a → a < b → 2 ≤ m → m < a →
    d^2 = a*b-1 → u^2 = a*m-1 → v^2 = b*m-1 →
    ¬ IsSquare a → ¬ IsSquare (a-1) →
    (17 < a ∨ (¬ IsSquare b ∧ ¬ IsSquare (b-1))) →
    let n := (2*a*b-1)*m-a-b+2*d*u*v
    let c := 2*(2*a*b-1)*n+2*(a+b)-m
    a+b < n → m < n → 64*b^3 < c →
    IsSquare (a*b-a-b+c) → IsSquare (b*c-b-c+a) → IsSquare (c*a-c-a+b) → False

def H2 : Prop :=
  ∀ a b m d u v : ℤ, 13 ≤ a → a < b → 2 ≤ m → a < m → m < b →
    d^2 = a*b-1 → u^2 = a*m-1 → v^2 = b*m-1 →
    ¬ IsSquare a → ¬ IsSquare (a-1) →
    (17 < a ∨ (¬ IsSquare b ∧ ¬ IsSquare (b-1))) →
    let n := (2*a*b-1)*m-a-b+2*d*u*v
    let c := 2*(2*a*b-1)*n+2*(a+b)-m
    a+b < n → m < n → 64*b^3 < c →
    IsSquare (a*b-a-b+c) → IsSquare (b*c-b-c+a) → IsSquare (c*a-c-a+b) → False

def H3 : Prop :=
  ∀ a b m d u v : ℤ, 13 ≤ a → a < b → 2 ≤ m → b < m →
    d^2 = a*b-1 → u^2 = a*m-1 → v^2 = b*m-1 →
    ¬ IsSquare a → ¬ IsSquare (a-1) →
    (17 < a ∨ (¬ IsSquare b ∧ ¬ IsSquare (b-1))) →
    let n := (2*a*b-1)*m-a-b+2*d*u*v
    let c := 2*(2*a*b-1)*n+2*(a+b)-m
    a+b < n → m < n → 64*b^3 < c →
    IsSquare (a*b-a-b+c) → IsSquare (b*c-b-c+a) → IsSquare (c*a-c-a+b) → False

-- One half-step changes the sign of the square offset.
lemma halfStep {a b c d x y e : ℤ} (hd : d^2 = a*b-1)
    (hx : x^2 = a*c-e) (hy : y^2 = b*c-e) :
    (a*y-d*x)^2 = a*((2*a*b-1)*c-(a+b)*e-2*d*x*y)+e := by
  rw [sub_sq, mul_pow, mul_pow, hx, hy, hd]
  ring

lemma recover {a b c d x y e : ℤ} (ha : 0 < a) (hd : d^2 = a*b-1)
    (hx : x^2 = a*c-e) (hy : y^2 = b*c-e) :
    let n := (2*a*b-1)*c-(a+b)*e-2*d*x*y
    c = (2*a*b-1)*n+(a+b)*e+2*d*(a*y-d*x)*(b*x-d*y) := by
  intro n
  have hz : (a*y-d*x)^2 = a*n+e := halfStep hd hx hy
  have ht : (b*x-d*y)^2 = b*n+e := by
    convert halfStep (show d^2 = b*a-1 by rw [mul_comm b, hd]) hy hx using 1
    dsimp [n]
    ring
  have inv : d*(a*y-d*x)+a*(b*x-d*y) = x := by
    linear_combination -x * hd
  apply mul_left_cancel₀ ha.ne'
  have h := congrArg (fun w : ℤ => w^2) inv
  rw [add_sq, mul_pow, mul_pow, hz, ht, hd, hx] at h
  linear_combination -h

lemma notEqual {a m u : ℤ} (ha : 2 ≤ a) (h : u^2 = a*m-1) : m ≠ a := by
  rintro rfl
  have s : |u| < m := by nlinarith [sq_abs u, abs_nonneg u]
  nlinarith [sq_abs u, abs_nonneg u, show |u| ≤ m-1 by omega]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_196609_R1.H4 := by
  intro h₁ h₂ h₃ a b c ha hab hbc hc na na' hb _ hs
  obtain ⟨hd,hY,hX,hw,hk,hl⟩ := hs
  obtain ⟨d,d0,hd⟩ := OMA.R_mo_196609_R1.root hd
  obtain ⟨x,x0,hx⟩ := OMA.R_mo_196609_R1.root hX
  obtain ⟨y,y0,hy⟩ := OMA.R_mo_196609_R1.root hY
  rw [mul_comm c] at hx
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  let n := (2*a*b-1)*c-(a+b)*1-2*d*x*y
  let z := a*y-d*x
  let t := b*x-d*y
  have hz : z^2 = a*n+1 := halfStep hd hx hy
  have ht : t^2 = b*n+1 := by
    convert halfStep (show d^2 = b*a-1 by rw [mul_comm b, hd]) hy hx using 1
    dsimp [n]
    ring
  have cEq : c = (2*a*b-1)*n+(a+b)*1+2*d*z*t := recover a0 hd hx hy
  let m := (2*a*b-1)*n-(a+b)*(-1)-2*d*z*t
  let u := a*t-d*z
  let v := b*z-d*t
  have hz' : z^2 = a*n-(-1) := by omega
  have ht' : t^2 = b*n-(-1) := by omega
  have hu : u^2 = a*m-1 := by simpa only [u, m, sub_eq_add_neg] using halfStep hd hz' ht'
  have hv : v^2 = b*m-1 := by
    convert halfStep (show d^2 = b*a-1 by rw [mul_comm b, hd]) ht' hz' using 1
    dsimp [m]
    ring
  have nEq : n = (2*a*b-1)*m-a-b+2*d*u*v := by
    have e : n = (2*a*b-1)*m+(a+b)*(-1)+2*d*u*v := recover a0 hd hz' ht'
    linarith only [e]
  have cLift : c = 2*(2*a*b-1)*n+2*(a+b)-m := by
    dsimp [m]
    linear_combination cEq
  have m2 : 2 ≤ m := by
    have mp : 0 < m := by
      by_contra! H
      nlinarith [mul_nonpos_of_nonneg_of_nonpos a0.le H]
    by_contra! H
    have me : m = 1 := by omega
    exact na' ⟨u, by rw [me, mul_one, pow_two] at hu; exact hu.symm⟩
  have ab : 5 ≤ a*b := by nlinarith
  have np : 0 ≤ n := by
    by_contra! H
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*a*b-1 by linarith) H.le]
  have nA : a+b < n := by
    by_contra! H
    have nb : n ≤ 2*b := by omega
    have e := mul_le_mul_of_nonneg_left nb (show 0 ≤ 2*a*b-1 by linarith)
    nlinarith only [e,cLift,hc,m2,hab,b0,mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg b),
      show 0 ≤ b^3 by positivity]
  have prod : c*m = (n+(a+b))^2-4*d^2 := by
    rw [cEq]
    dsimp [m]
    linear_combination -4*d^2*t^2*hz - 4*d^2*(a*n+1)*ht - 4*(a*b*n^2+(a+b)*n)*hd
  have cn : 4*n < c := by
    have p : a*b*n < c := by
      apply lt_of_mul_lt_mul_right _ c0.le
      have eq : n*((2*a*b-1)*c-(a+b)+2*d*x*y) = (c-(a+b))^2-4*d^2 := by
        dsimp [n]
        linear_combination -4*d^2*y^2*hx - 4*d^2*(a*c-1)*hy - 4*(a*b*c^2-(a+b)*c)*hd
      have k : a*b*c ≤ (2*a*b-1)*c-(a+b)+2*d*x*y := by
        nlinarith only [mul_le_mul_of_nonneg_right ab c0.le, hab, hbc, c0,
          show 0 ≤ 2*d*x*y by positivity]
      nlinarith only [eq,mul_le_mul_of_nonneg_left k np, sq_nonneg d,
        mul_pos (show 0 < a+b by omega) (show 0 < 2*c-(a+b) by omega)]
    nlinarith only [p, mul_le_mul_of_nonneg_right ab np, np]
  have mn : m < n := by
    by_contra! H
    nlinarith only [prod,mul_le_mul_of_nonneg_left H c0.le,sq_nonneg d,
      mul_nonneg (sub_nonneg.mpr cn.le) np,
      mul_pos (show 0 < n-(a+b) by omega) (show 0 < 3*n+(a+b) by omega)]
  have ma := notEqual (by omega : 2 ≤ a) hu
  have mb := notEqual (by omega : 2 ≤ b) hv
  rcases lt_or_gt_of_ne ma with h|h
  · have k := h₁ a b m d u v ha hab m2 h hd hu hv na na' hb
    dsimp only at k
    rw [← nEq, ← cLift] at k
    exact k nA mn hc hw hk hl
  rcases lt_or_gt_of_ne mb with g|g
  · have k := h₂ a b m d u v ha hab m2 h g hd hu hv na na' hb
    dsimp only at k
    rw [← nEq, ← cLift] at k
    exact k nA mn hc hw hk hl
  · have k := h₃ a b m d u v ha hab m2 g hd hu hv na na' hb
    dsimp only at k
    rw [← nEq, ← cLift] at k
    exact k nA mn hc hw hk hl

end OMA.R_mo_196609_R1_H4_R1
