import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A056777, integer separation for the cubic root

Credit: @para1lel, building on the cubic of @ali-hamdan-007 (#6850, #9935).
Write h = x - q. Divide the cubic by p² + p - 1 to obtain a small integer w.
The resulting two quadratics reconstruct p and have a sextic resultant in x.
Separating the two leading terms of its expansion at infinity over the integers
forces h < 10000 w⁴. In particular q² < 640000 h⁵. The two remaining searches
are finite for each w, with no degree-sixteen divisibility test.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 600000 in
private lemma gap_growth (p q x h w : ℤ) (hq : 4000 ≤ q) (hx : q+6 ≤ x) (hp : x < p)
    (hh : h = x-q) (A : w*(p^2+p-1) = h*((2*x+3)*p-x^2-2)+12)
    (B : 2*w = 2*h*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1))
    (hw : 12 ≤ w) (hl : p^2 < q^3) :
    w < h ∧ w^2*q < 8*h^3 ∧ (100*w ≤ h → h^3 ≤ w^2*x) := by
  have hq0 : 0 < q := by omega
  have hx0 : 0 < x := by omega
  have hp0 : 0 < p := by omega
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  have hpq : 50*p < q^2 := by
    have hs : (50*p)^2 < (q^2)^2 := by
      linarith only [hl, mul_le_mul_of_nonneg_right (show 2500 ≤ q by omega)
        (show 0 ≤ q^3 by positivity)]
    by_contra! hle
    linarith only [hs, mul_self_le_mul_self (sq_nonneg q) hle]
  have hb : q*x^2 < 2*h*(p^2-(x+1)*p+x+2) := by
    linarith only [B, hw, mul_nonneg hx0.le (show 0 ≤ x-q-1 by omega)]
  -- The second identity forces a gap large enough to dominate the 2*x term in A.
  have hgap : q ≤ 5*(p-x-1) := by
    by_contra! hsmall
    have hbound : 5*(p^2-(x+1)*p+x+2) ≤ (2*q+10)*x := by
      linarith only [mul_lt_mul_of_pos_right hsmall hp0,
        mul_le_mul_of_nonneg_left (show p ≤ 2*x by omega) hq0.le,
        show 2 ≤ x by omega]
    linarith only [hb, mul_le_mul_of_nonneg_left hbound hh0.le,
      mul_le_mul_of_nonneg_right (show h ≤ x by omega) (show 0 ≤ (2*q+10)*x by positivity),
      mul_le_mul_of_nonneg_right (show 20 ≤ q by omega) (sq_nonneg x)]
  have hd : 2 < (p-x-1)^2 - 2*x := by
    linarith only [hpq, mul_self_le_mul_self hq0.le hgap, show x+1 ≤ p by omega]
  have hwh : w < h := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^2+p-1 by
      linarith only [sq_nonneg p, show 1 ≤ p by omega])
    linarith only [A, mul_lt_mul_of_pos_left hd hh0, show 6 ≤ h by omega]
  have hup : w*p < 2*h*x := by
    have hxp : 3*p < x^2 := by
      linarith only [hpq, hp0, mul_self_le_mul_self hq0.le (show q ≤ x by omega)]
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [A, mul_lt_mul_of_pos_left hxp hh0, show 6 ≤ h by omega,
      mul_nonneg hw0.le (show 0 ≤ p-1 by omega)]
  have hbp : q*x^2 < 2*h*p^2 := by
    have hc : 0 ≤ (x+1)*p-x-2 := by
      linarith only [mul_nonneg hx0.le (show 0 ≤ p-1 by omega), show 2 ≤ p by omega]
    linarith only [hb, mul_nonneg hh0.le hc]
  refine ⟨hwh, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
    calc
      w^2*q*x^2 = w^2*(q*x^2) := by ring
      _ < w^2*(2*h*p^2) := mul_lt_mul_of_pos_left hbp (by positivity)
      _ = 2*h*((w*p)*(w*p)) := by ring
      _ ≤ 2*h*((2*h*x)*(2*h*x)) :=
        mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hup.le) (by positivity)
      _ = 8*h^3*x^2 := by ring
  · intro hbig
    have hlo : h*x ≤ w*(p+1) := by
      apply le_of_mul_le_mul_right _ hp0
      have hc : 0 ≤ (x+3)*p-x^2-2 := by
        linarith only [mul_lt_mul_of_pos_left hp hx0, show 1 ≤ p by omega]
      linarith only [A, mul_nonneg hh0.le hc, hw0]
    have hfar : 2*(x+2) ≤ p := by
      have hpx : 100*x ≤ p+1 := by
        apply le_of_mul_le_mul_left _ hw0
        linarith only [hlo, mul_le_mul_of_nonneg_right hbig hx0.le]
      omega
    have hcube : h*(p+1)^2 ≤ x^3 := by
      have hc : 2 ≤ p^2-2*(x+2)*p+2*x+3 := by
        linarith only [mul_le_mul_of_nonneg_right hfar hp0.le, hx0]
      have hprod : (q+1)*x*(x-1) ≤ x^3 := by
        linarith only [mul_le_mul_of_nonneg_right (show q+1 ≤ x by omega) (sq_nonneg x),
          mul_nonneg (show 0 ≤ q+1 by omega) hx0.le]
      linarith only [B, hprod, mul_le_mul_of_nonneg_left hc hh0.le, hwh]
    apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
    calc
      h^3*x^2 = h*((h*x)*(h*x)) := by ring
      _ ≤ h*((w*(p+1))*(w*(p+1))) :=
        mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hlo) hh0.le
      _ = w^2*(h*(p+1)^2) := by ring
      _ ≤ w^2*x^3 := mul_le_mul_of_nonneg_left hcube (sq_nonneg w)
      _ = w^2*x*x^2 := by ring

private lemma gap_residue (p q x h w : ℤ) (hq : 4000 ≤ q) (hx : q+6 ≤ x)
    (hp : x < p) (hh : h = x-q)
    (A : w*(p^2+p-1) = h*((2*x+3)*p-x^2-2)+12)
    (B : 2*w = 2*h*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1))
    (hp4 : p%4 = 3) (hq8 : q%8 = 3) (hp5 : p%5 = 3) (hq5 : q%5 = 2)
    (hx2 : x%2 = 1) : 12 ≤ w ∧ w%8 = 4 ∧ (w%5 = 2 ∨ w%5 = 3) := by
  have hw : 0 < w := by
    have hpos : 0 < h := by omega
    have he : 0 < (2*x+3)*p-x^2-2 := by
      nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < 2*x+3 by omega)]
    apply pos_of_mul_pos_left (b := p^2+p-1)
    · rw [A]
      positivity
    · nlinarith [sq_nonneg p]
  have hw8 : w%8 = 4 := by
    have hh2 : 2 ∣ h := by omega
    have he4 : 4 ∣ (2*x+3)*p-x^2-2 := by
      have hp' : 4 ∣ p+1 := by omega
      have hx' : 2 ∣ x+1 := by omega
      rw [show (2*x+3)*p-x^2-2 = (2*x+3)*(p+1)-(x+1)*(x+1)-4 by ring]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp' _) (mul_dvd_mul hx' hx')) (dvd_refl _)
    have he8 : h*((2*x+3)*p-x^2-2) ≡ 0 [ZMOD 8] :=
      Int.modEq_zero_iff_dvd.mpr (mul_dvd_mul hh2 he4)
    have hp8 : p%8 ≡ p [ZMOD 8] := by simp [Int.ModEq]
    have hc : w*((p%8)^2+p%8-1) ≡ 4 [ZMOD 8] := by
      calc
        _ ≡ w*(p^2+p-1) [ZMOD 8] := by gcongr
        _ = _ := A
        _ ≡ 0+12 [ZMOD 8] := by gcongr
        _ ≡ 4 [ZMOD 8] := by decide
    unfold Int.ModEq at hc
    rcases (show p%8 = 3 ∨ p%8 = 7 by omega) with r | r <;> norm_num [r] at hc <;> omega
  have hw5 : w%5 = 2 ∨ w%5 = 3 := by
    have hp' : p ≡ 3 [ZMOD 5] := hp5
    have hq' : q ≡ 2 [ZMOD 5] := hq5
    have hx' : x ≡ x%5 [ZMOD 5] := by simp [Int.ModEq]
    have ha : w*(3^2+3-1) ≡ (x%5-2)*((2*(x%5)+3)*3-(x%5)^2-2)+12 [ZMOD 5] := by
      calc
        _ ≡ w*(p^2+p-1) [ZMOD 5] := by have := hp'.symm; gcongr
        _ = _ := A
        _ ≡ _ [ZMOD 5] := by rw [hh]; gcongr
    have hb : 2*w ≡ 2*(x%5-2)*(3^2-(x%5+1)*3+x%5+2)-(2+1)*(x%5)*(x%5-1) [ZMOD 5] := by
      rw [B, hh]
      gcongr
    unfold Int.ModEq at ha hb
    rcases (show x%5 = 0 ∨ x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 by omega) with
      r | r | r | r | r <;> norm_num [r] at ha hb <;> omega
  exact ⟨by omega, hw8, hw5⟩


private lemma stronger_residue (p q x h w : ℤ) (hh : h = x-q)
    (A : w*(p^2+p-1) = h*((2*x+3)*p-x^2-2)+12)
    (B : 2*w = 2*h*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1))
    (hp4 : p%4=3) (hq8 : q%8=3) (hx2 : x%2=1) (hw8 : w%8=4) : w%16=4 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, p = 4*i+3 := ⟨p/4,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, q = 8*j+3 := ⟨q/8,by omega⟩
  subst h
  rcases (show x%4=1 ∨ x%4=3 by omega) with hx|hx
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, x = 4*k+1 := ⟨x/4,by omega⟩
    ring_nf at B
    omega
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, x = 4*k+3 := ⟨x/4,by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l : ℤ, w = 8*l+4 := ⟨w/8,by omega⟩
    ring_nf at A
    omega

private lemma quotient_exists (p q x : ℤ) (hq8 : q%8=3)
    (root : q*((p^2+p+1)*x^2-(2*p^3+p^2+p+1)*x+2*p^4) =
      2*x^3-(p^2+p+1+2*p^3)*x^2+(2*p^4+p^2+p-1)*x-24) :
    ∃ w : ℤ, w*(p^2+p-1) = (x-q)*((2*x+3)*p-x^2-2)+12 ∧
      2*w = 2*(x-q)*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1) := by
  obtain ⟨j,hj⟩ : 2 ∣ q+1 := by omega
  refine ⟨(x-q)*(p^2-(x+1)*p+x+2)-j*x*(x-1), ?_, by rw [hj]; ring⟩
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination -root + x*(x-1)*(p^2+p-1)*hj


/-- For a root of the sextic, the nearest integer to the first two terms
of the expansion at infinity would make the leading remainder vanish.
Its sign is forced by the residue of the smaller quotient modulo eight. -/
private lemma integer_gap (e a t x h w : ℤ)
    (hw : 12 ≤ w) (hw8 : w%8 = 4) (hh : 10000*w^4 ≤ h)
    (hx : 10000*h^2*w^2 ≤ x)
    (ha : a = w*((w-24)*h^2-4*h*w+28*w))
    (ht : |t| ≤ 160000*h^4*x^3)
    (hy : (e*(2*x-h+6)+a)*x^4 + t = 0) : False := by
  have hw1 : 1 ≤ w := by omega
  have hw4 : w ≤ w^4 := by simpa using pow_le_pow_right₀ hw1 (show 1 ≤ 4 by decide)
  have hw2 : 144 ≤ w^2 := by nlinarith
  have hh1 : 1 ≤ h := by omega
  have hh2 : h ≤ h^2 := by nlinarith
  have hhw : h ≤ h^2*w^2 := by nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg h)]
  have hhw2 : h^2 ≤ h^2*w^2 := by nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg h)]
  have xp : 0 < x := by linarith only [hx,hh1,hhw]
  have xpos : 0 ≤ 2*x-h+6 := by linarith only [hx,hh1,hhw]
  have hs : 4*h*w ≤ h^2 := by nlinarith [mul_le_mul_of_nonneg_left (show 4*w ≤ h by omega) (show 0 ≤ h by omega)]
  have hs' : 28*w ≤ 4*h*w := by nlinarith
  have ha1 : h^2 ≤ |a| := by
    have dis : w ≤ 20 ∨ 28 ≤ w := by omega
    rcases dis with low|high
    · have hi : (w-24)*h^2-4*h*w+28*w ≤ -h^2 := by
        nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg h)]
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ w by omega),
        mul_le_mul_of_nonneg_right hw1 (sq_nonneg h)] : h^2 ≤ -a) (neg_le_abs a)
    · have lo : h^2 ≤ (w-24)*h^2-4*h*w+28*w := by
        nlinarith [mul_le_mul_of_nonneg_right high (sq_nonneg h)]
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ w by omega),
        mul_le_mul_of_nonneg_right hw1 (sq_nonneg h)] : h^2 ≤ a) (le_abs_self a)
  have ha2 : |a| ≤ 3*h^2*w^2 := by
    have h₀ := mul_le_mul_of_nonneg_right (show 24 ≤ 2*w by omega) (sq_nonneg h)
    have hlo : -(3*w*h^2) ≤ (w-24)*h^2-4*h*w+28*w := by nlinarith
    have hhi : (w-24)*h^2-4*h*w+28*w ≤ 3*w*h^2 := by nlinarith
    rw [ha, abs_le]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hlo (show 0 ≤ w by omega),
      mul_le_mul_of_nonneg_left hhi (show 0 ≤ w by omega)]
  have tight : |e*(2*x-h+6)+a| < h^2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ x^4 by positivity)
    have hx' : 160000*h^4*x^3 < h^2*x^4 := by
      have h16 : 160000*h^2 < x := by
        nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg h)]
      nlinarith only [mul_lt_mul_of_pos_right h16 (show 0 < h^2*x^3 by positivity)]
    rw [← abs_of_pos (show 0 < x^4 by positivity), ← abs_mul]
    rw [show (e*(2*x-h+6)+a)*x^4 = -t by linarith only [hy], abs_neg, abs_of_pos (show 0 < x^4 by positivity)]
    exact ht.trans_lt hx'
  rw [abs_lt] at tight
  rw [abs_le] at ha2
  rcases lt_trichotomy e 0 with neg|zero|pos
  · linarith [mul_le_mul_of_nonneg_right (show e ≤ -1 by omega) xpos]
  · subst e; simp only [zero_mul, zero_add] at tight
    exact (not_lt_of_ge ha1) (abs_lt.mpr tight)
  · linarith [mul_le_mul_of_nonneg_right (show 1 ≤ e by omega) xpos]


private lemma two_quadratics (p a b c d e f : ℤ)
    (A : a*p^2+b*p+c = 0) (B : d*p^2+e*p+f = 0) :
    (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e) = 0 := by
  have h₁ : a*f-c*d = -(a*e-b*d)*p := by linear_combination a*B-d*A
  have h₂ : b*f-c*e = (a*e-b*d)*p^2 := by linear_combination b*B-e*A
  rw [h₁,h₂]; ring

private lemma tail_bound (c₃ c₂ c₁ c₀ h x : ℤ) (hx : 1 ≤ x)
    (c3 : |c₃| ≤ 10000*h^4) (c2 : |c₂| ≤ 10000*h^4)
    (c1 : |c₁| ≤ 10000*h^4) (c0 : |c₀| ≤ 10000*h^4) :
    |4*(c₃*x^3+c₂*x^2+c₁*x+c₀)| ≤ 160000*h^4*x^3 := by
  have l (c : ℤ) (m : ℕ) (hm : m ≤ 3) (hc : |c| ≤ 10000*h^4) :
      |c*x^m| ≤ 10000*h^4*x^3 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ x^m by positivity)]
    exact mul_le_mul hc (pow_le_pow_right₀ hx hm) (by positivity) (by positivity)
  have h3 := abs_le.mp (l _ _ le_rfl c3)
  have h2 := abs_le.mp (l _ 2 (by decide) c2)
  have h1 := abs_le.mp (l _ 1 (by decide) c1)
  have h0 := abs_le.mp (l _ 0 (by decide) c0)
  rw [abs_le]
  constructor <;> linarith only [h3.1,h3.2,h2.1,h2.2,h1.1,h1.2,h0.1,h0.2]

set_option maxHeartbeats 2000000 in
private lemma second_gap (p q x h w : ℤ) (hq : 4000 ≤ q) (hx : q+6 ≤ x)
    (hh : h = x-q) (A : w*(p^2+p-1) = h*((2*x+3)*p-x^2-2)+12)
    (B : 2*w = 2*h*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1))
    (hw : 12 ≤ w) (hw8 : w%8 = 4) (hg : 100*w ≤ h → h^3 ≤ w^2*x) :
    h < 10000*w^4 := by
  by_contra! big
  have wh : w ≤ w^4 := by simpa using pow_le_pow_right₀ (show 1 ≤ w by omega) (show 1 ≤ 4 by decide)
  have hxx : 10000*h^2*w^2 ≤ x := by
    have hp : 0 < w^2 := by positivity
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hg (by omega), mul_le_mul_of_nonneg_right big (sq_nonneg h)]
  let c₃ := 2*(6*h^4 - 7*h^3*w - 5*h^3 + 2*h^2*w^2 + 9*h^2*w - 7*h*w^2 - 24*h*w + 2*w^3)
  let c₂ := 62*h^4 - 76*h^3*w + 24*h^3 + 31*h^2*w^2 - 18*h^2*w - 4*h*w^3 + 4*h*w^2 + w^2
  let c₁ := -2*(-37*h^4 + 51*h^3*w - 129*h^3 - 24*h^2*w^2 + 61*h^2*w + 4*h*w^3 - 8*h*w^2 - 24*h*w + 2*w^3)
  let c₀ := 4*(16*h^4 - 32*h^3*w - 12*h^3 + 24*h^2*w^2 + 48*h^2*w + 144*h^2 - 8*h*w^3 - 24*h*w^2 + w^4)
  let e := 2*w^2*x-4*h*(2*h-w)^2+w^2*(h-6)
  let a := w*((w-24)*h^2-4*h*w+28*w)
  apply integer_gap e a (4*(c₃*x^3+c₂*x^2+c₁*x+c₀)) x h w hw hw8 big hxx rfl
  · apply tail_bound _ _ _ _ _ _ (by omega)
    all_goals
      dsimp only [c₃,c₂,c₁,c₀]
      obtain ⟨u,hu⟩ := Int.le.dest (show w ≤ h by omega)
      obtain ⟨v,hv⟩ := Int.le.dest (show 1 ≤ w by omega)
      rw [← hu,← hv,abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  · have eq := two_quadratics p w (w-h*(2*x+3)) (h*(x^2+2)-12-w)
      (2*h) (-2*h*(x+1)) (2*h*(x+2)-(x-h+1)*x*(x-1)-2*w)
      (by linear_combination A) (by rw [show x-h = q by omega]; linear_combination -B)
    dsimp only [a,e,c₃,c₂,c₁,c₀]
    linear_combination 4*eq


private lemma reconstruct (p q x h w : ℤ) (hh : h = x-q) (hw : 12 ≤ w)
    (hx : 0 < x) (wh : w < h)
    (A : w*(p^2+p-1) = h*((2*x+3)*p-x^2-2)+12)
    (B : 2*w = 2*h*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1)) :
    (2*h^2*x^2+4*h^2-h*w*x^2-h*w*x-6*h*w-24*h+2*w^2+w*x^3-w*x) /
      (2*h*((2*h-w)*x+3*h-2*w)) = p := by
  have hd : 0 < 2*h*((2*h-w)*x+3*h-2*w) := by
    apply mul_pos (by omega)
    linarith [mul_pos (show 0 < 2*h-w by omega) hx]
  have eq : 2*h^2*x^2+4*h^2-h*w*x^2-h*w*x-6*h*w-24*h+2*w^2+w*x^3-w*x =
      2*h*((2*h-w)*x+3*h-2*w)*p := by
    rw [show q = x-h by omega] at B
    linear_combination 2*h*A + w*B
  rw [eq, Int.mul_ediv_cancel_left _ hd.ne']

private lemma gap_power (w h q : ℤ) (hw : 12 ≤ w) (wh : w < h) (hq : 4000 ≤ q)
    (bound : h < 10000*w^4) (upper : w^2*q < 8*h^3) : q^2 < 640000*h^5 := by
  have hh : 0 < h := by omega
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ w^4 by positivity)
  have hs : (w^2*q)^2 < (8*h^3)^2 := by gcongr
  linarith only [hs, mul_lt_mul_of_pos_right bound (show 0 < h^5 by positivity)]

/-- Quotient congruent to 2 modulo 5. -/
def H1 : Prop := ∀ w h q : ℤ, 0 < w → w%80 = 52 → w < h → h < 10000*w^4 →
    4000 ≤ q → w^2*q < 8*h^3 → q^2 < 640000*h^5 → q%40 = 27 →
    let x := q+h
    let p := (2*h^2*x^2+4*h^2-h*w*x^2-h*w*x-6*h*w-24*h+2*w^2+w*x^3-w*x) /
      (2*h*((2*h-w)*x+3*h-2*w))
    x < p → p%20 = 3 → p^2 < q^3 → q.toNat.Prime → x.toNat.Prime → p.toNat.Prime →
    w*(p^2+p-1) = h*((2*x+3)*p-x^2-2)+12 →
    2*w = 2*h*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1) → False

/-- Quotient congruent to 3 modulo 5. -/
def H2 : Prop := ∀ w h q : ℤ, 0 < w → w%80 = 68 → w < h → h < 10000*w^4 →
    4000 ≤ q → w^2*q < 8*h^3 → q^2 < 640000*h^5 → q%40 = 27 →
    let x := q+h
    let p := (2*h^2*x^2+4*h^2-h*w*x^2-h*w*x-6*h*w-24*h+2*w^2+w*x^3-w*x) /
      (2*h*((2*h-w)*x+3*h-2*w))
    x < p → p%20 = 3 → p^2 < q^3 → q.toNat.Prime → x.toNat.Prime → p.toNat.Prime →
    w*(p^2+p-1) = h*((2*x+3)*p-x^2-2)+12 →
    2*w = 2*h*(p^2-(x+1)*p+x+2)-(q+1)*x*(x-1) → False
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro first second p q x pp pq px hp4 hq8 _ _ _ hl hp5 hq5 hq _ _ hx hp _ _ _
  dsimp only
  intro _ root _
  have hx2 : (x:ℤ)%2 = 1 := by
    have := px.eq_two_or_odd
    omega
  have q8 : (q:ℤ)%8 = 3 := by omega
  have p4 : (p:ℤ)%4 = 3 := by omega
  have q5 : (q:ℤ)%5 = 2 := by omega
  have p5 : (p:ℤ)%5 = 3 := by omega
  have lq : 4000 ≤ (q:ℤ) := by omega
  have lx : (q:ℤ)+6 ≤ x := by omega
  have lp : (x:ℤ) < p := by omega
  have ls : (p:ℤ)^2 < (q:ℤ)^3 := by exact_mod_cast hl
  let h := (x:ℤ)-q
  obtain ⟨w,A,B⟩ := quotient_exists p q x q8 root
  obtain ⟨hw, hw8, hw5⟩ := gap_residue p q x h w lq lx lp rfl A B p4 q8 p5 q5 hx2
  have hw16 := stronger_residue p q x h w rfl A B p4 q8 hx2 hw8
  obtain ⟨wh,upper,lower⟩ := gap_growth p q x h w lq lx lp rfl A B hw ls
  have bound := second_gap p q x h w lq lx rfl A B hw hw8 lower
  have power := gap_power w h q hw wh lq bound upper
  have eq := reconstruct p q x h w rfl hw (by omega) wh A B
  have ex : (q:ℤ)+h = x := by unfold h; ring
  have wp : 0 < w := by omega
  have qr : (q:ℤ)%40 = 27 := by omega
  have pr : (p:ℤ)%20 = 3 := by omega
  rcases hw5 with r|r
  · have claim := first w h q wp (by omega) wh bound lq upper power qr
    dsimp only at claim
    rw [ex, eq, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast] at claim
    exact claim lp pr ls pq px pp A B
  · have claim := second w h q wp (by omega) wh bound lq upper power qr
    dsimp only at claim
    rw [ex, eq, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast] at claim
    exact claim lp pr ls pq px pp A B

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H2_R1_H2_R1_H2_R1
