import OMAReductions.R_oeis_a066023_R1_H1_R1_H2_R1
import Mathlib


namespace LittleMimir.A066023.LowDeficit

private def ceiling (n : ℤ) : ℤ := n^2-n+1
private def F (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
private def G (n y : ℤ) : ℤ := (ceiling n-y)*(ceiling n-1-y)*(n^2-y)

private def scaledTriple (n s : ℤ) : ℤ :=
  (3*ceiling n-s)*(3*ceiling n-3-s)*(3*n^2-s)

/-- Three times the descending witness is the argument of this polynomial.
The value is 81 times its product with the deficit of the other three witnesses. -/
private def V (n s : ℤ) : ℤ := s*(27*F n-scaledTriple n s)

private theorem f_positive {n : ℤ} (hn : 2 ≤ n) : 0 < F n := by
  have hn0 : 0 ≤ n := by omega
  have hn1 : 0 ≤ n-1 := by omega
  rw [show F n = n^5*(n-1)+n^3*(n-1)+n*(n-1)+1 by unfold F; ring]
  positivity

private theorem f_gap {n : ℤ} (hn : 2 ≤ n) : G n 0 < F n := by
  have hn2 : 0 ≤ n-1 := by omega
  have h : F n-G n 0 = n^4*(n-1)+n*(n-1)+1 := by
    unfold F G ceiling
    ring
  have hpos : 0 < n^4*(n-1)+n*(n-1)+1 := by positivity
  omega

private theorem f_upper {n : ℤ} (hn : 2 ≤ n) : F n < n^6 := by
  have hn0 : 0 ≤ n-1 := by omega
  have hn1 : 0 < n-1 := by omega
  have h : n^6-F n = n^4*(n-1)+n^2*(n-1)+(n-1) := by unfold F; ring
  have hpos : 0 < n^4*(n-1)+n^2*(n-1)+(n-1) := by positivity
  omega

private theorem triple_anti {n a b : ℤ}
    (hn : 2 ≤ n) (hab : a ≤ b) (hb : b ≤ 3*(ceiling n-1)) :
    scaledTriple n b ≤ scaledTriple n a := by
  have h₁ : 0 ≤ 3*ceiling n-b := by omega
  have h₂ : 0 ≤ 3*ceiling n-3-b := by omega
  have h₃ : 0 ≤ 3*n^2-b := by unfold ceiling at hb; omega
  have ha₁ : 0 ≤ 3*ceiling n-a := by omega
  have ha₂ : 0 ≤ 3*ceiling n-3-a := by omega
  unfold scaledTriple
  apply mul_le_mul _ (by omega) h₃ (mul_nonneg ha₁ ha₂)
  exact mul_le_mul (by omega) (by omega) h₂ ha₁

private theorem residual_positive {n a : ℤ}
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hcap : a ≤ 3*(ceiling n-1)) :
    0 < 27*F n-scaledTriple n a := by
  have h := triple_anti hn ha hcap
  have he : scaledTriple n 0 = 27*G n 0 := by unfold scaledTriple G; ring
  rw [he] at h
  linarith only [h,f_gap hn]

private theorem V_mono {n a b : ℤ} (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hcap : b ≤ 3*(ceiling n-1)) :
    V n a ≤ V n b := by
  have hpos := residual_positive hn ha (hab.trans hcap)
  exact mul_le_mul hab (sub_le_sub_left (triple_anti hn hab hcap) _) hpos.le (ha.trans hab)

private theorem three_n_in_range {n : ℤ} (hn : 2 ≤ n) :
    3*n ≤ 3*(ceiling n-1) := by
  unfold ceiling
  nlinarith only [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-2 by omega)]

private theorem V_complete {n y r : ℤ} (he : y*(F n-G n y)=r*F n) :
    V n (3*y)=81*r*F n := by
  have h : scaledTriple n (3*y)=27*G n y := by unfold scaledTriple G; ring
  rw [V,h]
  linear_combination 81*he

private theorem at_n_bound {n : ℤ} (hn : 2 ≤ n) : V n (3*n) < 324*F n := by
  let x := n-2
  have hx : 0 ≤ x := by dsimp [x]; omega
  have h : 324*F n-V n (3*n) =
      324*x^5+3078*x^4+11421*x^3+20979*x^2+19035*x+6966 := by
    unfold V F scaledTriple ceiling
    dsimp [x]
    ring
  have hh : 0 < 324*x^5+3078*x^4+11421*x^3+20979*x^2+19035*x+6966 := by positivity
  omega

private theorem twice_at_lower {n : ℤ} (hn : 2 ≤ n) : V n (2*n) < 162*F n := by
  let x := n-2
  have hx : 0 ≤ x := by dsimp [x]; omega
  have h : 162*F n-V n (2*n) =
      108*x^5+1070*x^4+4084*x^3+7680*x^2+7096*x+2642 := by
    unfold V F scaledTriple ceiling
    dsimp [x]
    ring
  have hh : 0 < 108*x^5+1070*x^4+4084*x^3+7680*x^2+7096*x+2642 := by positivity
  omega

private theorem twice_at_upper {n : ℤ} (hn : 8 ≤ n) : 162*F n < V n (2*n+1) := by
  let x := n-8
  have hx : 0 ≤ x := by dsimp [x]; omega
  have h : V n (2*n+1)-162*F n =
      27*x^5+838*x^4+9814*x^3+51801*x^2+107968*x+25399 := by
    unfold V F scaledTriple ceiling
    dsimp [x]
    ring
  have hh : 0 < 27*x^5+838*x^4+9814*x^3+51801*x^2+107968*x+25399 := by positivity
  omega

private theorem no_twice {n y : ℤ} (hn : 2 ≤ n) (hy : 0 < y) (hyn : y ≤ n)
    (hycap : y ≤ ceiling n-2)
    (he : V n (3*y)=162*F n) : False := by
  by_cases h : 8 ≤ n
  · by_cases hlow : 3*y ≤ 2*n
    · have h := V_mono hn (by omega : 0 ≤ 3*y) hlow
        (le_trans (by omega : 2*n ≤ 3*n) (three_n_in_range hn))
      linarith only [h,he,twice_at_lower hn]
    · have h := V_mono hn (by omega : 0 ≤ 2*n+1) (by omega : 2*n+1 ≤ 3*y)
        (le_trans (by omega : 3*y ≤ 3*n) (three_n_in_range hn))
      linarith only [h,he,twice_at_upper (by omega)]
  · interval_cases n <;> interval_cases y <;> norm_num [V,F,scaledTriple,ceiling] at he
    all_goals norm_num [ceiling] at hycap

/-- Within one base of the endpoint, the cofactor falls short of the
descending witness by either one or three. -/
private theorem short_deficit {n y r : ℤ} (hn : 2 ≤ n) (hy : 0 < y) (hyn : y ≤ n)
    (hycap : y ≤ ceiling n-2)
    (he : y*(F n-G n y)=r*F n) : r=1 ∨ r=3 := by
  have hv := V_complete he
  have hpos : 0 < V n (3*y) := by
    apply mul_pos (by omega)
    apply residual_positive hn (by omega)
    exact le_trans (by omega : 3*y ≤ 3*n) (three_n_in_range hn)
  have hr : 0 < r := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (show 81*r ≤ 0 by omega) (f_positive hn).le
    linarith only [hpos,hv,hh]
  have hr4 : r < 4 := by
    by_contra! h
    have hm := V_mono hn (by omega : 0 ≤ 3*y) (by omega : 3*y ≤ 3*n) (three_n_in_range hn)
    have hh := mul_le_mul_of_nonneg_right (show 324 ≤ 81*r by omega) (f_positive hn).le
    linarith only [hm,hv,hh,at_n_bound hn]
  have hne : r ≠ 2 := by
    intro he
    subst r
    exact no_twice hn hy hyn hycap (by simpa using hv)
  omega

/-- Rewrite the cofactor relation in the descending witness coordinate. -/
private theorem deficit_equation {n t c : ℤ}
    (he : t*(t-1)*(t+n-1)*(ceiling n-t)=F n*c) :
    let y := ceiling n-t
    y*(F n-G n y)=(y-c)*F n := by
  dsimp [G]
  have he₀ : ceiling n-(ceiling n-t)=t := by ring
  have he₁ : ceiling n-1-(ceiling n-t)=t-1 := by ring
  have he₂ : n^2-(ceiling n-t)=t+n-1 := by unfold ceiling; ring
  rw [he₀,he₁,he₂]
  linear_combination -he

private theorem cofactor_lt_deficit {n y c : ℤ} (hn : 2 ≤ n) (hy : 0 < y)
    (hycap : y ≤ ceiling n-1) (he : y*(F n-G n y)=(y-c)*F n) : c < y := by
  have h := residual_positive hn (by omega : 0 ≤ 3*y)
    (by omega : 3*y ≤ 3*(ceiling n-1))
  have hg : scaledTriple n (3*y)=27*G n y := by unfold scaledTriple G; ring
  rw [hg] at h
  have hF : 0 < F n-G n y := by linarith
  have hyF := mul_pos hy hF
  rw [he] at hyF
  have hc := (mul_pos_iff_of_pos_right (f_positive hn)).mp hyF
  omega

private theorem lower_half_size {n t c : ℤ} (hn : 2 ≤ n) (ht : 1 < t) (hc : 0 < c)
    (hhalf : 2*t ≤ ceiling n)
    (he : t*(t-1)*(t+n-1)*(ceiling n-t)=F n*c) :
    c*n^4 < 2*(t+n-1)^3 ∧ (t-1)^3 < 4*c*n^4 := by
  let y := ceiling n-t
  let x := t+n-1
  have htn : 0 < t := by omega
  have htm : 0 < t-1 := by omega
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have hN : 0 < n := by omega
  have hycap : y ≤ n^2 := by dsimp [y,ceiling]; omega
  have heq : t*(t-1)*x*y=F n*c := he
  have hxlo : t ≤ x := by dsimp [x]; omega
  have hxlo' : t-1 < x := by dsimp [x]; omega
  have hGhi : t*(t-1)*x < x^3 := by
    rw [show x^3=(x*x)*x by ring]
    exact mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_right hxlo htm.le).trans_lt (mul_lt_mul_of_pos_left hxlo' hx)) hx
  have hGlo : (t-1)^3 < t*(t-1)*x := by
    rw [show (t-1)^3=(t-1)*(t-1)*(t-1) by ring]
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by omega : t-1<t) htm) htm).trans_le
      (mul_le_mul_of_nonneg_left hxlo'.le (by positivity))
  have hFhalf : n^6 < 2*F n := by
    have hb := mul_nonneg (show 0 ≤ n-2 by omega) (pow_nonneg hN.le 5)
    unfold F
    nlinarith only [hb,mul_nonneg (pow_nonneg hN.le 3) (show 0 ≤ n-1 by omega),
      mul_nonneg hN.le (show 0 ≤ n-1 by omega)]
  have hY4 : n^2 ≤ 4*y := by
    dsimp [y]
    unfold ceiling at hhalf ⊢
    nlinarith only [hhalf,sq_nonneg (n-1)]
  constructor
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg n)
    have hA := mul_lt_mul_of_pos_right hFhalf hc
    have hB := mul_lt_mul_of_pos_right hGhi hy
    have hC := mul_le_mul_of_nonneg_left hycap (pow_nonneg hx.le 3)
    nlinarith only [hA,hB,hC,heq]
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg n)
    have hA := mul_lt_mul_of_pos_right (f_upper hn) hc
    have hB := mul_lt_mul_of_pos_right hGlo hy
    have hC := mul_le_mul_of_nonneg_left hY4 (pow_nonneg htm.le 3)
    nlinarith only [hA,hB,hC,heq]

private theorem cofactor_lifted_congruences {n t c : ℤ}
    (he : t*(t-1)*(t+n-1)*(ceiling n-t)=F n*c) :
    n^4 ∣ c+(n+1)*t*(t-1)*(t+n-1)^2-(n+1)*n^2*t*(t-1)*(t+n-1) ∧
    n-1 ∣ c+t^2*(t-1)^2 ∧ (2:ℤ) ∣ c := by
  constructor
  · refine ⟨-n^3*c,?_⟩
    unfold ceiling F at he
    linear_combination -(n+1)*he
  · constructor
    · refine ⟨t*(t-1)*(1-t+n*(t+n-1))-(n^5+n^3+n)*c,?_⟩
      unfold ceiling F at he
      linear_combination -he
    · have hF : ∀ z : ZMod 2, z^6-z^5+z^4-z^3+z^2-z+1=1 := by decide +kernel
      have ht : ∀ z : ZMod 2, z*(z-1)=0 := by decide +kernel
      unfold F at he
      have h := congrArg (fun a : ℤ => (a:ZMod 2)) he
      push_cast at h
      rw [hF,ht,zero_mul,zero_mul,one_mul] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp h.symm

end LittleMimir.A066023.LowDeficit


namespace LittleMimir.A066023.LowDeficitNorm

private def H (n : ℚ) : ℚ := n^2-n+1
private def F (n : ℚ) : ℚ := n^6-n^5+n^4-n^3+n^2-n+1

private def G (n y : ℚ) : ℚ := (H n-y)*(H n-1-y)*(n^2-y)

private def P (n y r : ℚ) : ℚ := y*(F n-G n y)-r*F n

private def K (d n y r : ℚ) : ℚ :=
  d^2*(6*y+n-r)^2-d*(d*n-r)^2

private theorem f_gap {n : ℚ} (hn : 2 ≤ n) : G n 0 < F n := by
  have hn0 : 0 ≤ n := by linarith
  have hn1 : 0 ≤ n-1 := by linarith
  have he : F n-G n 0 = n^4*(n-1)+n*(n-1)+1 := by unfold F G H; ring
  have hpos : 0 < n^4*(n-1)+n*(n-1)+1 := by positivity
  linarith

private theorem g_anti {n a b : ℚ}
    (hn : 2 ≤ n) (hab : a ≤ b) (hb : b ≤ H n-1) : G n b ≤ G n a := by
  have h₁ : 0 ≤ H n-b := by linarith
  have h₂ : 0 ≤ H n-1-b := by linarith
  have h₃ : 0 ≤ n^2-b := by unfold H at hb; linarith
  have ha₁ : 0 ≤ H n-a := by linarith
  have ha₂ : 0 ≤ H n-1-a := by linarith
  unfold G
  apply mul_le_mul _ (by linarith) h₃ (mul_nonneg ha₁ ha₂)
  exact mul_le_mul (by linarith) (by linarith) h₂ ha₁

private theorem p_mono {n a b r : ℚ} (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ H n-1) : P n a r ≤ P n b r := by
  have hgap := g_anti hn ha (hab.trans hb)
  have hpos : 0 ≤ F n-G n a := by linarith only [hgap,f_gap hn]
  unfold P
  exact sub_le_sub_right
    (mul_le_mul hab (sub_le_sub_left (g_anti hn hab hb) _) hpos (ha.trans hab)) _

private theorem base_le_top {n : ℚ} (hn : 2 ≤ n) : n ≤ H n-1 := by
  unfold H
  nlinarith only [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n-2 by linarith)]

private theorem line_positive {a b l x u : ℚ}
    (hl : l ≤ x) (hu : x ≤ u) (hp : 0 < a*l+b) (hq : 0 < a*u+b) :
    0 < a*x+b := by
  by_cases ha : 0 ≤ a
  · linarith only [hp,mul_le_mul_of_nonneg_left hl ha]
  · push Not at ha
    linarith only [hq,mul_le_mul_of_nonpos_left hu ha.le]

private theorem line_negative {a b l x u : ℚ}
    (hl : l ≤ x) (hu : x ≤ u) (hp : a*l+b < 0) (hq : a*u+b < 0) :
    a*x+b < 0 := by
  have hp' : 0 < (-a)*l+(-b) := by linarith
  have hq' : 0 < (-a)*u+(-b) := by linarith
  have h := line_positive hl hu hp' hq'
  linarith

private theorem norm_between {n y r d k q₀ q₁ e₀ e₁ : ℚ}
    (hp : P n y r = 0) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (he₀ : e₀ < 0) (he₁ : 0 < e₁)
    (h₀ : P n y r = q₀*(K d n y r-k)+e₀)
    (h₁ : P n y r = q₁*(K d n y r-(k+1))+e₁) :
    k < K d n y r ∧ K d n y r < k+1 := by
  constructor
  · by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hq₀.le (sub_nonpos.mpr h)
    linarith only [hp,h₀,he₀,hn]
  · by_contra! h
    have hn := mul_nonneg hq₁.le (sub_nonneg.mpr h)
    linarith only [hp,h₁,he₁,hn]

namespace Deficit1

private def L (n : ℚ) : ℚ := (434258545*n+119441650)/1000000000
private def U (n : ℚ) : ℚ := (434258546*n+121441651)/1000000000

private theorem pLow {n : ℚ} (hn : 1000 ≤ n) :
    0 < -P n (L n) 1 := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (L n) 1 =
      (131337957/40000000000000000)*x^6 + (29001985086718577981487/8000000000000000000000000)*x^5 + (30409935972562234870966930827896239/1600000000000000000000000000000000)*x^4 + (1593459644225603041816032494918112343/40000000000000000000000000000000)*x^3 + (333403555515692341894162304838174336573/8000000000000000000000000000000)*x^2 + (8703886202588400245341569417327566254567/400000000000000000000000000000)*x + (725842700274214629460766675753621706998479/160000000000000000000000000000) := by
    unfold P F G H L
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem pHigh {n : ℚ} (hn : 1000 ≤ n) :
    0 < P n (U n) 1 := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (U n) 1 =
      (80525587/250000000000000000)*x^6 + (450935734338328836791749/125000000000000000000000000)*x^5 + (1068279969491045635654093383045743841/62500000000000000000000000000000000)*x^4 + (1009470066013537191419510175176911269467/31250000000000000000000000000000000)*x^3 + (3803034385624383325967965319635065436734187/125000000000000000000000000000000000)*x^2 + (1784230640244734822478024871682270462311117123/125000000000000000000000000000000000)*x + (2667296409897022489499476025443287841349829835601/1000000000000000000000000000000000000) := by
    unfold P F G H U
    dsimp [x]
    ring
  rw [he]
  positivity

private def q00 (n : ℚ) : ℚ := (1/2028)*n^4 + (-(1/2028))*n^3 + (4/13689)*n^2 + (-(1/27378))*n + (43/4112784)
private def q01 (n : ℚ) : ℚ := (-(1/2028))*n^2 + (5/18252)*n + (-(1/9126))
private def q02 : ℚ := (1/6084)
private def e00 (n : ℚ) : ℚ := (8215/18252)*n^4 + (1249/18252)*n^3 + (-(25771/54756))*n^2 + (25639/27378)*n + (-(4038007/4112784))
private def e01 (n : ℚ) : ℚ := (-(28/27))*n^3 + (3571/6084)*n^2 + (-(2824/4563))*n + (15161/18252)

private def Q0 (n y : ℚ) : ℚ := q02*y^2+(q01 n*y+q00 n)
private def E0 (n y : ℚ) : ℚ := e01 n*y+e00 n

private theorem decompose0 (n y : ℚ) :
    P n y 1 = Q0 n y*(K 13 n y 1-1895)+E0 n y := by
  unfold P F G H Q0 E0 K q02 q01 q00 e01 e00
  ring

private theorem qLeft0 {n : ℚ} (hn : 1000 ≤ n) :
    0 < q00 n := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : q00 n =
      (1/2028)*x^4 + (1333/676)*x^3 + (40479754/13689)*x^2 + (17986505333/9126)*x + (18233758814648387/37015056) := by
    unfold q00
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qRight0 {n : ℚ} (hn : 1000 ≤ n) :
    0 < (q01 n*n+q00 n) := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : (q01 n*n+q00 n) =
      (1/2028)*x^4 + (1999/1014)*x^3 + (161838031/54756)*x^2 + (998500574/507)*x + (18215516950592387/37015056) := by
    unfold q01 q00
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eLeft0 {n : ℚ} (hn : 1000 ≤ n) :
    0 < -E0 n (L n) := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -E0 n (L n) =
      (19357249/76050000000)*x^4 + (332056417747/405600000000)*x^3 + (5089618192591861/5475600000000)*x^2 + (118247819500304887/280800000000)*x + (10317585337950395985409/185075280000000) := by
    unfold E0 e01 e00 L
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eRight0 {n : ℚ} (hn : 1000 ≤ n) :
    0 < -E0 n (U n) := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -E0 n (U n) =
      (145179959/570375000000)*x^4 + (1498047051883/1825200000000)*x^3 + (51237162425855359/54756000000000)*x^2 + (259990305825265993/608400000000)*x + (535071008015589159028823/9253764000000000) := by
    unfold E0 e01 e00 U
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qPositive0 {n y : ℚ} (hn : 1000 ≤ n) (hy : 0 ≤ y)
    (hyn : y ≤ n) : 0 < Q0 n y := by
  have h := line_positive hy hyn (by simpa using qLeft0 hn) (qRight0 hn)
  have hsq : 0 ≤ q02*y^2 := by unfold q02; positivity
  exact add_pos_of_nonneg_of_pos hsq h

private def q10 (n : ℚ) : ℚ := (1/2028)*n^4 + (-(1/2028))*n^3 + (4/13689)*n^2 + (-(1/27378))*n + (97/9253764)
private def q11 (n : ℚ) : ℚ := (-(1/2028))*n^2 + (5/18252)*n + (-(1/9126))
private def q12 : ℚ := (1/6084)
private def e10 (n : ℚ) : ℚ := (2056/4563)*n^4 + (310/4563)*n^3 + (-(2146/4563))*n^2 + (4273/4563)*n + (-(757082/771147))
private def e11 (n : ℚ) : ℚ := (-(28/27))*n^3 + (892/1521)*n^2 + (-(941/1521))*n + (3790/4563)

private def Q1 (n y : ℚ) : ℚ := q12*y^2+(q11 n*y+q10 n)
private def E1 (n y : ℚ) : ℚ := e11 n*y+e10 n

private theorem decompose1 (n y : ℚ) :
    P n y 1 = Q1 n y*(K 13 n y 1-1896)+E1 n y := by
  unfold P F G H Q1 E1 K q12 q11 q10 e11 e10
  ring

private theorem qLeft1 {n : ℚ} (hn : 1000 ≤ n) :
    0 < q10 n := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : q10 n =
      (1/2028)*x^4 + (1333/676)*x^3 + (40479754/13689)*x^2 + (17986505333/9126)*x + (1519479901220699/3084588) := by
    unfold q10
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qRight1 {n : ℚ} (hn : 1000 ≤ n) :
    0 < (q11 n*n+q10 n) := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : (q11 n*n+q10 n) =
      (1/2028)*x^4 + (1999/1014)*x^3 + (161838031/54756)*x^2 + (998500574/507)*x + (1517959745882699/3084588) := by
    unfold q11 q10
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eLeft1 {n : ℚ} (hn : 1000 ≤ n) :
    0 < E1 n (L n) := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : E1 n (L n) =
      (18142751/76050000000)*x^4 + (9742848553/8450000000)*x^3 + (1849794401968573/912600000000)*x^2 + (226563948252623/146250000)*x + (224476653206125293761/514098000000) := by
    unfold E1 e11 e10 L
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eRight1 {n : ℚ} (hn : 1000 ≤ n) :
    0 < E1 n (U n) := by
  let x := n-1000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : E1 n (U n) =
      (136070041/570375000000)*x^4 + (1312913822141/1140750000000)*x^3 + (4610278481837359/2281500000000)*x^2 + (782266105518616063/507000000000)*x + (11170522242960209390167/25704900000000) := by
    unfold E1 e11 e10 U
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qPositive1 {n y : ℚ} (hn : 1000 ≤ n) (hy : 0 ≤ y)
    (hyn : y ≤ n) : 0 < Q1 n y := by
  have h := line_positive hy hyn (by simpa using qLeft1 hn) (qRight1 hn)
  have hsq : 0 ≤ q12*y^2 := by unfold q12; positivity
  exact add_pos_of_nonneg_of_pos hsq h

private theorem consecutive {n y : ℚ} (hn : 1000 ≤ n)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : P n y 1 = 0) :
    1895 < K 13 n y 1 ∧ K 13 n y 1 < 1895+1 := by
  have hn2 : (2:ℚ) ≤ n := by linarith
  have hl : 0 ≤ L n := by unfold L; linarith
  have hU : U n ≤ n := by unfold U; linarith
  have hly : L n ≤ y := by
    by_contra! h
    have hm := p_mono (r := (1:ℚ)) hn2 hy h.le
      ((show L n ≤ n by unfold L; linarith).trans (base_le_top hn2))
    linarith only [hm,hp,pLow hn]
  have hyu : y ≤ U n := by
    by_contra! h
    have hm := p_mono (r := (1:ℚ)) hn2 (by unfold U; linarith : 0 ≤ U n) h.le
      (hyn.trans (base_le_top hn2))
    linarith only [hm,hp,pHigh hn]
  have h₀ : E0 n y < 0 := by
    apply line_negative hly hyu
    · change E0 n (L n) < 0
      linarith only [eLeft0 hn]
    · change E0 n (U n) < 0
      linarith only [eRight0 hn]
  have h₁ : 0 < E1 n y :=
    line_positive hly hyu (eLeft1 hn) (eRight1 hn)
  exact norm_between hp (qPositive0 hn hy hyn) (qPositive1 hn hy hyn)
    h₀ h₁ (decompose0 n y) (by norm_num; exact decompose1 n y)

private theorem no_large {n y : ℤ} (hn : 1000 ≤ n) (hy : 0 ≤ y) (hyn : y ≤ n)
    (he : y*((n^6-n^5+n^4-n^3+n^2-n+1)-
      (n^2-n+1-y)*(n^2-n-y)*(n^2-y))=1*(n^6-n^5+n^4-n^3+n^2-n+1)) : False := by
  have he' := congrArg (fun a : ℤ => (a : ℚ)) he
  push_cast at he'
  have hp : P (n:ℚ) (y:ℚ) 1 = 0 := by
    unfold P F G H
    linear_combination he'
  have h := consecutive (by exact_mod_cast hn) (by exact_mod_cast hy) (by exact_mod_cast hyn) hp
  let z : ℤ := 13^2*(6*y+n-1)^2-13*(13*n-1)^2
  have hz : (z:ℚ) = K 13 (n:ℚ) (y:ℚ) 1 := by
    dsimp [z,K]
    push_cast
    ring
  rw [← hz] at h
  have h₀ : (1895:ℤ) < z := by exact_mod_cast h.1
  have h₁ : z < (1895:ℤ)+1 := by exact_mod_cast h.2
  omega

end Deficit1

namespace Deficit3

private def L (n : ℚ) : ℚ := (847127088*n+417700506)/1000000000
private def U (n : ℚ) : ℚ := (847127089*n+417900507)/1000000000

private theorem pLow {n : ℚ} (hn : 500000 ≤ n) :
    0 < -P n (L n) 3 := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (L n) 3 =
      (9101253/3906250000000000)*x^6 + (1854989301001237434921/244140625000000000000000)*x^5 + (156592203944631212029457928112682499/15258789062500000000000000000000)*x^4 + (14027719169134631453643563396849198813919/1907348632812500000000000000000)*x^3 + (1441138538170995398604122526355646913690988497027/488281250000000000000000000000000)*x^2 + (1228936099491888620594782513016488490114224602502070289/1953125000000000000000000000000000)*x + (3481079035358124808135405605576724180030474883483145021047919/62500000000000000000000000000000000) := by
    unfold P F G H L
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem pHigh {n : ℚ} (hn : 500000 ≤ n) :
    0 < P n (U n) 3 := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (U n) 3 =
      (3752841763/1000000000000000000)*x^6 + (11866798276229056832182093/1000000000000000000000000000)*x^5 + (15589297618083859381174970977691012994241/1000000000000000000000000000000000000)*x^4 + (2723425989631567832874071306548822668926826283/250000000000000000000000000000000000)*x^3 + (2135909101568717936679296848924201618784036379137387/500000000000000000000000000000000000)*x^2 + (222868103131395451317541307031384912854701554639777083027/250000000000000000000000000000000000)*x + (77362842749257665414724560394809473486544179315586765086988401/1000000000000000000000000000000000000) := by
    unfold P F G H U
    dsimp [x]
    ring
  rw [he]
  positivity

private def q00 (n : ℚ) : ℚ := (1/16428)*n^4 + (-(1/16428))*n^3 + (1/110889)*n^2 + (1/73926)*n + (62599/2428912656)
private def q01 (n : ℚ) : ℚ := (-(1/16428))*n^2 + (5/147852)*n
private def q02 : ℚ := (1/49284)
private def e00 (n : ℚ) : ℚ := (61849/49284)*n^4 + (-(2363/16428))*n^3 + (-(516881/443556))*n^2 + (284377/73926)*n + (-(3368103167/2428912656))
private def e01 (n : ℚ) : ℚ := (-(40/27))*n^3 + (-(127561/49284))*n^2 + (50278/36963)*n + (111883/49284)

private def Q0 (n y : ℚ) : ℚ := q02*y^2+(q01 n*y+q00 n)
private def E0 (n y : ℚ) : ℚ := e01 n*y+e00 n

private theorem decompose0 (n y : ℚ) :
    P n y 3 = Q0 n y*(K 37 n y 3-74587)+E0 n y := by
  unfold P F G H Q0 E0 K q02 q01 q00 e01 e00
  ring

private theorem qLeft0 {n : ℚ} (hn : 500000 ≤ n) :
    0 < q00 n := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : q00 n =
      (1/16428)*x^4 + (1999999/16428)*x^3 + (10124989875001/110889)*x^2 + (6749989875002000003/221778)*x + (9240731518505476016428062599/2428912656) := by
    unfold q00
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qRight0 {n : ℚ} (hn : 500000 ≤ n) :
    0 < (q01 n*n+q00 n) := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : (q01 n*n+q00 n) =
      (1/16428)*x^4 + (9009/74)*x^3 + (40499919000019/443556)*x^2 + (6749979750009500003/221778)*x + (9240713037026011016428062599/2428912656) := by
    unfold q01 q00
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eLeft0 {n : ℚ} (hn : 500000 ≤ n) :
    0 < -E0 n (L n) := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -E0 n (L n) =
      (251216/4812890625)*x^4 + (330659422796903/3080250000000)*x^3 + (18347167984725213723613/221778000000000)*x^2 + (392473487105690379981050989/13861125000000)*x + (1102631788769958507779031822619307921/303614082000000000) := by
    unfold E0 e01 e00 L
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eRight0 {n : ℚ} (hn : 500000 ≤ n) :
    0 < -E0 n (U n) := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -E0 n (U n) =
      (48234841/924075000000)*x^4 + (15872134182853067/147852000000000)*x^3 + (36695518788387791291939/443556000000000)*x^2 + (2511915743393115826687564273/88711200000000)*x + (2205342292689410618563011553058005399/607228164000000000) := by
    unfold E0 e01 e00 U
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qPositive0 {n y : ℚ} (hn : 500000 ≤ n) (hy : 0 ≤ y)
    (hyn : y ≤ n) : 0 < Q0 n y := by
  have h := line_positive hy hyn (by simpa using qLeft0 hn) (qRight0 hn)
  have hsq : 0 ≤ q02*y^2 := by unfold q02; positivity
  exact add_pos_of_nonneg_of_pos hsq h

private def q10 (n : ℚ) : ℚ := (1/16428)*n^4 + (-(1/16428))*n^3 + (1/110889)*n^2 + (1/73926)*n + (7825/303614082)
private def q11 (n : ℚ) : ℚ := (-(1/16428))*n^2 + (5/147852)*n
private def q12 : ℚ := (1/49284)
private def e10 (n : ℚ) : ℚ := (15463/12321)*n^4 + (-(197/1369))*n^3 + (-(129217/110889))*n^2 + (142189/36963)*n + (-(210498623/151807041))
private def e11 (n : ℚ) : ℚ := (-(40/27))*n^3 + (-(31891/12321))*n^2 + (50279/36963)*n + (27971/12321)

private def Q1 (n y : ℚ) : ℚ := q12*y^2+(q11 n*y+q10 n)
private def E1 (n y : ℚ) : ℚ := e11 n*y+e10 n

private theorem decompose1 (n y : ℚ) :
    P n y 3 = Q1 n y*(K 37 n y 3-74588)+E1 n y := by
  unfold P F G H Q1 E1 K q12 q11 q10 e11 e10
  ring

private theorem qLeft1 {n : ℚ} (hn : 500000 ≤ n) :
    0 < q10 n := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : q10 n =
      (1/16428)*x^4 + (1999999/16428)*x^3 + (10124989875001/110889)*x^2 + (6749989875002000003/221778)*x + (385030479937728167351169275/101204694) := by
    unfold q10
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qRight1 {n : ℚ} (hn : 500000 ≤ n) :
    0 < (q11 n*n+q10 n) := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : (q11 n*n+q10 n) =
      (1/16428)*x^4 + (9009/74)*x^3 + (40499919000019/443556)*x^2 + (6749979750009500003/221778)*x + (128343236625361264117056425/33734898) := by
    unfold q11 q10
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eLeft1 {n : ℚ} (hn : 500000 ≤ n) :
    0 < E1 n (L n) := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : E1 n (L n) =
      (167011/19251562500)*x^4 + (2771264429173/192515625000)*x^3 + (475698652739299520521/55444500000000)*x^2 + (117601376038282933829614777/55444500000000)*x + (4371474501847179758261986787804941/25301173500000000) := by
    unfold E1 e11 e10 L
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem eRight1 {n : ℚ} (hn : 500000 ≤ n) :
    0 < E1 n (U n) := by
  let x := n-500000
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : E1 n (U n) =
      (8015159/924075000000)*x^4 + (531962298250783/36963000000000)*x^3 + (47555080037212330243/5544450000000)*x^2 + (23509596968068771164503213/11088900000000)*x + (2912129802634228962912467831295593/16867449000000000) := by
    unfold E1 e11 e10 U
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem qPositive1 {n y : ℚ} (hn : 500000 ≤ n) (hy : 0 ≤ y)
    (hyn : y ≤ n) : 0 < Q1 n y := by
  have h := line_positive hy hyn (by simpa using qLeft1 hn) (qRight1 hn)
  have hsq : 0 ≤ q12*y^2 := by unfold q12; positivity
  exact add_pos_of_nonneg_of_pos hsq h

private theorem consecutive {n y : ℚ} (hn : 500000 ≤ n)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : P n y 3 = 0) :
    74587 < K 37 n y 3 ∧ K 37 n y 3 < 74587+1 := by
  have hn2 : (2:ℚ) ≤ n := by linarith
  have hl : 0 ≤ L n := by unfold L; linarith
  have hU : U n ≤ n := by unfold U; linarith
  have hly : L n ≤ y := by
    by_contra! h
    have hm := p_mono (r := (3:ℚ)) hn2 hy h.le
      ((show L n ≤ n by unfold L; linarith).trans (base_le_top hn2))
    linarith only [hm,hp,pLow hn]
  have hyu : y ≤ U n := by
    by_contra! h
    have hm := p_mono (r := (3:ℚ)) hn2 (by unfold U; linarith : 0 ≤ U n) h.le
      (hyn.trans (base_le_top hn2))
    linarith only [hm,hp,pHigh hn]
  have h₀ : E0 n y < 0 := by
    apply line_negative hly hyu
    · change E0 n (L n) < 0
      linarith only [eLeft0 hn]
    · change E0 n (U n) < 0
      linarith only [eRight0 hn]
  have h₁ : 0 < E1 n y :=
    line_positive hly hyu (eLeft1 hn) (eRight1 hn)
  exact norm_between hp (qPositive0 hn hy hyn) (qPositive1 hn hy hyn)
    h₀ h₁ (decompose0 n y) (by norm_num; exact decompose1 n y)

private theorem no_large {n y : ℤ} (hn : 500000 ≤ n) (hy : 0 ≤ y) (hyn : y ≤ n)
    (he : y*((n^6-n^5+n^4-n^3+n^2-n+1)-
      (n^2-n+1-y)*(n^2-n-y)*(n^2-y))=3*(n^6-n^5+n^4-n^3+n^2-n+1)) : False := by
  have he' := congrArg (fun a : ℤ => (a : ℚ)) he
  push_cast at he'
  have hp : P (n:ℚ) (y:ℚ) 3 = 0 := by
    unfold P F G H
    linear_combination he'
  have h := consecutive (by exact_mod_cast hn) (by exact_mod_cast hy) (by exact_mod_cast hyn) hp
  let z : ℤ := 37^2*(6*y+n-3)^2-37*(37*n-3)^2
  have hz : (z:ℚ) = K 37 (n:ℚ) (y:ℚ) 3 := by
    dsimp [z,K]
    push_cast
    ring
  rw [← hz] at h
  have h₀ : (74587:ℤ) < z := by exact_mod_cast h.1
  have h₁ : z < (74587:ℤ)+1 := by exact_mod_cast h.2
  omega

end Deficit3

private def intP (n y r : ℤ) : ℤ :=
  let h := n^2-n+1
  let f := n^6-n^5+n^4-n^3+n^2-n+1
  y*(f-(h-y)*(h-1-y)*(n^2-y))-r*f

private theorem cast_intP (n y r : ℤ) : (intP n y r : ℚ) = P n y r := by
  unfold intP P F G H
  push_cast
  ring

/-- Recover both integer coordinates from the quotient of the base by q and
the small integer q*y-p*n. The inverse of p modulo q supplies the remainder. -/
private theorem finite_strip {n y r p q inv w a b : ℤ} {m l : ℕ}
    (hq : 0 < q) (hi : inv*p-1=q*w)
    (hQ₀ : a ≤ n/q) (hQ₁ : n/q < a+m)
    (hZ₀ : b ≤ q*y-p*n) (hZ₁ : q*y-p*n < b+l)
    (checked : ∀ (i : Fin m) (j : Fin l),
      let z := b+(j.val:ℤ)
      let x := q*(a+(i.val:ℤ))+(-inv*z)%q
      intP x ((p*x+z)/q) r ≠ 0) :
    intP n y r ≠ 0 := by
  let u := n/q-a
  let v := q*y-p*n-b
  have hu0 : 0 ≤ u := by dsimp [u]; omega
  have hu1 : u < m := by dsimp [u]; omega
  have hv0 : 0 ≤ v := by dsimp [v]; omega
  have hv1 : v < l := by dsimp [v]; omega
  have hu := Int.toNat_of_nonneg hu0
  have hv := Int.toNat_of_nonneg hv0
  let i : Fin m := ⟨u.toNat,by omega⟩
  let j : Fin l := ⟨v.toNat,by omega⟩
  have hi' : a+(i.val:ℤ)=n/q := by dsimp [i]; rw [hu]; unfold u; omega
  have hj' : b+(j.val:ℤ)=q*y-p*n := by dsimp [j]; rw [hv]; unfold v; omega
  have hmod : (-inv*(q*y-p*n))%q=n%q := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨inv*y-w*n,?_⟩
    linear_combination -n*hi
  have hn : q*(a+(i.val:ℤ))+(-inv*(b+(j.val:ℤ)))%q=n := by
    rw [hi',hj',hmod,Int.mul_ediv_add_emod]
  have hy : (p*n+(q*y-p*n))/q=y := by
    apply Int.ediv_eq_of_eq_mul_right hq.ne'
    ring
  have h := checked i j
  dsimp only at h
  rw [hn,hj',hy] at h
  exact h

private theorem affine_bracket {n y r l u : ℚ} (hn : 2 ≤ n)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hl : l ≤ n) (hu : 0 ≤ u)
    (hpl : P n l r < 0) (hpu : 0 < P n u r) (hp : P n y r = 0) :
    l ≤ y ∧ y ≤ u := by
  constructor
  · by_contra! h
    have hm := p_mono (r := r) hn hy h.le (hl.trans (base_le_top hn))
    linarith only [hm,hp,hpl]
  · by_contra! h
    have hm := p_mono (r := r) hn hu h.le (hyn.trans (base_le_top hn))
    linarith only [hm,hp,hpu]

private theorem small_base {n y r : ℤ} (hn : 2 ≤ n) (hN : n < 16)
    (hy : 0 < y) (hyn : y ≤ n) (hycap : y ≤ n^2-n-1)
    (checked : ∀ i j : Fin 16, let x := (i.val:ℤ); let w := (j.val:ℤ)
      2 ≤ x → 0 < w → w ≤ x → w ≤ x^2-x-1 → intP x w r ≠ 0) :
    intP n y r ≠ 0 := by
  have hn' := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  have hy' := Int.toNat_of_nonneg hy.le
  let i : Fin 16 := ⟨n.toNat,by omega⟩
  let j : Fin 16 := ⟨y.toNat,by omega⟩
  have h := checked i j
  change 2 ≤ (n.toNat:ℤ) → 0 < (y.toNat:ℤ) → (y.toNat:ℤ) ≤ (n.toNat:ℤ) →
    (y.toNat:ℤ) ≤ (n.toNat:ℤ)^2-(n.toNat:ℤ)-1 → _ at h
  rw [hn',hy'] at h
  exact h hn hy hyn hycap
/-- The gap between the integer hypotheses four and five also excludes the
strip immediately beyond one base. -/
private theorem no_middle {n y r : ℤ} (hn : 2 ≤ n) (hny : n < y)
    (hstrip : 15*y ≤ 17*n) (hycap : y ≤ n^2-n-1) (he : intP n y r = 0) : False := by
  have h8 : (8:ℤ) ≤ n := by omega
  let a : ℚ := n
  let b : ℚ := y
  let c : ℚ := r
  let x := a-8
  have ha : 8 ≤ a := by dsimp [a]; exact_mod_cast h8
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hb : a+1 ≤ b := by dsimp [a,b]; exact_mod_cast (show n+1≤y by omega)
  have hbs : b ≤ 17*a/15 := by
    have h := (show (15:ℚ)*b ≤ 17*a by dsimp [a,b]; exact_mod_cast hstrip)
    linarith only [h]
  have hbc : b ≤ H a-1 := by
    unfold H
    have h : b ≤ a^2-a-1 := by dsimp [a,b]; exact_mod_cast hycap
    linarith only [h]
  have hsc : 17*a/15 ≤ H a-1 := by
    unfold H
    nlinarith only [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a-3 by linarith),ha]
  have hEq4 : P a (a+1) 4 = 3*x^5+107*x^4+1510*x^3+10515*x^2+36022*x+48365 := by
    unfold P F G H
    dsimp [x]
    ring
  have hP4 : 0 < P a (a+1) 4 := by rw [hEq4]; positivity
  have hEq5 : -(50625*P a (17*a/15) 5) =
      675*x^6+317835*x^5+11892539*x^4+183887068*x^3+1432708356*x^2+
        5596075612*x+8751732389 := by
    unfold P F G H
    dsimp [x]
    ring
  have hP5 : P a (17*a/15) 5 < 0 := by
    have h : 0 < -(50625*P a (17*a/15) 5) := by rw [hEq5]; positivity
    linarith only [h]
  have hLo := p_mono (r := 4) (show 2 ≤ a by linarith) (show 0 ≤ a+1 by linarith) hb hbc
  have hHi := p_mono (r := 5) (show 2 ≤ a by linarith) (show 0 ≤ b by linarith) hbs hsc
  have hz : P a b c = 0 := by
    rw [show P a b c = (intP n y r:ℚ) from (cast_intP n y r).symm,he,Int.cast_zero]
  have hF : 0 < F a := by
    rw [show F a=a^5*(a-1)+a^3*(a-1)+a*(a-1)+1 by unfold F; ring]
    have h0 : 0 ≤ a := by linarith
    have h1 : 0 ≤ a-1 := by linarith
    positivity
  have h4 : 0 < P a b 4 := hP4.trans_le hLo
  have h5 : 0 < -P a b 5 := neg_pos.mpr (hHi.trans_lt hP5)
  have he4 : P a b 4 = (c-4)*F a := by unfold P at hz ⊢; linear_combination hz
  have he5 : -P a b 5 = (5-c)*F a := by unfold P at hz ⊢; linear_combination -hz
  rw [he4] at h4
  rw [he5] at h5
  have hr4 : (4:ℚ) < (r:ℚ) := sub_pos.mp ((mul_pos_iff_of_pos_right hF).mp h4)
  have hr5 : (r:ℚ) < (5:ℚ) := sub_pos.mp ((mul_pos_iff_of_pos_right hF).mp h5)
  have h₄ : (4:ℤ)<r := by exact_mod_cast hr4
  have h₅ : r<(5:ℤ) := by exact_mod_cast hr5
  omega

namespace FiniteDeficit1

namespace Range16

private def low (n : ℚ) : ℚ := (434258545*n+89191650)/1000000000
private def high (n : ℚ) : ℚ := (434258546*n+151691651)/1000000000

private theorem atLow {n : ℚ} (hn : 16 ≤ n) :
    0 < -P n (low n) 1 := by
  let x := n-16
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 1 =
      (131337957/40000000000000000)*x^6 + (901390308567092977981487/8000000000000000000000000)*x^5 + (15640581411353706121093722827896239/1600000000000000000000000000000000)*x^4 + (67143044885814087927490306598337127/200000000000000000000000000000000)*x^3 + (1143181859011449793720378265766373533/200000000000000000000000000000000)*x^2 + (2415855147590833391990765359283417623/50000000000000000000000000000000)*x + (16240009923880841309279753167062292239/100000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 16 ≤ n) :
    0 < P n (high n) 1 := by
  let x := n-16
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 1 =
      (80525587/250000000000000000)*x^6 + (14084188785180504836791749/125000000000000000000000000)*x^5 + (494491656326928292891328343045743841/62500000000000000000000000000000000)*x^4 + (6859802335204546654832727802751640379/31250000000000000000000000000000000)*x^3 + (374722565456833821652551564285873503403/125000000000000000000000000000000000)*x^2 + (2506360515480373672510577487279868539619/125000000000000000000000000000000000)*x + (52144142624700626270395903114352311889361/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 16 ≤ n) (hN : n ≤ 31)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 1=0) : False := by
  have hn' : (16:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 31 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 1=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (-1:ℚ) < 16*(y:ℚ)-7*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 16*(y:ℚ)-7*(n:ℚ) < (2:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (-1:ℤ) < 16*y-7*n := by exact_mod_cast h₀
  have h₁' : 16*y-7*n < (2:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 7) (q := 16) (inv := 7) (w := 3)
    (a := 1) (b := 0) (m := 1) (l := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range16

namespace Range32

private def low (n : ℚ) : ℚ := (434258545*n+104816650)/1000000000
private def high (n : ℚ) : ℚ := (434258546*n+136066651)/1000000000

private theorem atLow {n : ℚ} (hn : 32 ≤ n) :
    0 < -P n (low n) 1 := by
  let x := n-32
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 1 =
      (131337957/40000000000000000)*x^6 + (450698921505867377981487/8000000000000000000000000)*x^5 + (15780373137316130299422514827896239/1600000000000000000000000000000000)*x^4 + (136806888944959190309514641863694539/200000000000000000000000000000000)*x^3 + (4706531848227254911436123729577008517/200000000000000000000000000000000)*x^2 + (20104692602437012983225937047760821139/50000000000000000000000000000000)*x + (273254120801228301458578138555216149439/100000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 32 ≤ n) :
    0 < P n (high n) 1 := by
  let x := n-32
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 1 =
      (80525587/250000000000000000)*x^6 + (7042100314471180836791749/125000000000000000000000000)*x^5 + (499675509320905665585654553045743841/62500000000000000000000000000000000)*x^4 + (14000538223605089151431703055574818291/31250000000000000000000000000000000)*x^3 + (1543576795374733684865829006143807285723/125000000000000000000000000000000000)*x^2 + (20816517258500951235234590888307372199691/125000000000000000000000000000000000)*x + (871859926182827631598581712440185384006641/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 32 ≤ n) (hN : n ≤ 63)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 1=0) : False := by
  have hn' : (32:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 63 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 1=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (1:ℚ) < 23*(y:ℚ)-10*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 23*(y:ℚ)-10*(n:ℚ) < (3:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (1:ℤ) < 23*y-10*n := by exact_mod_cast h₀
  have h₁' : 23*y-10*n < (3:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 10) (q := 23) (inv := 7) (w := 3)
    (a := 1) (b := 2) (m := 2) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range32

namespace Range64

private def low (n : ℚ) : ℚ := (434258545*n+112629150)/1000000000
private def high (n : ℚ) : ℚ := (434258546*n+128254151)/1000000000

private theorem atLow {n : ℚ} (hn : 64 ≤ n) :
    0 < -P n (low n) 1 := by
  let x := n-64
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 1 =
      (131337957/40000000000000000)*x^6 + (225357010508416177981487/8000000000000000000000000)*x^5 + (15849601180984037860142598827896239/1600000000000000000000000000000000)*x^4 + (276120850242344903572108993431128113/200000000000000000000000000000000)*x^3 + (19094340596522655637950418652731620813/200000000000000000000000000000000)*x^2 + (163984395102362347547128298162753827057/50000000000000000000000000000000)*x + (4481661825542934341754056720795285059119/100000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 64 ≤ n) :
    0 < P n (high n) 1 := by
  let x := n-64
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 1 =
      (80525587/250000000000000000)*x^6 + (3521061876958782836791749/125000000000000000000000000)*x^5 + (502302594675841667140322598045743841/62500000000000000000000000000000000)*x^4 + (5657541021547325728779709894636422323/6250000000000000000000000000000000)*x^3 + (250633980816828022937235797062403638107/5000000000000000000000000000000000)*x^2 + (1357349510278185991530431771665202095307/1000000000000000000000000000000000)*x + (22808516957499110861844943351894538017521/1600000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 64 ≤ n) (hN : n ≤ 127)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 1=0) : False := by
  have hn' : (64:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 127 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 1=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (1:ℚ) < 23*(y:ℚ)-10*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 23*(y:ℚ)-10*(n:ℚ) < (3:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (1:ℤ) < 23*y-10*n := by exact_mod_cast h₀
  have h₁' : 23*y-10*n < (3:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 10) (q := 23) (inv := 7) (w := 3)
    (a := 2) (b := 2) (m := 4) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range64

namespace Range128

private def low (n : ℚ) : ℚ := (434258545*n+116535400)/1000000000
private def high (n : ℚ) : ℚ := (434258546*n+124347901)/1000000000

private theorem atLow {n : ℚ} (hn : 128 ≤ n) :
    0 < -P n (low n) 1 := by
  let x := n-128
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 1 =
      (131337957/40000000000000000)*x^6 + (112693620076013777981487/8000000000000000000000000)*x^5 + (15884841293842981783614016827896239/1600000000000000000000000000000000)*x^4 + (138689576799855370565521875646088659/50000000000000000000000000000000)*x^3 + (4807238016877202988569843524669946037/12500000000000000000000000000000)*x^2 + (20696072883529743005332914563904704299/781250000000000000000000000000)*x + (283566747167383455077935437638787223519/390625000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 128 ≤ n) :
    0 < P n (high n) 1 := by
  let x := n-128
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 1 =
      (80525587/250000000000000000)*x^6 + (1760554253887111836791749/125000000000000000000000000)*x^5 + (503627996983104624582666500545743841/62500000000000000000000000000000000)*x^4 + (56865228697824429718983441355627167013/31250000000000000000000000000000000)*x^3 + (25248860944173334974806195766195557070827/125000000000000000000000000000000000)*x^2 + (1370057747845256617280890864484944853315837/125000000000000000000000000000000000)*x + (230551605609032444770037732955710080060111441/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 128 ≤ n) (hN : n ≤ 255)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 1=0) : False := by
  have hn' : (128:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 255 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 1=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (9:ℚ) < 76*(y:ℚ)-33*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 76*(y:ℚ)-33*(n:ℚ) < (11:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (9:ℤ) < 76*y-33*n := by exact_mod_cast h₀
  have h₁' : 76*y-33*n < (11:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 33) (q := 76) (inv := 53) (w := 23)
    (a := 1) (b := 10) (m := 3) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range128

namespace Range256

private def low (n : ℚ) : ℚ := (434258545*n+118488525)/1000000000
private def high (n : ℚ) : ℚ := (434258546*n+122394776)/1000000000

private theorem atLow {n : ℚ} (hn : 256 ≤ n) :
    0 < -P n (low n) 1 := by
  let x := n-256
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 1 =
      (131337957/40000000000000000)*x^6 + (56377054992458977981487/8000000000000000000000000)*x^5 + (15905792628663205831572477827896239/1600000000000000000000000000000000)*x^4 + (2224346525912025900460026290549974739/400000000000000000000000000000000)*x^3 + (1235072104943184710963391119932709409717/800000000000000000000000000000000)*x^2 + (85183317762673564885705573060783762381739/400000000000000000000000000000000)*x + (18698822557373285156155864091662188902710239/1600000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 256 ≤ n) :
    0 < P n (high n) 1 := by
  let x := n-256
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 1 =
      (80525587/250000000000000000)*x^6 + (880323633720332336791749/125000000000000000000000000)*x^5 + (504305890609178298196358211795743841/62500000000000000000000000000000000)*x^4 + (14252997733735462599832770252118126523/3906250000000000000000000000000000)*x^3 + (1583912683750797669168358155477216193707/1953125000000000000000000000000000)*x^2 + (21507408709358901708489512077045444248707/244140625000000000000000000000000)*x + (905444892579078033763778638713042741911121/244140625000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 256 ≤ n) (hN : n ≤ 511)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 1=0) : False := by
  have hn' : (256:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 511 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 1=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (29:ℚ) < 251*(y:ℚ)-109*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 251*(y:ℚ)-109*(n:ℚ) < (31:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (29:ℤ) < 251*y-109*n := by exact_mod_cast h₀
  have h₁' : 251*y-109*n < (31:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 109) (q := 251) (inv := 76) (w := 33)
    (a := 1) (b := 30) (m := 2) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range256

namespace Range512

private def low (n : ℚ) : ℚ := (434258545*n+119465087)/1000000000
private def high (n : ℚ) : ℚ := (434258546*n+121418214)/1000000000

private theorem atLow {n : ℚ} (hn : 512 ≤ n) :
    0 < -P n (low n) 1 := by
  let x := n-512
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 1 =
      (131337957/40000000000000000)*x^6 + (28249047138179457981487/8000000000000000000000000)*x^5 + (15929812662456902184677489747896239/1600000000000000000000000000000000)*x^4 + (22281579771903726039223954357311423717/2000000000000000000000000000000000)*x^3 + (123772614463126438557332159401505537428453/20000000000000000000000000000000000)*x^2 + (85412408285110420493084928209274445047043453/50000000000000000000000000000000000)*x + (187603384851231360290788973109156415214584975359/1000000000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 512 ≤ n) :
    0 < P n (high n) 1 := by
  let x := n-512
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 1 =
      (80525587/250000000000000000)*x^6 + (440254931722009336791749/125000000000000000000000000)*x^5 + (504697729881836492414296492295743841/62500000000000000000000000000000000)*x^4 + (114180085294246790817884168731311927211/15625000000000000000000000000000000)*x^3 + (101565399433563061919150573324329297634443/31250000000000000000000000000000000)*x^2 + (11038251452787653444547170140526352330709651/15625000000000000000000000000000000)*x + (3718905464685026667880012609628025527745944721/62500000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 512 ≤ n) (hN : n ≤ 999)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 1=0) : False := by
  have hn' : (512:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 999 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 1=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (28:ℚ) < 251*(y:ℚ)-109*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 251*(y:ℚ)-109*(n:ℚ) < (30:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (28:ℤ) < 251*y-109*n := by exact_mod_cast h₀
  have h₁' : 251*y-109*n < (30:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 109) (q := 251) (inv := 76) (w := 33)
    (a := 2) (b := 29) (m := 2) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range512

private theorem no_small {n y : ℤ} (hn : 2 ≤ n) (hN : n < 1000)
    (hy : 0 < y) (hyn : y ≤ n) (hycap : y ≤ n^2-n-1)
    (hp : intP n y 1=0) : False := by
  by_cases h : n < 16
  · exact small_base hn h hy hyn hycap (by decide +kernel) hp
  have hy' := hy.le
  by_cases h16 : n ≤ 31
  · exact Range16.no_zero (by omega) h16 hy' hyn hp
  by_cases h32 : n ≤ 63
  · exact Range32.no_zero (by omega) h32 hy' hyn hp
  by_cases h64 : n ≤ 127
  · exact Range64.no_zero (by omega) h64 hy' hyn hp
  by_cases h128 : n ≤ 255
  · exact Range128.no_zero (by omega) h128 hy' hyn hp
  by_cases h256 : n ≤ 511
  · exact Range256.no_zero (by omega) h256 hy' hyn hp
  exact Range512.no_zero (by omega) (by omega) hy' hyn hp

end FiniteDeficit1

namespace FiniteDeficit3

namespace Range16

private def low (n : ℚ) : ℚ := (847127088*n+355300506)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+480300507)/1000000000

private theorem atLow {n : ℚ} (hn : 16 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-16
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (92815644358519237434921/244140625000000000000000)*x^5 + (521993087732088832732533112682499/15258789062500000000000000000000)*x^4 + (2309611183846602209688567111673911/1907348632812500000000000000000)*x^3 + (10328628940748198381675763003409724547/488281250000000000000000000000000)*x^2 + (357094176826706510425857935959612979601/1953125000000000000000000000000000)*x + (39168193005116489634105506751202767257199/62500000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 16 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-16
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (380173015381638304832182093/1000000000000000000000000000)*x^5 + (25152205158186263208279445131012994241/1000000000000000000000000000000000000)*x^4 + (160503946325796060479786189360479834139/250000000000000000000000000000000000)*x^3 + (3876082238293129905043722335350971437643/500000000000000000000000000000000000)*x^2 + (10630736574116338353576072396064917577699/250000000000000000000000000000000000)*x + (75772433624776813598980807406909606643121/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 16 ≤ n) (hN : n ≤ 31)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (16:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 31 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (4:ℚ) < 13*(y:ℚ)-11*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 13*(y:ℚ)-11*(n:ℚ) < (7:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (4:ℤ) < 13*y-11*n := by exact_mod_cast h₀
  have h₁' : 13*y-11*n < (7:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 11) (q := 13) (inv := 6) (w := 5)
    (a := 1) (b := 5) (m := 2) (l := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range16

namespace Range32

private def low (n : ℚ) : ℚ := (847127088*n+386550506)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+449050507)/1000000000

private theorem atLow {n : ℚ} (hn : 32 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-32
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (46407903800021612434921/244140625000000000000000)*x^5 + (527720347943299507333895925182499/15258789062500000000000000000000)*x^4 + (9441369272773872877193459969627181/3814697265625000000000000000000)*x^3 + (42676966004979046375807387729291433763/488281250000000000000000000000000)*x^2 + (2982497739917345346058622771107182415017/1953125000000000000000000000000000)*x + (661218161014202651012327407155196017847759/62500000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 32 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-32
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (190087046466947552832182093/1000000000000000000000000000)*x^5 + (25509985080075276430135262571012994241/1000000000000000000000000000000000000)*x^4 + (66213733559307700958685003908031298399/50000000000000000000000000000000000)*x^3 + (653635705590399394186177778138938103683/20000000000000000000000000000000000)*x^2 + (741015171366788307339737873017326830879/2000000000000000000000000000000000)*x + (2260840272125246891169740090750223241281/1600000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 32 ≤ n) (hN : n ≤ 63)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (32:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 63 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (5:ℚ) < 13*(y:ℚ)-11*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 13*(y:ℚ)-11*(n:ℚ) < (7:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (5:ℤ) < 13*y-11*n := by exact_mod_cast h₀
  have h₁' : 13*y-11*n < (7:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 11) (q := 13) (inv := 6) (w := 5)
    (a := 2) (b := 6) (m := 3) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range32

namespace Range64

private def low (n : ℚ) : ℚ := (847127088*n+402175506)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+433425507)/1000000000

private theorem atLow {n : ℚ} (hn : 64 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-64
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (23204115432049799934921/244140625000000000000000)*x^5 + (530551879525841093169922331432499/15258789062500000000000000000000)*x^4 + (38168303733228947708114432164606173/7629394531250000000000000000000)*x^3 + (173426801433592253745275287943913497283/488281250000000000000000000000000)*x^2 + (24364893179172988397782505433769561955013/1953125000000000000000000000000000)*x + (10858559797930349431921326356741125773270879/62500000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 64 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-64
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (95044602418816048832182093/1000000000000000000000000000)*x^5 + (25691223229284154020925022451012994241/1000000000000000000000000000000000000)*x^4 + (672351743981414504685206414174306682707/250000000000000000000000000000000000)*x^3 + (67064208645437016074433731664443261113467/500000000000000000000000000000000000)*x^2 + (771828206130984394923271516779984578629003/250000000000000000000000000000000000)*x + (24235828677755722830296921897863593458953681/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 64 ≤ n) (hN : n ≤ 127)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (64:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 127 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (63:ℚ) < 157*(y:ℚ)-133*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 157*(y:ℚ)-133*(n:ℚ) < (68:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (63:ℤ) < 157*y-133*n := by exact_mod_cast h₀
  have h₁' : 157*y-133*n < (68:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 133) (q := 157) (inv := 85) (w := 72)
    (a := 0) (b := 64) (m := 1) (l := 4) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range64

namespace Range128

private def low (n : ℚ) : ℚ := (847127088*n+409988006)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+425613007)/1000000000

private theorem atLow {n : ℚ} (hn : 128 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-128
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (11602385070617893684921/244140625000000000000000)*x^5 + (531964988487880158305109909557499/15258789062500000000000000000000)*x^4 + (30695306779240956749907363544952043/3051757812500000000000000000000)*x^3 + (27965549684660365961366089340724000687/19531250000000000000000000000000)*x^2 + (1575532317755086310778282204728035199931/15625000000000000000000000000000)*x + (281566481004652650939584893040192263902559/100000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 128 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-128
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (47524461213178040832182093/1000000000000000000000000000)*x^5 + (25782996094733353096043604711012994241/1000000000000000000000000000000000000)*x^4 + (1355022604185830173671056213000005501631/250000000000000000000000000000000000)*x^3 + (271692551877572811805850334100163028631363/500000000000000000000000000000000000)*x^2 + (6299068623161658832338690525552474114619711/250000000000000000000000000000000000)*x + (400896284626252698131140993327696201537438401/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 128 ≤ n) (hN : n ≤ 255)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (128:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 255 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (64:ℚ) < 157*(y:ℚ)-133*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 157*(y:ℚ)-133*(n:ℚ) < (67:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (64:ℤ) < 157*y-133*n := by exact_mod_cast h₀
  have h₁' : 157*y-133*n < (67:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 133) (q := 157) (inv := 85) (w := 72)
    (a := 0) (b := 65) (m := 2) (l := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range128

namespace Range256

private def low (n : ℚ) : ℚ := (847127088*n+413894256)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+421706757)/1000000000

private theorem atLow {n : ℚ} (hn : 256 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-256
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (5801847535009940559921/244140625000000000000000)*x^5 + (532692365219766429093673542369999/15258789062500000000000000000000)*x^4 + (76940623550247732613585050144100707/3814697265625000000000000000000)*x^3 + (43866486206875662984751790121682410453/7629394531250000000000000000000)*x^2 + (3093054863093419426393645048827822288243/3814697265625000000000000000000)*x + (691811573975570858599570120561737625667199/15258789062500000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 256 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-256
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (23766552247214524832182093/1000000000000000000000000000)*x^5 + (25831439322075608973050300481012994241/1000000000000000000000000000000000000)*x^4 + (2720611116779276197378385588235102358229/250000000000000000000000000000000000)*x^3 + (1093751533960337369767707929352462962442603/500000000000000000000000000000000000)*x^2 + (50896603782554752198420074575278659637071469/250000000000000000000000000000000000)*x + (6520399764280830966826833735881402705418011761/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 256 ≤ n) (hN : n ≤ 511)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (256:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 511 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (64:ℚ) < 157*(y:ℚ)-133*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 157*(y:ℚ)-133*(n:ℚ) < (66:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (64:ℤ) < 157*y-133*n := by exact_mod_cast h₀
  have h₁' : 157*y-133*n < (66:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 133) (q := 157) (inv := 85) (w := 72)
    (a := 1) (b := 65) (m := 3) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range256

namespace Range512

private def low (n : ℚ) : ℚ := (847127088*n+415847381)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+419753632)/1000000000

private theorem atLow {n : ℚ} (hn : 512 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-512
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (2902234057421963997421/244140625000000000000000)*x^5 + (533147235485200589376550319713749/15258789062500000000000000000000)*x^4 + (4931169096731927264382449882106645057/122070312500000000000000000000000)*x^3 + (1406547249535573167714743670459362144001/61035156250000000000000000000000)*x^2 + (101617863559748029039745967169428181047069321/15625000000000000000000000000000000)*x + (727749820320391485427257881207842198638567049039/1000000000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 512 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-512
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (11891921037943742832182093/1000000000000000000000000000)*x^5 + (25865376265610608335448457646012994241/1000000000000000000000000000000000000)*x^4 + (6816825662247106281265488430622994601/312500000000000000000000000000000)*x^3 + (6859794587476594390766593749657791683/781250000000000000000000000000)*x^2 + (799459920449520860185164892066378121/488281250000000000000000000)*x + (256886597771169450136378142065873281/2441406250000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 512 ≤ n) (hN : n ≤ 1023)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (512:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 1023 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (64:ℚ) < 157*(y:ℚ)-133*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 157*(y:ℚ)-133*(n:ℚ) < (66:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (64:ℤ) < 157*y-133*n := by exact_mod_cast h₀
  have h₁' : 157*y-133*n < (66:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 133) (q := 157) (inv := 85) (w := 72)
    (a := 3) (b := 65) (m := 4) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range512

namespace Range1024

private def low (n : ℚ) : ℚ := (847127088*n+416823943)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+418777070)/1000000000

private theorem atLow {n : ℚ} (hn : 1024 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-1024
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (1453738641584698372421/244140625000000000000000)*x^5 + (533741669966421763164119077526249/15258789062500000000000000000000)*x^4 + (1974662966075478908340856544556290521/24414062500000000000000000000000)*x^3 + (3605355147070065822678851552406585210319/39062500000000000000000000000000)*x^2 + (6513304722511249950129044075830347973573767/125000000000000000000000000000000)*x + (18663091286896506960092544965372215104350687759/1600000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 1024 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-1024
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (5963255022111570832182093/1000000000000000000000000000)*x^5 + (25921099147859690271807892144012994241/1000000000000000000000000000000000000)*x^4 + (5466198227850514353883523299198759216807/125000000000000000000000000000000000)*x^3 + (4402987330871746895919123011136489199787667/125000000000000000000000000000000000)*x^2 + (410920180048758331722467455912800668759755703/31250000000000000000000000000000000)*x + (105845911276495035280005382669165870127848414881/62500000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 1024 ≤ n) (hN : n ≤ 2047)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (1024:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 2047 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (363:ℚ) < 870*(y:ℚ)-737*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 870*(y:ℚ)-737*(n:ℚ) < (366:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (363:ℤ) < 870*y-737*n := by exact_mod_cast h₀
  have h₁' : 870*y-737*n < (366:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 737) (q := 870) (inv := 713) (w := 604)
    (a := 1) (b := 364) (m := 2) (l := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range1024

namespace Range2048

private def low (n : ℚ) : ℚ := (847127088*n+417312224)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+418288789)/1000000000

private theorem atLow {n : ℚ} (hn : 2048 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-2048
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (732112094530065559921/244140625000000000000000)*x^5 + (535506921513760473217629979869999/15258789062500000000000000000000)*x^4 + (309213708119347960266271369155756327/1907348632812500000000000000000)*x^3 + (705389333716585300145530291721644467213/1907348632812500000000000000000)*x^2 + (199076903063717287847178773014730494857783/476837158203125000000000000000)*x + (178248683635406196645079181008306548847886959/953674316406250000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 2048 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-2048
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (3016215109039388832182093/1000000000000000000000000000)*x^5 + (26103919680262334524566846513012994241/1000000000000000000000000000000000000)*x^4 + (21996061092337714042130928794062309387109/250000000000000000000000000000000000)*x^3 + (70874570297392066223607290251830325268962123/500000000000000000000000000000000000)*x^2 + (26483125422561376084471397059782409501970257309/250000000000000000000000000000000000)*x + (27358359906863284682749226733295148526615836753841/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 2048 ≤ n) (hN : n ≤ 4095)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (2048:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 4095 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (791:ℚ) < 1897*(y:ℚ)-1607*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 1897*(y:ℚ)-1607*(n:ℚ) < (794:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (791:ℤ) < 1897*y-1607*n := by exact_mod_cast h₀
  have h₁' : 1897*y-1607*n < (794:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 1607) (q := 1897) (inv := 870) (w := 737)
    (a := 1) (b := 792) (m := 2) (l := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range2048

namespace Range4096

private def low (n : ℚ) : ℚ := (847127088*n+417556365)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+418044648)/1000000000

private theorem atLow {n : ℚ} (hn : 4096 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-4096
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (376540400206026497421/244140625000000000000000)*x^5 + (542260423024523678598340413463749/15258789062500000000000000000000)*x^4 + (39878892972590474838017216703939320193/122070312500000000000000000000000)*x^3 + (363047059578827162734675467091983465370629/244140625000000000000000000000000)*x^2 + (52392233643517523328897831912043027206927142929/15625000000000000000000000000000000)*x + (2999946453660985565769550084679047984810813735677039/1000000000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 4096 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-4096
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (1577278300809838832182093/1000000000000000000000000000)*x^5 + (26815074351909182887734060582012994241/1000000000000000000000000000000000000)*x^4 + (5621190271124829525043289372203365964381/31250000000000000000000000000000000)*x^3 + (4524223539689755560892597855177934118030363/7812500000000000000000000000000000)*x^2 + (423555478272877418898781524482409101981955461/488281250000000000000000000000000)*x + (110218818624893953736708003747866800948627584401/244140625000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 4096 ≤ n) (hN : n ≤ 8191)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (4096:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 8191 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (792:ℚ) < 1897*(y:ℚ)-1607*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 1897*(y:ℚ)-1607*(n:ℚ) < (794:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (792:ℤ) < 1897*y-1607*n := by exact_mod_cast h₀
  have h₁' : 1897*y-1607*n < (794:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 1607) (q := 1897) (inv := 870) (w := 737)
    (a := 2) (b := 793) (m := 3) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range4096

namespace Range8192

private def low (n : ℚ) : ℚ := (847127088*n+417678435)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+417922578)/1000000000

private theorem atLow {n : ℚ} (hn : 8192 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-8192
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (209239939024729622421/244140625000000000000000)*x^5 + (569124116059964375688387874401249/15258789062500000000000000000000)*x^4 + (82109703012036666850572786472505958141/122070312500000000000000000000000)*x^3 + (5924736118240795364908311622702436534810529/976562500000000000000000000000000)*x^2 + (425248784378929821880581691738814945846058469887/15625000000000000000000000000000000)*x + (48536776320609546099382644377302204814231603762175279/1000000000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 8192 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-8192
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (926985317451946832182093/1000000000000000000000000000)*x^5 + (29649864299392506509005353452012994241/1000000000000000000000000000000000000)*x^4 + (48843225021376785909853829061711820745177/125000000000000000000000000000000000)*x^3 + (313374092711388425677405972384778604843772307/125000000000000000000000000000000000)*x^2 + (236395899962307792331240057593871851314576718793/31250000000000000000000000000000000)*x + (504842776923606108666768815923624756341906298460321/62500000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 8192 ≤ n) (hN : n ≤ 16383)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (8192:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 16383 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (793:ℚ) < 1897*(y:ℚ)-1607*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 1897*(y:ℚ)-1607*(n:ℚ) < (795:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (793:ℤ) < 1897*y-1607*n := by exact_mod_cast h₀
  have h₁' : 1897*y-1607*n < (795:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 1607) (q := 1897) (inv := 870) (w := 737)
    (a := 4) (b := 794) (m := 5) (l := 1) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range8192

namespace Range16384

private def low (n : ℚ) : ℚ := (847127088*n+417739470)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+417861543)/1000000000

private theorem atLow {n : ℚ} (hn : 16384 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-16384
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (146558995346081184921/244140625000000000000000)*x^5 + (676500103149167448875847815807499/15258789062500000000000000000000)*x^4 + (22873675394074539107179186099659389829/15258789062500000000000000000000)*x^3 + (12772444325813106160407828900487848712090983/488281250000000000000000000000000)*x^2 + (449459168256742220910323500858820163346496810187/1953125000000000000000000000000000)*x + (50654155698077527758785592313402440216895810733282079/62500000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 16384 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-16384
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (740183584524232832182093/1000000000000000000000000000)*x^5 + (40983898139643589469274896847012994241/1000000000000000000000000000000000000)*x^4 + (257278612921821761412905420103181084994711/250000000000000000000000000000000000)*x^3 + (6535576151417145704489601495105885382691520243/500000000000000000000000000000000000)*x^2 + (20115914553102745952861000209623363579690830713351/250000000000000000000000000000000000)*x + (183711997641505945972449052778821377119863746276407521/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 16384 ≤ n) (hN : n ≤ 32767)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (16384:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 32767 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (5184:ℚ) < 12409*(y:ℚ)-10512*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 12409*(y:ℚ)-10512*(n:ℚ) < (5187:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (5184:ℤ) < 12409*y-10512*n := by exact_mod_cast h₀
  have h₁' : 12409*y-10512*n < (5187:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 10512) (q := 12409) (inv := 1897) (w := 1607)
    (a := 1) (b := 5185) (m := 2) (l := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range16384

namespace Range32768

private def low (n : ℚ) : ℚ := (847127088*n+417792876)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+417808137)/1000000000

private theorem atLow {n : ℚ} (hn : 32768 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-32768
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (123166543101721809921/244140625000000000000000)*x^5 + (757902010502204860006609401744999/15258789062500000000000000000000)*x^4 + (8340263059798474416348903306788613489/3051757812500000000000000000000)*x^3 + (419294242481659167861112910931853483618137/4882812500000000000000000000000)*x^2 + (2801993042398431099015973589010317579459290419/1953125000000000000000000000000)*x + (61699313830921250407166432509325207882273005999359/6250000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 32768 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-32768
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (784246925303380832182093/1000000000000000000000000000)*x^5 + (63506890968543036344433539741012994241/1000000000000000000000000000000000000)*x^4 + (636005255802644389350303616746223488258841/250000000000000000000000000000000000)*x^3 + (25989394853264922036281015375862405247262850323/500000000000000000000000000000000000)*x^2 + (119802840781705824891769762662568428318795217068041/250000000000000000000000000000000000)*x + (1164537547484461644618852628935310564086543645882612641/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 32768 ≤ n) (hN : n ≤ 65535)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (32768:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 65535 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (9575:ℚ) < 22921*(y:ℚ)-19417*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 22921*(y:ℚ)-19417*(n:ℚ) < (9578:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (9575:ℤ) < 22921*y-19417*n := by exact_mod_cast h₀
  have h₁' : 22921*y-19417*n < (9578:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 19417) (q := 22921) (inv := 12409) (w := 10512)
    (a := 1) (b := 9576) (m := 2) (l := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range32768

namespace Range65536

private def low (n : ℚ) : ℚ := (847127088*n+417796691)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+417804322)/1000000000

private theorem atLow {n : ℚ} (hn : 65536 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-65536
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (229337276331854622421/244140625000000000000000)*x^5 + (2475700727349993687174566061901249/15258789062500000000000000000000)*x^4 + (1868048920940394871498399024014661237949/122070312500000000000000000000000)*x^3 + (807620655488493213629578774776748369296704009/976562500000000000000000000000000)*x^2 + (377377035732440938973182912656099002830310909957903/15625000000000000000000000000000000)*x + (296397664836465413230803933094298784762638649688534969839/1000000000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 65536 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-65536
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (1498879899576074832182093/1000000000000000000000000000)*x^5 + (244837642774875187140421634396012994241/1000000000000000000000000000000000000)*x^4 + (2616617990280371085029011786451722145888097/125000000000000000000000000000000000)*x^3 + (123340300294868286147422162623905927089882578947/125000000000000000000000000000000000)*x^2 + (757800110951905104705617158382217607538582859568033/31250000000000000000000000000000000)*x + (15101749440672610585640228738651963806166157294020874561/62500000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 65536 ≤ n) (hN : n ≤ 131071)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (65536:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 131071 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (9574:ℚ) < 22921*(y:ℚ)-19417*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 22921*(y:ℚ)-19417*(n:ℚ) < (9578:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (9574:ℤ) < 22921*y-19417*n := by exact_mod_cast h₀
  have h₁' : 22921*y-19417*n < (9578:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 19417) (q := 22921) (inv := 12409) (w := 10512)
    (a := 2) (b := 9575) (m := 4) (l := 3) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range65536

namespace Range131072

private def low (n : ℚ) : ℚ := (847127088*n+417798598)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+417802415)/1000000000

private theorem atLow {n : ℚ} (hn : 131072 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-131072
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (450177680767643684921/244140625000000000000000)*x^5 + (9346935518284191444406745034557499/15258789062500000000000000000000)*x^4 + (1667849365557601454790103378050828399503/15258789062500000000000000000000)*x^3 + (5392754745115059329900797307967139783522447767/488281250000000000000000000000000)*x^2 + (1169580573762265295201757762579525336308874601366591/1953125000000000000000000000000000)*x + (850189342009437177076834817030582993420408888080727212079/62500000000000000000000000000000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 131072 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-131072
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (2962957498103544832182093/1000000000000000000000000000)*x^5 + (970163556844117571897857594759012994241/1000000000000000000000000000000000000)*x^4 + (42156465456060216339969282457481089122771487/250000000000000000000000000000000000)*x^3 + (8203954785332097655389868358879282185620563169027/500000000000000000000000000000000000)*x^2 + (211828370010666673675304727833331791895971733373799263/250000000000000000000000000000000000)*x + (18137973050074976877484921340110884368859728686322119122241/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 131072 ≤ n) (hN : n ≤ 262143)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (131072:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 262143 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (9572:ℚ) < 22921*(y:ℚ)-19417*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 22921*(y:ℚ)-19417*(n:ℚ) < (9579:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (9572:ℤ) < 22921*y-19417*n := by exact_mod_cast h₀
  have h₁' : 22921*y-19417*n < (9579:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 19417) (q := 22921) (inv := 12409) (w := 10512)
    (a := 5) (b := 9573) (m := 7) (l := 6) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range131072

namespace Range262144

private def low (n : ℚ) : ℚ := (847127088*n+417799552)/1000000000
private def high (n : ℚ) : ℚ := (847127089*n+417801461)/1000000000

private theorem atLow {n : ℚ} (hn : 262144 ≤ n) :
    0 < -P n (low n) 3 := by
  let x := n-262144
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : -P n (low n) 3 =
      (9101253/3906250000000000)*x^6 + (896105731052815559921/244140625000000000000000)*x^5 + (36831775631326903402790783604869999/15258789062500000000000000000000)*x^4 + (202224104316997267605027415470771609247/238418579101562500000000000000)*x^3 + (20022161423922148169228244483489011236827767/119209289550781250000000000000)*x^2 + (33099084703193649124842838622909466001356205071/1862645149230957031250000000)*x + (2923324843760964469947905847217505345019306618269579/3725290298461914062500000000) := by
    unfold P F G H low
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem atHigh {n : ℚ} (hn : 262144 ≤ n) :
    0 < P n (high n) 3 := by
  let x := n-262144
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : P n (high n) 3 =
      (3752841763/1000000000000000000)*x^6 + (5908509396005724832182093/1000000000000000000000000000)*x^5 + (3871461302562263102235347188945012994241/1000000000000000000000000000000000000)*x^4 + (337832103407041074646394451800216559937833413/250000000000000000000000000000000000)*x^3 + (132503576851000037029625476838554649014503512473227/500000000000000000000000000000000000)*x^2 + (6921134456168845494204733260813747928253993109455151037/250000000000000000000000000000000000)*x + (1203605587922165299567093202284287838514704014598089226779441/1000000000000000000000000000000000000) := by
    unfold P F G H high
    dsimp [x]
    ring
  rw [he]
  positivity

private theorem no_zero {n y : ℤ} (hn : 262144 ≤ n) (hN : n ≤ 499999)
    (hy : 0 ≤ y) (hyn : y ≤ n) (hp : intP n y 3=0) : False := by
  have hn' : (262144:ℚ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℚ) ≤ 499999 := by exact_mod_cast hN
  have hp' : P (n:ℚ) (y:ℚ) 3=0 := by
    have hcast := congrArg (fun a : ℤ => (a:ℚ)) hp
    simpa only [cast_intP,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using hcast
  have h := affine_bracket (l := low (n:ℚ)) (u := high (n:ℚ)) (y := (y:ℚ)) (by linarith only [hn'] : (2:ℚ) ≤ n)
    (by exact_mod_cast hy) (by exact_mod_cast hyn)
    (by unfold low; linarith only [hn']) (by unfold high; linarith only [hn'])
    (by linarith only [atLow hn']) (atHigh hn') hp'
  have h₀ : (9568:ℚ) < 22921*(y:ℚ)-19417*(n:ℚ) := by
    have hl := h.1
    unfold low at hl
    linarith only [hl,hn',hN']
  have h₁ : 22921*(y:ℚ)-19417*(n:ℚ) < (9580:ℚ) := by
    have hh := h.2
    unfold high at hh
    linarith only [hh,hn',hN']
  have h₀' : (9568:ℤ) < 22921*y-19417*n := by exact_mod_cast h₀
  have h₁' : 22921*y-19417*n < (9580:ℤ) := by exact_mod_cast h₁
  exact finite_strip (p := 19417) (q := 22921) (inv := 12409) (w := 10512)
    (a := 11) (b := 9569) (m := 11) (l := 11) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel) hp

end Range262144

private theorem no_small {n y : ℤ} (hn : 2 ≤ n) (hN : n < 500000)
    (hy : 0 < y) (hyn : y ≤ n) (hycap : y ≤ n^2-n-1)
    (hp : intP n y 3=0) : False := by
  by_cases h : n < 16
  · exact small_base hn h hy hyn hycap (by decide +kernel) hp
  have hy' := hy.le
  by_cases h16 : n ≤ 31
  · exact Range16.no_zero (by omega) h16 hy' hyn hp
  by_cases h32 : n ≤ 63
  · exact Range32.no_zero (by omega) h32 hy' hyn hp
  by_cases h64 : n ≤ 127
  · exact Range64.no_zero (by omega) h64 hy' hyn hp
  by_cases h128 : n ≤ 255
  · exact Range128.no_zero (by omega) h128 hy' hyn hp
  by_cases h256 : n ≤ 511
  · exact Range256.no_zero (by omega) h256 hy' hyn hp
  by_cases h512 : n ≤ 1023
  · exact Range512.no_zero (by omega) h512 hy' hyn hp
  by_cases h1024 : n ≤ 2047
  · exact Range1024.no_zero (by omega) h1024 hy' hyn hp
  by_cases h2048 : n ≤ 4095
  · exact Range2048.no_zero (by omega) h2048 hy' hyn hp
  by_cases h4096 : n ≤ 8191
  · exact Range4096.no_zero (by omega) h4096 hy' hyn hp
  by_cases h8192 : n ≤ 16383
  · exact Range8192.no_zero (by omega) h8192 hy' hyn hp
  by_cases h16384 : n ≤ 32767
  · exact Range16384.no_zero (by omega) h16384 hy' hyn hp
  by_cases h32768 : n ≤ 65535
  · exact Range32768.no_zero (by omega) h32768 hy' hyn hp
  by_cases h65536 : n ≤ 131071
  · exact Range65536.no_zero (by omega) h65536 hy' hyn hp
  by_cases h131072 : n ≤ 262143
  · exact Range131072.no_zero (by omega) h131072 hy' hyn hp
  exact Range262144.no_zero (by omega) (by omega) hy' hyn hp

end FiniteDeficit3


end LittleMimir.A066023.LowDeficitNorm
namespace LittleMimir.A066023.LowDeficit

private theorem upper_half_size {n t c : ℤ} (hn : 16 ≤ n) (ht : 1 < t)
    (hy : 0 < ceiling n-t) (hhalf : ceiling n ≤ 2*t) (hc : 0 < c)
    (he : t*(t-1)*(t+n-1)*(ceiling n-t)=F n*c) :
    ceiling n-t < 10*c := by
  let y := ceiling n-t
  let v := t*(t-1)*(t+n-1)
  have hmul := mul_nonneg (show 0≤n-16 by omega) (show 0≤n+1 by omega)
  have hHalf : 7*n^2 ≤ 15*(t-1) := by unfold ceiling at hhalf; nlinarith only [hmul,hhalf]
  have h1 : 0 ≤ t-1 := by omega
  have hTr : (t-1)^3 ≤ v := by
    have hM := mul_le_mul (show t-1≤t by omega) (show t-1≤t+n-1 by omega) h1 (by omega : 0≤t)
    have hW := mul_le_mul_of_nonneg_right hM h1
    unfold v
    nlinarith only [hW]
  have hPow : n^6 ≤ 10*v := by
    have hPow := pow_le_pow_left₀ (show 0≤7*n^2 by positivity) hHalf 3
    have hv : 0≤v := (pow_nonneg h1 3).trans hTr
    nlinarith only [hPow,hTr,hv]
  have hUp := mul_lt_mul_of_pos_right (f_upper (show 2 ≤ n by omega)) hc
  have hLo := mul_le_mul_of_nonneg_right hPow hy.le
  have hEq : v*y=F n*c := he
  change y < 10*c
  apply lt_of_mul_lt_mul_right _ (show 0≤n^6 by positivity)
  nlinarith only [hUp,hLo,hEq]

private def witness (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => ceiling n-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

private def support (Q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => Q i≠1

private def jet (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => -(t+n-1)
  | 4 => t+n-1
  | 5 => 1-n
  | _ => n*t-1

/-- Retain every input from the all-low chart. The descending witness exceeds
seventeen fifteenths of the base and the positive even cofactor has the lifted congruences. -/
private structure LowChart (n t c : ℤ) (Q : Fin 7 → ℤ) : Prop where
  base : 2 ≤ n
  shift : n < t
  primeCap : ∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ F n → (p:ℤ)^e < 2*n^4
  divides : F n ∣ t*F ((n+1)*t-1)
  excludesRamifiedPair : 7∣n+1 → ∀ i j, i.val<j.val → ¬F n∣7*witness n t i*witness n t j
  positive : ∀ i, 0 < Q i
  assigned : ∀ i, Q i∣witness n t i
  product : (∏ i,Q i)=F n
  disjoint : ∀ i j, i≠j → IsCoprime (Q i) (Q j)
  many : 4 ≤ (support Q).card
  separates : ∀ i j, i≠j → IsCoprime (Q i) (witness n t j)
  supportCofactor : ∃ d : ℤ, 0<d ∧ (∏ i ∈ support Q,witness n t i)=F n*d ∧
    d ≡ (n+1)*(∏ i ∈ support Q, jet n t i) [ZMOD n^2]
  lowOnly : Q 4=1 ∧ Q 5=1 ∧ Q 6=1
  lowerShift : n^3*(n-1) < 2*t^3
  descending : 17*n < 15*(ceiling n-t)
  cofactor : 0<c ∧ c<ceiling n-t
  equation : t*(t-1)*(t+n-1)*(ceiling n-t)=F n*c
  productCap : 256*F n*c<27*n^8
  cofactorCap : 128*c<27*n^2
  residueCombined : n^2*(n+1)∣
    7*c+7*(n+1)*t*(t-1)*(t+n-1)^2+n^2*t*(t-1)*(t-2)*(t-3)
  residueBase : n^4∣c+(n+1)*t*(t-1)*(t+n-1)^2-(n+1)*n^2*t*(t-1)*(t+n-1)
  residueAdjacent : n-1∣c+t^2*(t-1)^2
  evenCofactor : (2:ℤ)∣c

end LittleMimir.A066023.LowDeficit

namespace OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H1_R1

open LittleMimir.A066023.LowDeficit

/-- On the lower half of the shift interval the cofactor is bounded by two
explicit cubic inequalities, in addition to the lifted congruences. -/
def H1 : Prop :=
  ∀ (n t c : ℤ) (Q : Fin 7 → ℤ), LowChart n t c Q → 2*t≤ceiling n →
    c*n^4<2*(t+n-1)^3 → (t-1)^3<4*c*n^4 → False

/-- On the upper half, the descending witness exceeds seventeen fifteenths of the base, and for
bases at least sixteen the cofactor exceeds one tenth of that witness. -/
def H2 : Prop :=
  ∀ (n t c : ℤ) (Q : Fin 7 → ℤ), LowChart n t c Q → ceiling n<2*t →
    (16≤n → ceiling n-t<10*c) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H1_R1_H2_R1.H1 := by
  intro lower upper
  unfold OMA.R_oeis_a066023_R1_H1_R1_H2_R1.H1
  intro n t c Q chart h4 h5 h6 htn hpow hc he hPE hCE _hDesc _hCong hCombined
  obtain ⟨hn, ht, htN, hPrime, hDiv, hPair, hPos, hAssign, hProd, hDisj,
    hMany, hSep, hSupport⟩ := chart
  let y := ceiling n-t
  have hye : 0 < y := by dsimp [y,ceiling]; omega
  have hycap : y ≤ ceiling n-2 := by dsimp [y]; omega
  have hdef := deficit_equation he
  change y*(F n-G n y)=(y-c)*F n at hdef
  have hAbove : n < y := by
    by_contra! hyn
    have hr := short_deficit hn hye hyn hycap hdef
    have hycap' : y ≤ n^2-n-1 := by unfold ceiling at hycap; omega
    rcases hr with h1 | h3
    · rw [h1] at hdef
      by_cases hB : 1000≤n
      · apply LittleMimir.A066023.LowDeficitNorm.Deficit1.no_large hB hye.le hyn
        unfold F G ceiling at hdef
        linear_combination hdef
      · apply LittleMimir.A066023.LowDeficitNorm.FiniteDeficit1.no_small hn (by omega) hye hyn hycap'
        exact sub_eq_zero.mpr hdef
    · rw [h3] at hdef
      by_cases hB : 500000≤n
      · apply LittleMimir.A066023.LowDeficitNorm.Deficit3.no_large hB hye.le hyn
        unfold F G ceiling at hdef
        linear_combination hdef
      · apply LittleMimir.A066023.LowDeficitNorm.FiniteDeficit3.no_small hn (by omega) hye hyn hycap'
        exact sub_eq_zero.mpr hdef
  have hStrip : 17*n < 15*y := by
    by_contra! h
    have hP : LittleMimir.A066023.LowDeficitNorm.intP n y (y-c) = 0 := sub_eq_zero.mpr hdef
    exact LittleMimir.A066023.LowDeficitNorm.no_middle hn hAbove h (by unfold ceiling at hycap; omega) hP
  have hCy := cofactor_lt_deficit hn hye (by omega) hdef
  obtain ⟨hN4,hAdjacent,hEven⟩ := cofactor_lifted_congruences he
  have hChart : LowChart n t c Q :=
    ⟨hn,htn,hPrime,hDiv,hPair,hPos,hAssign,hProd,hDisj,hMany,hSep,hSupport,⟨h4,h5,h6⟩,
      hpow,hStrip,⟨hc,hCy⟩,he,hPE,hCE,hCombined,hN4,hAdjacent,hEven⟩
  by_cases hHalf : 2*t≤ceiling n
  · obtain ⟨hLo,hHi⟩ := lower_half_size hn ht hc hHalf he
    exact lower n t c Q hChart hHalf hLo hHi
  · exact upper n t c Q hChart (by omega) (fun h16 => upper_half_size h16 ht hye (by omega) hc he)

end OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H1_R1
