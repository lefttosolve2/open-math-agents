import OMAStatements.S_mo_320579

-- Problem: mo-320579
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_320579.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO320579

noncomputable section

def r : ℝ := Real.sqrt 13
def y : ℝ := (1 + r) / 2
def z : ℝ := 1 - y
def dlt : ℝ := Real.sqrt (y - 1)
def lam : ℝ := (y + dlt) / 2
def kap : ℝ := (y - dlt) / 2
def angle : ℝ := Real.arccos (z / 2)
def sig : ℝ := Real.sin angle

lemma r_sq : r ^ 2 = 13 := Real.sq_sqrt (by norm_num)
lemma r_range : 3 < r ∧ r < 4 := by
  have h : 0 ≤ r := Real.sqrt_nonneg _
  constructor <;> nlinarith [r_sq]
lemma y_range : 2 < y ∧ y < 5/2 := by
  unfold y
  constructor <;> linarith [r_range.1, r_range.2]
lemma y_sq : y ^ 2 = y + 3 := by
  unfold y
  linear_combination r_sq / 4
lemma yz_sum : y + z = 1 := by unfold z; ring
lemma yz_prod : y*z = -3 := by unfold z; linarith only [y_sq]
lemma yz_diff : y-z = r := by unfold z y; ring
lemma d_sq : dlt ^ 2 = y - 1 := Real.sq_sqrt (by linarith [y_range.1])
lemma d_range : 0 ≤ dlt ∧ dlt < 3/2 := by
  exact ⟨Real.sqrt_nonneg _, by nlinarith [d_sq, y_range.2]⟩
lemma lk_sum : lam + kap = y := by unfold lam kap; ring
lemma lk_diff : lam - kap = dlt := by unfold lam kap; ring
lemma lk_prod : lam*kap = 1 := by
  unfold lam kap
  linear_combination (y_sq - d_sq) / 4
lemma lam_gt : 1 < lam := by unfold lam; linarith [y_range.1, d_range.1]
lemma kap_range : 0 ≤ kap ∧ kap ≤ 1 := by
  have h : 0 < lam := by linarith [lam_gt]
  have e : kap = 1 / lam := (eq_div_iff h.ne').2 (by linarith only [lk_prod])
  rw [e]
  exact ⟨by positivity, (div_le_one h).2 lam_gt.le⟩
lemma cos_angle : Real.cos angle = z/2 := by
  apply Real.cos_arccos <;> unfold z <;> linarith [y_range.1, y_range.2]
lemma sig_pos : 0 < sig := by
  rw [sig, angle, Real.sin_arccos]
  apply Real.sqrt_pos.2
  have hz : -2 < z ∧ z < 0 := by unfold z; constructor <;> linarith [y_range.1,y_range.2]
  nlinarith [mul_pos (by linarith [hz.1] : 0 < 2+z) (by linarith [hz.2] : 0 < 2-z)]

def seqT : ℕ → ℤ
  | 0 => 4
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | k+4 => seqT (k+3) + seqT (k+2) + seqT (k+1) - seqT k

def pp (k : ℕ) : ℝ := lam^k + kap^k
def cc (k : ℕ) : ℝ := 2 * Real.cos ((k:ℝ)*angle)

lemma pp_rec (k : ℕ) : pp (k+2) = y*pp (k+1) - pp k := by
  unfold pp
  rw [← lk_sum]
  simp only [pow_succ]
  linear_combination -(lam^k + kap^k) * lk_prod

lemma cc_rec (k : ℕ) : cc (k+2) = z*cc (k+1) - cc k := by
  let t := ((k:ℝ)+1)*angle
  have ha : ((k+2:ℕ):ℝ)*angle = t+angle := by dsimp [t]; push_cast; ring
  have hb : (k:ℝ)*angle = t-angle := by dsimp [t]; ring
  have hc : ((k+1:ℕ):ℝ)*angle = t := by simp [t]
  unfold cc
  rw [ha, hb, hc, Real.cos_add, Real.cos_sub, cos_angle]
  ring

lemma fourth_rec (a b : ℝ) (s : ℕ → ℝ) (hs : a+b=1) (hp : a*b= -3)
    (h : ∀ k, s (k+2) = a*s (k+1) - s k) (k : ℕ) :
    s (k+4) = s (k+3) + s (k+2) + s (k+1) - s k := by
  linear_combination h (k+2) - b * h (k+1) + h k +
    (s (k+3) + s (k+1)) * hs - s (k+2) * hp

lemma trace_formula (k : ℕ) : (seqT k : ℝ) = pp k + cc k := by
  have p0 : pp 0 = 2 := by norm_num [pp]
  have p1 : pp 1 = y := by simpa [pp] using lk_sum
  have c0 : cc 0 = 2 := by norm_num [cc]
  have c1 : cc 1 = z := by simp [cc, cos_angle]; ring
  have p2 := pp_rec 0
  have c2 := cc_rec 0
  have p3 := pp_rec 1
  have c3 := cc_rec 1
  change pp 2 = y * pp 1 - pp 0 at p2
  change cc 2 = z * cc 1 - cc 0 at c2
  change pp 3 = y * pp 2 - pp 1 at p3
  change cc 3 = z * cc 2 - cc 1 at c3
  rw [p0,p1] at p2
  rw [c0,c1] at c2
  rw [p2,p1] at p3
  rw [c2,c1] at c3
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [seqT,p0,c0]
    | 1 => rw [p1,c1,yz_sum]; norm_num [seqT]
    | 2 => rw [p2,c2]; norm_num [seqT]; unfold z; linarith only [y_sq]
    | 3 => rw [p3,c3]; norm_num [seqT]; unfold z; linarith only [y_sq]
    | j+4 =>
      rw [seqT]
      push_cast
      rw [ih (j+3) (by omega), ih (j+2) (by omega), ih (j+1) (by omega), ih j (by omega),
        fourth_rec y z pp yz_sum yz_prod pp_rec,
        fourth_rec z y cc (by linarith only [yz_sum]) (by linarith only [yz_prod]) cc_rec]
      ring

end
end MO320579

namespace MO320579

noncomputable section

def phase (j : ℕ) : ℝ := ((j+2:ℕ):ℝ)*angle
def off0 (j : ℕ) : ℤ := seqT (j+3) + seqT (j+1)
def off1 (j : ℕ) : ℤ := seqT (j+3) - seqT (j+1)
def off2 (j : ℕ) : ℤ := seqT (j+4) - seqT j
def e0 (j : ℕ) : ℝ := (seqT (j+2):ℝ)*y - off0 j
def e1 (j : ℕ) : ℝ := (seqT (j+2):ℝ)*dlt - off1 j
def e2 (j : ℕ) : ℝ := (seqT (j+2):ℝ)*(y*dlt) - off2 j

lemma pow_gap (a b : ℝ) (h : a*b=1) (j : ℕ) :
    a^(j+3)-a^(j+1) = (a-b)*a^(j+2) := by
  simp only [pow_succ]
  linear_combination a^j*a*h

lemma pp_gap (j : ℕ) : pp (j+3) - pp (j+1) = dlt*(lam^(j+2)-kap^(j+2)) := by
  unfold pp
  rw [← lk_diff]
  linear_combination pow_gap lam kap lk_prod j + pow_gap kap lam (by linarith only [lk_prod]) j

lemma cc_gap (j : ℕ) : cc (j+3) - cc (j+1) = -4*sig*Real.sin (phase j) := by
  have ha : ((j+3:ℕ):ℝ)*angle = phase j + angle := by unfold phase; push_cast; ring
  have hb : ((j+1:ℕ):ℝ)*angle = phase j - angle := by unfold phase; push_cast; ring
  simp only [cc,ha,hb,Real.cos_add,Real.cos_sub,sig]
  ring

lemma wide_gap (a : ℝ) (s : ℕ → ℝ) (h : ∀ k, s (k+2) = a*s (k+1)-s k) (j : ℕ) :
    s (j+4)-s j = a*(s (j+3)-s (j+1)) := by
  linear_combination h (j+2) - h j

theorem error_formulas (j : ℕ) :
    e0 j = 2*r*Real.cos (phase j) ∧
    e1 j = 2*dlt*(kap^(j+2)+Real.cos (phase j)) + 4*sig*Real.sin (phase j) ∧
    e2 j = 2*y*dlt*(kap^(j+2)+Real.cos (phase j)) + 4*z*sig*Real.sin (phase j) := by
  have hc : cc (j+2) = 2*Real.cos (phase j) := rfl
  have hp : pp (j+2) = lam^(j+2)+kap^(j+2) := rfl
  unfold e0 e1 e2 off0 off1 off2
  push_cast
  simp only [trace_formula]
  refine ⟨?_, ?_, ?_⟩
  · rw [← yz_diff]
    linear_combination -(pp_rec (j+1)) - cc_rec (j+1) + (y-z)*hc
  · linear_combination - pp_gap j - cc_gap j + dlt*hp + dlt*hc
  · linear_combination - wide_gap y pp pp_rec j - wide_gap z cc cc_rec j -
        y * pp_gap j - z * cc_gap j + y*dlt*hp + y*dlt*hc

lemma ellipse (j : ℕ) :
    (e0 j / (2*r))^2 + ((y*e1 j-e2 j)/(4*sig*r))^2 = 1 := by
  obtain ⟨h0,h1,h2⟩ := error_formulas j
  have he : y*e1 j - e2 j = 4*sig*r*Real.sin (phase j) := by
    rw [← yz_diff,h1,h2]
    ring
  rw [h0, he]
  have hr : r ≠ 0 := by linarith [r_range.1]
  have hs := sig_pos.ne'
  have hc : 2*r*Real.cos (phase j)/(2*r) = Real.cos (phase j) := by field_simp
  have hv : 4*sig*r*Real.sin (phase j)/(4*sig*r) = Real.sin (phase j) := by field_simp
  rw [hc,hv,add_comm]
  exact Real.sin_sq_add_cos_sq _

end
end MO320579

namespace MO320579

noncomputable section

lemma abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma error_bounds (j : ℕ) : |e0 j| ≤ 30 ∧ |e1 j| ≤ 30 ∧ |e2 j| ≤ 30 := by
  obtain ⟨h0,h1,h2⟩ := error_formulas j
  let u := Real.cos (phase j)
  let v := Real.sin (phase j)
  let w := kap^(j+2)
  have hu : |u| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hv : |v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hw : |w| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg kap_range.1 _)]
    exact pow_le_one₀ kap_range.1 kap_range.2
  have hw' : |w+u| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hw,hu])
  have hs : |sig| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hr : |r| ≤ 4 := abs_le.mpr (by constructor <;> linarith [r_range.1,r_range.2])
  have hd : |dlt| ≤ 2 := abs_le.mpr (by constructor <;> linarith [d_range.1,d_range.2])
  have hy : |y| ≤ 5/2 := abs_le.mpr (by constructor <;> linarith [y_range.1,y_range.2])
  have hz : |z| ≤ 2 := abs_le.mpr (by unfold z; constructor <;> linarith [y_range.1,y_range.2])
  have a : |(2:ℝ)| ≤ 2 := by norm_num
  have b : |(4:ℝ)| ≤ 4 := by norm_num
  rw [h0,h1,h2]
  refine ⟨?_,?_,?_⟩
  · exact (abs_mul_bound (abs_mul_bound a hr) hu).trans (by norm_num)
  · apply (abs_add_le _ _).trans
    linarith only [abs_mul_bound (abs_mul_bound a hd) hw',abs_mul_bound (abs_mul_bound b hs) hv]
  · apply (abs_add_le _ _).trans
    linarith only [abs_mul_bound (abs_mul_bound (abs_mul_bound a hy) hd) hw',
      abs_mul_bound (abs_mul_bound (abs_mul_bound b hz) hs) hv]

lemma floor_box {a : ℝ} (h : |a| ≤ 30) : ⌊a⌋ ∈ Finset.Icc (-30 : ℤ) 30 := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  apply Finset.mem_Icc.mpr
  constructor
  · apply Int.le_floor.mpr
    exact_mod_cast ha
  · have hh := (Int.floor_le a).trans hb
    exact_mod_cast hh

def alpha : Fin 3 → ℝ := ![y,dlt,y*dlt]

lemma fract_shift (a : ℝ) (n : ℤ) : Int.fract a + (⌊a - n⌋ : ℤ) = a - n := by
  rw [Int.floor_sub_intCast]
  push_cast
  unfold Int.fract
  ring

lemma orbit_ellipse (j : ℕ) :
    let x := OMA.S_mo_320579.orbitPt alpha (seqT (j+2))
    ((x 0 + (⌊e0 j⌋ : ℤ)) / (2*r))^2 +
      ((y*(x 1 + (⌊e1 j⌋ : ℤ))-(x 2 + (⌊e2 j⌋ : ℤ))) / (4*sig*r))^2 = 1 := by
  let x := OMA.S_mo_320579.orbitPt alpha (seqT (j+2))
  have h0 : x 0 + (⌊e0 j⌋ : ℤ) = e0 j := fract_shift _ _
  have h1 : x 1 + (⌊e1 j⌋ : ℤ) = e1 j := fract_shift _ _
  have h2 : x 2 + (⌊e2 j⌋ : ℤ) = e2 j := fract_shift _ _
  change ((x 0 + _)/_)^2 + ((y*(x 1 + _)-(x 2 + _)) / _)^2 = 1
  rw [h0,h1,h2]
  exact ellipse j

lemma pow_lower (k : ℕ) : 1+(k:ℝ)*(lam-1) ≤ lam^k := by
  have hl : 0 ≤ lam := by linarith [lam_gt]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have h : 0 ≤ (k:ℝ)*(lam-1)^2 := by positivity
    nlinarith only [h, mul_le_mul_of_nonneg_right ih hl]

lemma trace_unbounded (b : ℤ) : ∃ j, b < seqT (j+2) := by
  have hl : 0 < lam-1 := by linarith [lam_gt]
  obtain ⟨j,hj⟩ := exists_nat_gt (((b:ℝ)+2)/(lam-1))
  have hm := (div_lt_iff₀ hl).mp hj
  refine ⟨j, ?_⟩
  have hg := pow_lower (j+2)
  push_cast at hg
  have hk := pow_nonneg kap_range.1 (j+2)
  have hc := Real.neg_one_le_cos (((j+2:ℕ):ℝ)*angle)
  have h : (b:ℝ) < (seqT (j+2):ℝ) := by
    rw [trace_formula,pp,cc]
    linarith only [hg,hm,hk,hc,hl]
  exact_mod_cast h

end
end MO320579

namespace MO320579

private theorem rat_pair_vanish {x : ℝ} (hx : Irrational x) (a b : ℚ)
    (h : (a : ℝ) + b * x = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · exact ⟨by simpa [hb] using h, hb⟩
  · exact False.elim (((hx.ratCast_mul hb).ratCast_add a).ne_zero h)

private theorem coordinate_remainder (a b c e : ℚ) (x : ℝ) (hx : x ^ 2 = x + 3) :
    ((a : ℝ) + b * x) ^ 2 - (x - 1) * ((c : ℝ) + e * x) ^ 2 =
      ((a ^ 2 + c ^ 2 + 3 * b ^ 2 - 6 * c * e : ℚ) : ℝ) +
        ((2 * a * b + b ^ 2 - c ^ 2 - 3 * e ^ 2 : ℚ) : ℝ) * x := by
  push_cast
  linear_combination ((b : ℝ)^2 - 2 * c * e - (e : ℝ)^2 * x) * hx

private theorem four_coordinates (y d : ℝ) (hy : y = (1 + Real.sqrt 13) / 2)
    (hd : d ^ 2 = y - 1) (a b c e : ℚ)
    (h : (a : ℝ) + b * y + (c + e * y) * d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have hr : Irrational (Real.sqrt 13) := by exact_mod_cast (show Nat.Prime 13 by norm_num).irrational_sqrt
  have hi : Irrational y := by
    rw [hy]
    simpa using (hr.ratCast_add 1).div_ratCast (q := 2) (by norm_num)
  have hy2 : y ^ 2 = y + 3 := by
    rw [hy]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  have hlin : (a : ℝ) + b * y = -((c + e * y) * d) := by linarith only [h]
  have hs : ((a : ℝ) + b * y) ^ 2 - (y - 1) * ((c : ℝ) + e * y) ^ 2 = 0 := by
    rw [hlin, neg_sq, mul_pow, hd]
    ring
  rw [coordinate_remainder a b c e y hy2] at hs
  obtain ⟨hu, hv⟩ := rat_pair_vanish hi _ _ hs
  let z := 1 - y
  have hz : z ^ 2 = z + 3 := by dsimp [z]; nlinarith only [hy2]
  have hzi : Irrational z := by simpa [z] using hi.ratCast_sub 1
  have hneg : z - 1 < 0 := by dsimp [z]; linarith [Real.sqrt_nonneg 13]
  have hzrel : ((a : ℝ) + b * z) ^ 2 - (z - 1) * ((c : ℝ) + e * z) ^ 2 = 0 := by
    rw [coordinate_remainder a b c e z hz, hu, hv]
    simp
  have hq : (c : ℝ) + e * z = 0 := by
    by_contra hq
    have hprod := mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hq)
    linarith only [hzrel, hprod, sq_nonneg ((a : ℝ) + b * z)]
  have hp : (a : ℝ) + b * z = 0 := by
    rw [hq] at hzrel
    simpa using hzrel
  obtain ⟨ha, hb⟩ := rat_pair_vanish hzi a b hp
  obtain ⟨hc, he⟩ := rat_pair_vanish hzi c e hq
  exact ⟨ha, hb, hc, he⟩

theorem independent (y d : ℝ) (hy : y = (1 + Real.sqrt 13) / 2)
    (hd : d ^ 2 = y - 1) :
    LinearIndependent ℚ (Fin.cons 1 (![y, d, y * d] : Fin 3 → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  change (∑ x : Fin 4, g x • ((Fin.cons 1 (![y, d, y * d] : Fin 3 → ℝ) : Fin 4 → ℝ) x)) = 0 at hg
  rw [Fin.sum_univ_four] at hg
  simp only [Rat.smul_def] at hg
  change (g 0 : ℝ) * 1 + (g 1 : ℝ) * y + (g 2 : ℝ) * d + (g 3 : ℝ) * (y * d) = 0 at hg
  obtain ⟨h₀, h₁, h₂, h₃⟩ := four_coordinates y d hy hd (g 0) (g 1) (g 2) (g 3)
    (by linear_combination hg)
  fin_cases i <;> assumption

end MO320579

namespace MO320579

open MvPolynomial

private noncomputable def shifted_factor (y A D : ℝ) (p q s : ℤ) :
    MvPolynomial (Fin 3) ℝ :=
  ((X 0 + C (p : ℝ)) * C A⁻¹) ^ 2 +
    ((C y * (X 1 + C (q : ℝ)) - (X 2 + C (s : ℝ))) * C D⁻¹) ^ 2 - 1

private theorem eval_shifted_factor (y A D : ℝ) (p q s : ℤ) (x : Fin 3 → ℝ) :
    eval x (shifted_factor y A D p q s) =
      ((x 0 + p) / A) ^ 2 + ((y * (x 1 + q) - (x 2 + s)) / D) ^ 2 - 1 := by
  simp [shifted_factor, div_eq_mul_inv]

private theorem shifted_factor_ne (y A D : ℝ) (p q s : ℤ) :
    shifted_factor y A D p q s ≠ 0 := by
  intro h
  let t : Fin 3 → ℝ := ![-(p : ℝ), -(q : ℝ), -(s : ℝ)]
  have hv := eval_shifted_factor y A D p q s t
  rw [h] at hv
  change eval t 0 = ((-(p : ℝ) + p) / A) ^ 2 +
    ((y * (-(q : ℝ) + q) - (-(s : ℝ) + s)) / D) ^ 2 - 1 at hv
  norm_num at hv

theorem shifted_polynomial (y A D : ℝ) :
    ∃ f : MvPolynomial (Fin 3) ℝ, f ≠ 0 ∧
      ∀ (x : Fin 3 → ℝ) (p q s : ℤ),
        p ∈ Finset.Icc (-30 : ℤ) 30 → q ∈ Finset.Icc (-30 : ℤ) 30 →
        s ∈ Finset.Icc (-30 : ℤ) 30 →
        ((x 0 + p) / A) ^ 2 + ((y * (x 1 + q) - (x 2 + s)) / D) ^ 2 = 1 →
        eval x f = 0 := by
  classical
  let box : Finset ℤ := Finset.Icc (-30) 30
  refine ⟨∏ p ∈ box, ∏ q ∈ box, ∏ s ∈ box, shifted_factor y A D p q s, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun p _ =>
      Finset.prod_ne_zero_iff.mpr fun q _ =>
        Finset.prod_ne_zero_iff.mpr fun s _ => shifted_factor_ne y A D p q s
  · intro x p q s hp hq hs h
    simp only [map_prod]
    apply Finset.prod_eq_zero (show p ∈ box from hp)
    apply Finset.prod_eq_zero (show q ∈ box from hq)
    apply Finset.prod_eq_zero (show s ∈ box from hs)
    rw [eval_shifted_factor, h, sub_self]

end MO320579

theorem OMA.solution : type_of% @OMA.S_mo_320579.main := by
  classical
  obtain ⟨f,hf,hzero⟩ := MO320579.shifted_polynomial MO320579.y (2*MO320579.r)
    (4*MO320579.sig*MO320579.r)
  refine ⟨3,MO320579.alpha,MO320579.independent _ _ rfl MO320579.d_sq,f,hf,?_⟩
  intro hfin
  obtain ⟨b,hb⟩ := hfin.bddAbove
  obtain ⟨j,hj⟩ := MO320579.trace_unbounded b
  obtain ⟨h0,h1,h2⟩ := MO320579.error_bounds j
  have hz : MvPolynomial.eval
      (OMA.S_mo_320579.orbitPt MO320579.alpha (MO320579.seqT (j+2))) f = 0 :=
    hzero _ _ _ _ (MO320579.floor_box h0) (MO320579.floor_box h1)
      (MO320579.floor_box h2) (MO320579.orbit_ellipse j)
  have hle : MO320579.seqT (j+2) ≤ b := hb hz
  exact (not_lt_of_ge hle) hj
