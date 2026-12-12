import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

noncomputable section
open Polynomial Complex Finset Metric Set
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (z : ℂ) : Prop := p.derivative.eval z = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {z | IsCriticalPoint p z}
theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (B : ℕ → ℝ) (hb : ∀ i<d, ‖P.coeff i‖ ≤ B i) (r : ℝ) (hr : 0<r)
    (hdom : (∑ i∈range d, B i*r^i)<‖P.coeff d‖*r^d)
    (z : ℂ) (hz : P.eval z=0) : ‖z‖<r := by
  by_contra! hout
  let t := ‖z‖/r
  have ht : 1 ≤ t := (one_le_div hr).mpr hout
  have hrt : r*t=‖z‖ := by dsimp [t]; field_simp
  have hsum := Polynomial.eval_eq_sum_range' (p:=P) (hdeg.trans_lt (Nat.lt_succ_self d)) z
  rw [hz,sum_range_succ] at hsum
  have htop : P.coeff d*z^d= -(∑ i∈range d, P.coeff i*z^i) := by
    linear_combination -hsum
  have he := congrArg norm htop
  simp only [norm_mul,norm_pow,norm_neg] at he
  have hh (i : ℕ) (hi : i∈range d) :
      ‖P.coeff i*z^i‖  ≤  B i*r^i*t^d := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow,←hrt,mul_pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i*z^i)).trans (sum_le_sum hh)
  rw [←sum_mul,←he,←hrt,mul_pow,←mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)


end EHP

noncomputable section

open Polynomial Finset Metric

namespace EHP

/-- The coefficients multiplying the derivative and the value difference
at a pair of critical points z and tz. Both auxiliary parameters are free. -/
def criticalPairDerivativeWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  1+b*(t^j-t^(n-1))

def criticalPairValueWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  n*(1-t^(j+1))-(j+1:ℕ)*(1-t^n+b*(t^j-t^(n-1)))

private def pairDerivative (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (1-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X)

private theorem pairDerivative_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDerivative p n t b).coeff j =
      (j+1:ℕ)*p.coeff (j+1)*criticalPairDerivativeWeight n j t b := by
  simp only [pairDerivative, criticalPairDerivativeWeight, coeff_add, coeff_C_mul,
    comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

private def pairDifference (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (n:ℂ)*(p-p.comp (C t*X)) -
    X*(C (1-t^n-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X))

private theorem pairDifference_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDifference p n t b).coeff (j+1) =
      p.coeff (j+1)*criticalPairValueWeight n j t b := by
  simp only [pairDifference, criticalPairValueWeight, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_add, comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

/-- Two critical equations bound the radius and the value difference
simultaneously. The derivative weight is normalized to one at the top
degree, whereas the top coefficient of the difference vanishes. -/
theorem critical_chord_le_of_weight_bounds (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j)
    (z t b a : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p (t*z))
    (R K : ℝ) (hR : 0<R)
    (radius : (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*
      ‖criticalPairDerivativeWeight n j t b‖*R^j) < n*R^(n-1))
    (chord : (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))
       ≤  n*K) :
    ‖p.eval z-p.eval (t*z)‖  ≤  K := by
  change p.derivative.eval z=0 at hz
  change p.derivative.eval (t*z)=0 at hw
  have last : n-1+1=n := by omega
  have pn : p.coeff n=1 := hd ▸ hp.coeff_natDegree
  let P := pairDerivative p n t b
  have pdeg : P.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [pairDerivative_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+1)]
    simp
  have ptop : P.coeff (n-1)=(n:ℂ) := by
    rw [pairDerivative_coeff,last,pn]
    simp [criticalPairDerivativeWeight]
  have pzero : P.eval z=0 := by
    simp only [P,pairDerivative,eval_add,eval_mul,eval_C,eval_comp,eval_X,hz,hw,mul_zero,add_zero]
  have rz : ‖z‖<R := by
    apply root_radius_of_coefficient_sum P (n-1) pdeg
      (fun j => ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖) _ R hR _ z pzero
    · intro j hj
      rw [pairDerivative_coeff,norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cap _ (by omega) (by omega)) (Nat.cast_nonneg _)) (norm_nonneg _)
    · simpa only [ptop,Complex.norm_natCast] using radius
  let G := pairDifference p n t a
  have gdeg : G.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pairDifference_coeff]
    rcases eq_or_lt_of_le (by omega : n ≤ j+1) with h|h
    · have hj : j=n-1 := by omega
      simp only [criticalPairValueWeight,hj,last,sub_self,mul_zero,add_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ h),zero_mul]
  have gzero : G.coeff 0=0 := by
    simp [G,pairDifference,coeff_sub,coeff_C_mul,comp_C_mul_X_coeff]
  have gv : G.eval z=(n:ℂ)*(p.eval z-p.eval (t*z)) := by
    simp only [G,pairDifference,eval_sub,eval_mul,eval_C,eval_comp,eval_X,eval_add,
      hz,hw,mul_zero,add_zero,sub_zero]
  have es := Polynomial.eval_eq_sum_range' (p:=G) (gdeg.trans_lt (Nat.lt_succ_self _)) z
  rw [sum_range_succ',gzero,zero_mul,add_zero] at es
  have vals : (n:ℝ)*‖p.eval z-p.eval (t*z)‖  ≤ 
      ∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1) := by
    rw [←Complex.norm_natCast n,←norm_mul,←gv,es]
    apply (norm_sum_le ..).trans (sum_le_sum ?_)
    intro j hj
    have hj' := mem_range.mp hj
    rw [pairDifference_coeff,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (cap _ (by omega) (by omega)) (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) rz.le _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg ((norm_nonneg _).trans (cap _ (by omega) (by omega))) (norm_nonneg _))
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : 0<(n:ℝ))).mp (vals.trans chord)

/-- A cover of the closed unit disk of ratios gives a uniform bound on
the entire set of critical values. Coincident critical points are included. -/
theorem critical_diameter_le_of_ratio_cover (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j) (K : ℝ) (hK : 0 ≤ K)
    (cover : ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0<R ∧
      (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖*R^j)
        < n*R^(n-1) ∧
      (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*K) :
    diam (criticalValues p)  ≤  K := by
  have ordered (z w : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p w)
      (hle : ‖w‖ ≤ ‖z‖) : ‖p.eval z-p.eval w‖ ≤ K := by
    by_cases h : z=0
    · subst z
      have hw₀ : w=0 := norm_le_zero_iff.mp (by simpa only [norm_zero] using hle)
      simpa only [hw₀,sub_self,norm_zero] using hK
    let t := w/z
    have htz : t*z=w := div_mul_cancel₀ _ h
    have ht : ‖t‖ ≤ 1 := by
      rw [show ‖t‖=‖w‖/‖z‖ from norm_div ..]
      exact (div_le_one (norm_pos_iff.mpr h)).mpr hle
    obtain ⟨R,b,a,hR,r,c⟩ := cover t ht
    rw [←htz] at hw ⊢
    exact critical_chord_le_of_weight_bounds p hp n hn hd M cap z t b a hz hw R K hR r c
  apply diam_le_of_forall_dist_le hK
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [dist_eq_norm]
  rcases le_total ‖w‖ ‖z‖ with h|h
  · exact ordered z w hz hw h
  · rw [norm_sub_rev]; exact ordered w z hw hz h

end EHP


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates

open Finset
namespace EHP.Certificates.CriticalPair

def base : ℕ := 4096

structure Witness where
  radius : ℕ
  bRe : ℤ
  bIm : ℤ
  aRe : ℤ
  aIm : ℤ

def point (x y : ℤ) : IntRectangle := ⟨.point x,.point y⟩

def boxPow (I : IntRectangle) : ℕ → IntRectangle
  | 0 => .realPoint 1
  | k+1 => (boxPow I k).mul I

/-- All powers are enclosed at the same integer scale, including the constant. -/
def commonPower (I : IntRectangle) (n j : ℕ) : IntRectangle :=
  (boxPow I j).scale (base^(n-j))

def upperNorm (I : IntRectangle) : ℕ := I.normSq.hi.toNat.sqrt+1

def derivativeBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  (IntRectangle.realPoint (base^(n+1):ℕ)).add ((point w.bRe w.bIm).mul
    ((commonPower I n j).sub (commonPower I n (n-1))))

def valueBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  let P := commonPower I n
  ((P 0).sub (P (j+1)) |>.scale (n*base)).sub
    ((((P 0).sub (P n)).scale base |>.add ((point w.aRe w.aIm).mul
      ((P j).sub (P (n-1))))).scale (j+1))

def normBound (n : ℕ) (I : IntRectangle) : ℚ := (upperNorm I:ℚ)/(base:ℚ)^(n+1)

def Valid (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) : Prop :=
  let R := (w.radius:ℚ)/(base:ℚ)
  0<R ∧
  (∑ j ∈ range (n-1), ((j+1:ℕ):ℚ)*M (j+1)*normBound n (derivativeBox n j I w)*R^j)
    < n*R^(n-1) ∧
  (∑ j ∈ range (n-1), M (j+1)*normBound n (valueBox n j I w)*R^(j+1))  ≤  n*K

instance (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) :
    Decidable (Valid n M K I w) := by unfold Valid; infer_instance

noncomputable section
private def decode (x y : ℤ) : ℂ := (⟨(x:ℝ),(y:ℝ)⟩ : ℂ)/(base:ℂ)

private theorem point_correct (x y : ℤ) : (point x y).Contains ((base:ℂ)*decode x y) := by
  have hb : (base:ℂ) ≠ 0 := by norm_num [base]
  rw [decode,mul_comm,div_mul_cancel₀ _ hb]
  exact ⟨IntSpan.point_mem _,IntSpan.point_mem _⟩

private theorem boxPow_correct (I : IntRectangle) (z : ℂ) (h : I.Contains z) (j : ℕ) :
    (boxPow I j).Contains (z^j) := by
  induction j with
  | zero => simpa only [boxPow,pow_zero,Int.cast_one] using IntRectangle.realPoint_mem 1
  | succ k ih => simpa only [boxPow,pow_succ] using IntRectangle.mul_mem ih h

private theorem commonPower_correct (I : IntRectangle) (n j : ℕ) (hj : j ≤ n)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    (commonPower I n j).Contains ((base:ℂ)^n*t^j) := by
  have e : ((base^(n-j):ℕ):ℂ)*((base:ℂ)*t)^j=(base:ℂ)^n*t^j := by
    rw [Nat.cast_pow,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  rw [←e]
  exact IntRectangle.scale_mem _ (boxPow_correct I ((base:ℂ)*t) h j)

private theorem normBound_correct (n : ℕ) (I : IntRectangle) (z : ℂ)
    (h : I.Contains ((base:ℂ)^(n+1)*z)) : ‖z‖ ≤ (normBound n I:ℝ) := by
  have hsq := (IntRectangle.normSq_mem h).2
  have a : (I.normSq.hi:ℝ) ≤ (I.normSq.hi.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  have b : (I.normSq.hi.toNat:ℝ) ≤ (upperNorm I:ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' I.normSq.hi.toNat).le
  have hab := (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg (upperNorm I))).mp (hsq.trans (a.trans b))
  rw [norm_mul,norm_pow,Complex.norm_natCast] at hab
  simp only [normBound,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow]
  apply (le_div_iff₀ (by norm_num [base] : 0<(base:ℝ)^(n+1))).mpr
  simpa only [mul_comm ‖z‖] using hab

private theorem derivativeBox_correct (n j : ℕ) (hj : j ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairDerivativeWeight n j t (decode w.bRe w.bIm)‖ ≤ (normBound n (derivativeBox n j I w):ℝ) := by
  apply normBound_correct
  have u := IntRectangle.add_mem (IntRectangle.realPoint_mem ((base^(n+1):ℕ):ℤ))
    (IntRectangle.mul_mem (point_correct w.bRe w.bIm)
      (IntRectangle.sub_mem (commonPower_correct I n j hj t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))
  convert u using 1
  · rfl
  unfold criticalPairDerivativeWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

private theorem valueBox_correct (n j : ℕ) (hj : j+1 ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairValueWeight n j t (decode w.aRe w.aIm)‖ ≤ (normBound n (valueBox n j I w):ℝ) := by
  apply normBound_correct
  have u := IntRectangle.sub_mem
    (IntRectangle.scale_mem (n*base) (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
      (commonPower_correct I n (j+1) hj t h)))
    (IntRectangle.scale_mem (j+1) (IntRectangle.add_mem
      (IntRectangle.scale_mem base (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
        (commonPower_correct I n n le_rfl t h)))
      (IntRectangle.mul_mem (point_correct w.aRe w.aIm) (IntRectangle.sub_mem
        (commonPower_correct I n j (by omega) t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))))
  convert u using 1
  · rfl
  unfold criticalPairValueWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

def BoundsAt (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (t : ℂ) : Prop :=
  ∃ (R : ℝ) (b a : ℂ), 0<R ∧
    (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*‖criticalPairDerivativeWeight n j t b‖*R^j)
      < n*R^(n-1) ∧
    (∑ j ∈ range (n-1), (M (j+1):ℝ)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*(K:ℝ)

theorem valid_sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle} {w : Witness}
    (positive : ∀ j, 0 ≤ M j) (ok : Valid n M K I w) (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    BoundsAt n M K t := by
  let R := (w.radius:ℚ)/(base:ℚ)
  obtain ⟨rp,rad,val⟩ := ok
  have hr : 0<(R:ℝ) := by exact_mod_cast rp
  refine ⟨(R:ℝ),decode w.bRe w.bIm,decode w.aRe w.aIm,hr,?_,?_⟩
  · refine lt_of_le_of_lt (sum_le_sum (g:=fun j => ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*
        (normBound n (derivativeBox n j I w):ℝ)*(R:ℝ)^j) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (derivativeBox_correct n j (by have := mem_range.mp hj; omega) I w t h)
        (mul_nonneg (Nat.cast_nonneg _) hM)) (pow_nonneg hr.le _)
    · exact_mod_cast rad
  · refine le_trans (sum_le_sum (g:=fun j => (M (j+1):ℝ)*(normBound n (valueBox n j I w):ℝ)*
        (R:ℝ)^(j+1)) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (valueBox_correct n j (by have := mem_range.mp hj; omega) I w t h) hM) (pow_nonneg hr.le _)
    · exact_mod_cast val

end
end EHP.Certificates.CriticalPair

open Polynomial Metric Finset

namespace EHP.Certificates.CriticalPair

def root : IntRectangle := ⟨⟨-(base:ℤ),base⟩,⟨0,base⟩⟩

def half (I : IntSpan) (right : Bool) : IntSpan :=
  let m := (I.lo+I.hi)/2
  if right then ⟨m,I.hi⟩ else ⟨I.lo,m⟩

def quadrant (I : IntRectangle) (right upper : Bool) : IntRectangle :=
  ⟨half I.re right,half I.im upper⟩

inductive Tree where
  | outside
  | leaf (w : Witness)
  | branch (sw se nw ne : Tree)

def Tree.check (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Tree → Bool
  | .outside => decide ((base:ℤ)^2<I.normSq.lo)
  | .leaf w => decide (Valid n M K I w)
  | .branch sw se nw ne => sw.check n M K (quadrant I false false) &&
      se.check n M K (quadrant I true false) && nw.check n M K (quadrant I false true) &&
      ne.check n M K (quadrant I true true)

def Covered (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Prop :=
  ∃ tree : Tree, tree.check n M K I = true

theorem covered_branch {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle}
    (sw : Covered n M K (quadrant I false false)) (se : Covered n M K (quadrant I true false))
    (nw : Covered n M K (quadrant I false true)) (ne : Covered n M K (quadrant I true true)) :
    Covered n M K I := by
  obtain ⟨a,ha⟩ := sw
  obtain ⟨b,hb⟩ := se
  obtain ⟨c,hc⟩ := nw
  obtain ⟨d,hd⟩ := ne
  exact ⟨.branch a b c d,by simp only [Tree.check,ha,hb,hc,hd,Bool.and_self]⟩

noncomputable section

private theorem half_contains {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  rcases le_total x (((I.lo+I.hi)/2:ℤ):ℝ) with hl|hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩

private theorem root_contains {t : ℂ} (ht : ‖t‖ ≤ 1) (hp : 0 ≤ t.im) :
    root.Contains ((base:ℂ)*t) := by
  have r := abs_le.mp ((Complex.abs_re_le_norm t).trans ht)
  have i := (le_abs_self t.im).trans ((Complex.abs_im_le_norm t).trans ht)
  change root.re.Contains (((base:ℂ)*t).re) ∧ root.im.Contains (((base:ℂ)*t).im)
  simp only [root,IntSpan.Contains,Int.cast_natCast,Int.cast_neg,Int.cast_zero,
    Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero]
  have hb : 0 ≤ (base:ℝ) := Nat.cast_nonneg _
  constructor <;> constructor
  · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left r.1 hb
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left r.2 hb
  · exact mul_nonneg hb hp
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left i hb

private theorem boundsAt_conj {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {t : ℂ} (h : BoundsAt n M K (star t)) :
    BoundsAt n M K t := by
  obtain ⟨R,b,a,hr,rad,diff⟩ := h
  have ew (j : ℕ) : criticalPairDerivativeWeight n j t (star b) =
      star (criticalPairDerivativeWeight n j (star t) b) := by
    simp [criticalPairDerivativeWeight]
  have ev (j : ℕ) : criticalPairValueWeight n j t (star a) =
      star (criticalPairValueWeight n j (star t) a) := by
    simp [criticalPairValueWeight]
  refine ⟨R,star b,star a,hr,?_,?_⟩
  · simpa only [ew,norm_star] using! rad
  · simpa only [ev,norm_star] using! diff

theorem Tree.sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (positive : ∀ j, 0 ≤ M j)
    (tree : Tree) {I : IntRectangle} (ok : tree.check n M K I=true)
    (t : ℂ) (ht : ‖t‖ ≤ 1) (h : I.Contains ((base:ℂ)*t)) : BoundsAt n M K t := by
  induction tree generalizing I with
  | outside =>
    have out : (base:ℤ)^2<I.normSq.lo := of_decide_eq_true ok
    have out' : (base:ℝ)^2<(I.normSq.lo:ℝ) := by exact_mod_cast out
    have hm := (IntRectangle.normSq_mem h).1
    rw [norm_mul,Complex.norm_natCast] at hm
    have small : (base:ℝ)*‖t‖  ≤  base := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg base : 0 ≤ (base:ℝ))
    exact (out'.not_ge (hm.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) small 2))).elim
  | leaf w => exact valid_sound positive (of_decide_eq_true ok) t h
  | branch a b c d ia ib ic id =>
    obtain ⟨ha,hb,hc,hd⟩ := (by simpa only [Tree.check,Bool.and_eq_true,and_assoc] using ok :
      a.check n M K (quadrant I false false)=true ∧ b.check n M K (quadrant I true false)=true ∧
      c.check n M K (quadrant I false true)=true ∧ d.check n M K (quadrant I true true)=true)
    rcases half_contains h.1 with hl|hr <;> rcases half_contains h.2 with hbot|htop
    · exact ia ha ⟨hl,hbot⟩
    · exact ic hc ⟨hl,htop⟩
    · exact ib hb ⟨hr,hbot⟩
    · exact id hd ⟨hr,htop⟩

theorem diameter_of_cover {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (pos : ∀ j,0 ≤ M j)
    (cert : Covered n M K root) (p : ℂ[X]) (hp : p.Monic) (hn : 0<n) (hd : p.natDegree=n)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ (M j:ℝ)) (hK : 0 ≤ K) :
    diam (criticalValues p) ≤ (K:ℝ) := by
  obtain ⟨tree,ok⟩ := cert
  apply critical_diameter_le_of_ratio_cover p hp n hn hd _ cap _ (by exact_mod_cast hK)
  intro t ht
  by_cases h : 0 ≤ t.im
  · exact tree.sound pos ok t ht (root_contains ht h)
  · apply boundsAt_conj
    have hc : ‖star t‖ ≤ 1 := by simpa only [norm_star] using ht
    exact tree.sound pos ok (star t) hc (root_contains hc (by
      simpa only [Complex.star_def,Complex.conj_im,neg_nonneg] using (le_of_not_ge h)))

end
end EHP.Certificates.CriticalPair

namespace EHP.Certificates.SepticCriticalPairs.Full
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 400/1000
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 853/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 7 caps Limit box

end EHP.Certificates.SepticCriticalPairs.Full

namespace EHP.Certificates.SepticCriticalPairs.Full
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001130 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.leaf ⟨4233,-1936,-2141,6961,-2573⟩) (.leaf ⟨4242,-1928,-2233,3461,-1450⟩) (.leaf ⟨4228,-1891,-2138,6921,-2524⟩) (.branch (.leaf ⟨4175,-1896,-2206,6918,-2497⟩) (.leaf ⟨4180,-1891,-2252,6856,-2457⟩) (.leaf ⟨4173,-1873,-2204,6897,-2472⟩) (.leaf ⟨4178,-1869,-2250,6834,-2434⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001131 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4190,-1933,-2304,6836,-2463⟩) (.leaf ⟨4195,-1928,-2351,6770,-2420⟩) (.leaf ⟨4188,-1910,-2301,6813,-2439⟩) (.leaf ⟨4192,-1904,-2348,6747,-2398⟩)) (.branch (.leaf ⟨4200,-1922,-2399,6700,-2376⟩) (.leaf ⟨4205,-1915,-2447,6627,-2332⟩) (.leaf ⟨4197,-1898,-2395,6677,-2355⟩) (.leaf ⟨4202,-1891,-2443,6602,-2313⟩)) (.branch (.leaf ⟨4185,-1886,-2299,6791,-2417⟩) (.leaf ⟨4190,-1880,-2345,6723,-2376⟩) (.leaf ⟨4182,-1862,-2296,6770,-2395⟩) (.leaf ⟨4187,-1857,-2342,6700,-2356⟩)) (.branch (.leaf ⟨4195,-1874,-2392,6651,-2335⟩) (.leaf ⟨4200,-1867,-2440,6576,-2294⟩) (.leaf ⟨4192,-1851,-2389,6627,-2316⟩) (.leaf ⟨4197,-1843,-2436,6550,-2276⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001132 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4160,-1859,-2113,6993,-2522⟩) (.leaf ⟨4165,-1855,-2157,6937,-2486⟩) (.leaf ⟨4158,-1837,-2111,6974,-2498⟩) (.leaf ⟨4163,-1833,-2155,6917,-2463⟩)) (.branch (.leaf ⟨4170,-1851,-2202,6877,-2450⟩) (.leaf ⟨4175,-1846,-2247,6814,-2412⟩) (.leaf ⟨4168,-1828,-2200,6856,-2428⟩) (.leaf ⟨4173,-1823,-2244,6792,-2392⟩)) (.branch (.leaf ⟨4155,-1815,-2109,6956,-2475⟩) (.leaf ⟨4160,-1811,-2153,6898,-2441⟩) (.leaf ⟨4153,-1793,-2107,6936,-2452⟩) (.leaf ⟨4157,-1789,-2150,6879,-2420⟩)) (.branch (.leaf ⟨4165,-1806,-2197,6836,-2407⟩) (.leaf ⟨4170,-1801,-2242,6771,-2372⟩) (.leaf ⟨4162,-1784,-2194,6816,-2386⟩) (.leaf ⟨4167,-1777,-2239,6750,-2353⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001133 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4180,-1840,-2293,6747,-2375⟩) (.leaf ⟨4185,-1834,-2339,6676,-2336⟩) (.leaf ⟨4177,-1816,-2290,6725,-2355⟩) (.leaf ⟨4182,-1808,-2336,6653,-2318⟩)) (.branch (.leaf ⟨4190,-1827,-2385,6601,-2298⟩) (.leaf ⟨4195,-1820,-2432,6523,-2258⟩) (.leaf ⟨4187,-1804,-2382,6577,-2280⟩) (.leaf ⟨4192,-1796,-2428,6497,-2242⟩)) (.branch (.leaf ⟨4175,-1795,-2287,6702,-2336⟩) (.leaf ⟨4180,-1788,-2332,6628,-2300⟩) (.leaf ⟨4173,-1772,-2284,6678,-2318⟩) (.leaf ⟨4178,-1765,-2329,6604,-2283⟩)) (.branch (.leaf ⟨4185,-1781,-2378,6551,-2263⟩) (.leaf ⟨4190,-1773,-2424,6469,-2226⟩) (.leaf ⟨4183,-1758,-2374,6524,-2247⟩) (.leaf ⟨4187,-1738,-2422,6442,-2211⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001230 : BoxCovered ⟨⟨-3456,-3392⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨4051,-1637,-1508,7242,-2727⟩) (.outside) (.outside)) (.branch (.leaf ⟨4057,-1638,-1544,7242,-2674⟩) (.leaf ⟨4062,-1638,-1580,7241,-2621⟩) (.leaf ⟨4054,-1620,-1544,7215,-2675⟩) (.leaf ⟨4059,-1620,-1580,7214,-2622⟩)) (.outside) (.branch (.leaf ⟨4051,-1602,-1545,7189,-2675⟩) (.leaf ⟨4057,-1602,-1580,7188,-2623⟩) (.leaf ⟨4049,-1584,-1545,7163,-2676⟩) (.leaf ⟨4054,-1584,-1580,7162,-2624⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001231 : BoxCovered ⟨⟨-3392,-3328⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4067,-1638,-1617,7239,-2568⟩) (.leaf ⟨4073,-1638,-1654,7233,-2520⟩) (.leaf ⟨4065,-1620,-1617,7212,-2569⟩) (.leaf ⟨4070,-1620,-1653,7209,-2517⟩)) (.branch (.leaf ⟨4078,-1637,-1691,7217,-2489⟩) (.leaf ⟨4083,-1636,-1729,7191,-2467⟩) (.leaf ⟨4075,-1619,-1690,7198,-2475⟩) (.leaf ⟨4080,-1617,-1728,7176,-2448⟩)) (.branch (.leaf ⟨4062,-1602,-1616,7186,-2570⟩) (.leaf ⟨4067,-1601,-1653,7183,-2517⟩) (.leaf ⟨4059,-1584,-1616,7159,-2571⟩) (.leaf ⟨4065,-1583,-1652,7156,-2518⟩)) (.branch (.leaf ⟨4073,-1600,-1690,7176,-2468⟩) (.leaf ⟨4078,-1598,-1727,7159,-2433⟩) (.leaf ⟨4070,-1582,-1689,7151,-2467⟩) (.leaf ⟨4075,-1580,-1726,7139,-2423⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001232 : BoxCovered ⟨⟨-3456,-3392⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4046,-1567,-1545,7138,-2676⟩) (.leaf ⟨4051,-1566,-1580,7136,-2625⟩) (.outside) (.leaf ⟨4049,-1549,-1580,7110,-2626⟩)) (.outside) (.branch (.outside) (.leaf ⟨4046,-1531,-1579,7084,-2627⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001233 : BoxCovered ⟨⟨-3392,-3328⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4057,-1566,-1616,7133,-2573⟩) (.leaf ⟨4062,-1565,-1652,7130,-2520⟩) (.leaf ⟨4054,-1548,-1615,7107,-2574⟩) (.leaf ⟨4059,-1547,-1651,7103,-2522⟩)) (.branch (.leaf ⟨4067,-1563,-1688,7125,-2468⟩) (.leaf ⟨4073,-1561,-1725,7117,-2419⟩) (.leaf ⟨4065,-1545,-1687,7099,-2470⟩) (.leaf ⟨4070,-1543,-1724,7092,-2418⟩)) (.branch (.leaf ⟨4051,-1530,-1615,7081,-2576⟩) (.leaf ⟨4057,-1529,-1650,7077,-2524⟩) (.leaf ⟨4049,-1513,-1614,7055,-2578⟩) (.leaf ⟨4054,-1511,-1649,7051,-2527⟩)) (.branch (.leaf ⟨4062,-1527,-1686,7072,-2472⟩) (.leaf ⟨4067,-1525,-1723,7066,-2420⟩) (.leaf ⟨4059,-1509,-1685,7046,-2475⟩) (.leaf ⟨4065,-1506,-1721,7040,-2422⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001300 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.leaf ⟨4175,-1780,-1791,7218,-2626⟩) (.leaf ⟨4185,-1778,-1872,7135,-2574⟩) (.leaf ⟨4170,-1741,-1790,7191,-2575⟩) (.branch (.leaf ⟨4114,-1748,-1851,7173,-2551⟩) (.leaf ⟨4119,-1746,-1891,7133,-2526⟩) (.leaf ⟨4112,-1728,-1850,7158,-2526⟩) (.leaf ⟨4117,-1726,-1890,7118,-2502⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001301 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4130,-1785,-1935,7121,-2549⟩) (.leaf ⟨4135,-1783,-1977,7076,-2521⟩) (.leaf ⟨4127,-1765,-1934,7106,-2524⟩) (.leaf ⟨4132,-1762,-1975,7060,-2497⟩)) (.branch (.leaf ⟨4140,-1780,-2019,7027,-2491⟩) (.leaf ⟨4145,-1776,-2061,6974,-2461⟩) (.leaf ⟨4137,-1758,-2017,7010,-2469⟩) (.leaf ⟨4142,-1755,-2059,6957,-2440⟩)) (.branch (.leaf ⟨4125,-1744,-1932,7090,-2500⟩) (.leaf ⟨4130,-1741,-1974,7043,-2474⟩) (.leaf ⟨4122,-1723,-1931,7074,-2477⟩) (.leaf ⟨4127,-1720,-1972,7027,-2452⟩)) (.branch (.leaf ⟨4135,-1737,-2015,6993,-2447⟩) (.leaf ⟨4140,-1733,-2057,6939,-2418⟩) (.leaf ⟨4132,-1717,-2013,6977,-2425⟩) (.leaf ⟨4137,-1712,-2055,6922,-2398⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001302 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4099,-1712,-1770,7216,-2544⟩) (.leaf ⟨4104,-1710,-1809,7181,-2523⟩) (.leaf ⟨4096,-1692,-1769,7202,-2519⟩) (.leaf ⟨4101,-1690,-1808,7167,-2499⟩)) (.branch (.leaf ⟨4109,-1708,-1849,7144,-2501⟩) (.leaf ⟨4114,-1706,-1889,7103,-2478⟩) (.leaf ⟨4106,-1688,-1848,7130,-2478⟩) (.leaf ⟨4112,-1686,-1887,7088,-2456⟩)) (.branch (.leaf ⟨4093,-1673,-1768,7188,-2495⟩) (.leaf ⟨4099,-1671,-1807,7153,-2475⟩) (.leaf ⟨4091,-1653,-1768,7174,-2471⟩) (.leaf ⟨4096,-1651,-1806,7140,-2452⟩)) (.branch (.leaf ⟨4104,-1669,-1846,7115,-2455⟩) (.leaf ⟨4109,-1666,-1886,7074,-2434⟩) (.leaf ⟨4101,-1649,-1845,7102,-2433⟩) (.leaf ⟨4106,-1646,-1884,7060,-2413⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001303 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4119,-1703,-1929,7059,-2455⟩) (.leaf ⟨4124,-1700,-1970,7012,-2430⟩) (.leaf ⟨4117,-1683,-1928,7044,-2433⟩) (.leaf ⟨4122,-1679,-1968,6996,-2409⟩)) (.branch (.leaf ⟨4130,-1696,-2011,6960,-2405⟩) (.leaf ⟨4135,-1691,-2053,6905,-2379⟩) (.leaf ⟨4127,-1675,-2009,6944,-2385⟩) (.leaf ⟨4132,-1671,-2050,6888,-2360⟩)) (.branch (.leaf ⟨4114,-1663,-1926,7029,-2412⟩) (.leaf ⟨4119,-1659,-1966,6981,-2389⟩) (.leaf ⟨4112,-1643,-1924,7014,-2392⟩) (.leaf ⟨4117,-1639,-1964,6965,-2370⟩)) (.branch (.leaf ⟨4124,-1655,-2007,6928,-2366⟩) (.leaf ⟨4130,-1650,-2048,6871,-2342⟩) (.leaf ⟨4122,-1634,-2005,6912,-2348⟩) (.leaf ⟨4127,-1629,-2046,6855,-2325⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001310 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4150,-1772,-2104,6918,-2430⟩) (.leaf ⟨4155,-1767,-2148,6859,-2399⟩) (.leaf ⟨4147,-1750,-2102,6901,-2410⟩) (.leaf ⟨4152,-1745,-2145,6840,-2379⟩)) (.branch (.leaf ⟨4160,-1762,-2192,6796,-2367⟩) (.leaf ⟨4165,-1756,-2236,6728,-2334⟩) (.leaf ⟨4157,-1740,-2189,6776,-2348⟩) (.leaf ⟨4163,-1734,-2233,6706,-2316⟩)) (.branch (.leaf ⟨4145,-1729,-2100,6882,-2390⟩) (.leaf ⟨4150,-1724,-2143,6820,-2360⟩) (.leaf ⟨4142,-1708,-2097,6864,-2370⟩) (.leaf ⟨4147,-1702,-2140,6802,-2342⟩)) (.branch (.leaf ⟨4155,-1718,-2186,6755,-2330⟩) (.leaf ⟨4160,-1712,-2229,6685,-2300⟩) (.leaf ⟨4152,-1696,-2183,6735,-2313⟩) (.leaf ⟨4158,-1690,-2226,6662,-2284⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001311 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,-1750,-2280,6656,-2301⟩) (.leaf ⟨4175,-1743,-2325,6580,-2267⟩) (.leaf ⟨4168,-1727,-2277,6633,-2284⟩) (.leaf ⟨4173,-1720,-2321,6555,-2251⟩)) (.branch (.leaf ⟨4180,-1735,-2370,6499,-2232⟩) (.leaf ⟨4185,-1727,-2416,6414,-2197⟩) (.leaf ⟨4178,-1712,-2366,6472,-2218⟩) (.leaf ⟨4183,-1704,-2412,6385,-2184⟩)) (.branch (.leaf ⟨4165,-1705,-2273,6610,-2269⟩) (.leaf ⟨4170,-1698,-2318,6531,-2237⟩) (.leaf ⟨4163,-1683,-2270,6586,-2254⟩) (.leaf ⟨4168,-1676,-2314,6505,-2223⟩)) (.branch (.leaf ⟨4175,-1690,-2362,6447,-2204⟩) (.leaf ⟨4180,-1681,-2407,6357,-2172⟩) (.leaf ⟨4173,-1668,-2358,6419,-2192⟩) (.leaf ⟨4178,-1659,-2403,6327,-2160⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001312 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4140,-1686,-2095,6846,-2352⟩) (.leaf ⟨4145,-1681,-2137,6782,-2325⟩) (.leaf ⟨4137,-1665,-2092,6828,-2334⟩) (.leaf ⟨4142,-1660,-2134,6764,-2308⟩)) (.branch (.leaf ⟨4150,-1675,-2180,6714,-2297⟩) (.leaf ⟨4155,-1668,-2223,6641,-2268⟩) (.leaf ⟨4147,-1651,-2178,6695,-2281⟩) (.leaf ⟨4153,-1647,-2219,6619,-2254⟩)) (.branch (.leaf ⟨4135,-1645,-2089,6810,-2317⟩) (.leaf ⟨4140,-1639,-2131,6744,-2292⟩) (.leaf ⟨4132,-1624,-2087,6793,-2301⟩) (.leaf ⟨4137,-1618,-2128,6726,-2277⟩)) (.branch (.leaf ⟨4145,-1632,-2173,6673,-2266⟩) (.leaf ⟨4150,-1625,-2216,6598,-2240⟩) (.leaf ⟨4142,-1611,-2170,6654,-2252⟩) (.leaf ⟨4148,-1604,-2212,6575,-2227⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001313 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4160,-1661,-2266,6564,-2239⟩) (.leaf ⟨4165,-1654,-2310,6481,-2210⟩) (.leaf ⟨4158,-1640,-2262,6539,-2226⟩) (.leaf ⟨4163,-1632,-2306,6454,-2198⟩)) (.branch (.leaf ⟨4170,-1645,-2354,6392,-2180⟩) (.leaf ⟨4175,-1637,-2399,6298,-2149⟩) (.leaf ⟨4168,-1623,-2350,6364,-2168⟩) (.leaf ⟨4173,-1614,-2394,6267,-2139⟩)) (.branch (.leaf ⟨4155,-1618,-2259,6516,-2213⟩) (.leaf ⟨4160,-1610,-2302,6429,-2186⟩) (.leaf ⟨4153,-1597,-2255,6491,-2201⟩) (.leaf ⟨4158,-1588,-2298,6402,-2175⟩)) (.branch (.leaf ⟨4165,-1601,-2345,6337,-2158⟩) (.leaf ⟨4170,-1542,-2406,6238,-2129⟩) (.leaf ⟨4163,-1580,-2341,6307,-2148⟩) (.leaf ⟨4168,-1570,-2384,6205,-2121⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001320 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4088,-1634,-1767,7161,-2449⟩) (.leaf ⟨4093,-1632,-1805,7126,-2430⟩) (.leaf ⟨4086,-1615,-1766,7147,-2428⟩) (.leaf ⟨4091,-1613,-1804,7113,-2409⟩)) (.branch (.leaf ⟨4099,-1629,-1844,7088,-2412⟩) (.leaf ⟨4104,-1626,-1883,7046,-2392⟩) (.leaf ⟨4096,-1610,-1842,7075,-2391⟩) (.leaf ⟨4101,-1607,-1881,7033,-2372⟩)) (.branch (.leaf ⟨4083,-1596,-1764,7133,-2409⟩) (.leaf ⟨4088,-1594,-1802,7100,-2389⟩) (.leaf ⟨4080,-1578,-1763,7117,-2393⟩) (.leaf ⟨4086,-1575,-1801,7086,-2371⟩)) (.branch (.leaf ⟨4094,-1591,-1841,7061,-2372⟩) (.leaf ⟨4099,-1587,-1879,7019,-2354⟩) (.leaf ⟨4091,-1572,-1839,7048,-2353⟩) (.leaf ⟨4096,-1568,-1877,7006,-2335⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001321 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4109,-1623,-1922,7000,-2372⟩) (.leaf ⟨4114,-1619,-1962,6951,-2351⟩) (.leaf ⟨4106,-1603,-1920,6986,-2353⟩) (.leaf ⟨4112,-1599,-1960,6936,-2334⟩)) (.branch (.leaf ⟨4119,-1614,-2003,6897,-2330⟩) (.leaf ⟨4125,-1609,-2043,6837,-2308⟩) (.leaf ⟨4117,-1594,-2000,6881,-2313⟩) (.leaf ⟨4122,-1589,-2040,6821,-2292⟩)) (.branch (.leaf ⟨4104,-1583,-1918,6972,-2335⟩) (.leaf ⟨4109,-1579,-1958,6921,-2316⟩) (.leaf ⟨4101,-1564,-1916,6959,-2318⟩) (.leaf ⟨4107,-1559,-1956,6907,-2300⟩)) (.branch (.leaf ⟨4114,-1574,-1997,6866,-2297⟩) (.leaf ⟨4119,-1568,-2037,6806,-2277⟩) (.leaf ⟨4112,-1554,-1995,6850,-2281⟩) (.leaf ⟨4117,-1548,-2034,6789,-2263⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001322 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4078,-1559,-1762,7099,-2381⟩) (.leaf ⟨4083,-1556,-1799,7071,-2355⟩) (.leaf ⟨4075,-1540,-1761,7079,-2374⟩) (.leaf ⟨4081,-1537,-1798,7055,-2342⟩)) (.branch (.leaf ⟨4088,-1553,-1837,7035,-2335⟩) (.leaf ⟨4094,-1549,-1876,6992,-2318⟩) (.leaf ⟨4086,-1534,-1836,7021,-2320⟩) (.leaf ⟨4091,-1530,-1873,6980,-2302⟩)) (.branch (.leaf ⟨4073,-1522,-1759,7056,-2371⟩) (.leaf ⟨4078,-1519,-1796,7037,-2333⟩) (.leaf ⟨4070,-1503,-1758,7032,-2372⟩) (.leaf ⟨4075,-1500,-1795,7017,-2327⟩)) (.branch (.leaf ⟨4083,-1515,-1834,7006,-2306⟩) (.leaf ⟨4088,-1511,-1871,6966,-2286⟩) (.leaf ⟨4081,-1496,-1832,6990,-2295⟩) (.leaf ⟨4086,-1492,-1869,6952,-2273⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001323 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4099,-1544,-1914,6945,-2301⟩) (.leaf ⟨4104,-1540,-1953,6893,-2284⟩) (.leaf ⟨4096,-1525,-1912,6932,-2285⟩) (.leaf ⟨4101,-1520,-1950,6880,-2269⟩)) (.branch (.leaf ⟨4109,-1534,-1992,6836,-2266⟩) (.leaf ⟨4114,-1528,-2031,6774,-2249⟩) (.leaf ⟨4107,-1515,-1989,6821,-2252⟩) (.leaf ⟨4112,-1509,-2028,6757,-2236⟩)) (.branch (.leaf ⟨4094,-1506,-1909,6919,-2270⟩) (.leaf ⟨4099,-1501,-1947,6866,-2254⟩) (.leaf ⟨4091,-1487,-1907,6906,-2256⟩) (.leaf ⟨4096,-1482,-1945,6853,-2241⟩)) (.branch (.leaf ⟨4104,-1495,-1986,6807,-2239⟩) (.leaf ⟨4109,-1489,-2025,6742,-2223⟩) (.leaf ⟨4102,-1476,-1983,6792,-2226⟩) (.leaf ⟨4107,-1470,-2022,6726,-2211⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001330 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4130,-1603,-2084,6774,-2286⟩) (.leaf ⟨4135,-1597,-2125,6706,-2263⟩) (.leaf ⟨4127,-1583,-2081,6757,-2271⟩) (.leaf ⟨4132,-1576,-2122,6688,-2249⟩)) (.branch (.leaf ⟨4140,-1590,-2167,6632,-2239⟩) (.leaf ⟨4145,-1583,-2208,6553,-2215⟩) (.leaf ⟨4138,-1570,-2163,6611,-2226⟩) (.leaf ⟨4143,-1562,-2205,6530,-2203⟩)) (.branch (.leaf ⟨4125,-1562,-2078,6739,-2257⟩) (.leaf ⟨4130,-1556,-2118,6668,-2236⟩) (.leaf ⟨4122,-1542,-2074,6722,-2243⟩) (.leaf ⟨4127,-1536,-2115,6650,-2223⟩)) (.branch (.leaf ⟨4135,-1549,-2159,6591,-2214⟩) (.leaf ⟨4140,-1541,-2201,6508,-2192⟩) (.leaf ⟨4133,-1528,-2156,6570,-2203⟩) (.leaf ⟨4138,-1521,-2197,6484,-2182⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001331 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4150,-1575,-2251,6468,-2190⟩) (.leaf ⟨4155,-1567,-2293,6377,-2165⟩) (.leaf ⟨4148,-1554,-2247,6443,-2180⟩) (.leaf ⟨4153,-1546,-2289,6349,-2156⟩)) (.branch (.leaf ⟨4160,-1506,-2357,6279,-2139⟩) (.leaf ⟨4165,-1472,-2408,6174,-2113⟩) (.leaf ⟨4158,-1536,-2332,6248,-2131⟩) (.leaf ⟨4163,-1527,-2375,6140,-2105⟩)) (.branch (.leaf ⟨4145,-1533,-2242,6419,-2170⟩) (.leaf ⟨4150,-1468,-2310,6322,-2147⟩) (.leaf ⟨4143,-1512,-2238,6392,-2161⟩) (.leaf ⟨4148,-1503,-2280,6293,-2139⟩)) (.branch (.leaf ⟨4155,-1433,-2363,6218,-2123⟩) (.leaf ⟨4160,-1390,-2420,6107,-2099⟩) (.leaf ⟨4153,-1494,-2322,6186,-2117⟩) (.leaf ⟨4158,-1342,-2430,6071,-2093⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001332 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4120,-1522,-2071,6704,-2231⟩) (.leaf ⟨4125,-1515,-2111,6630,-2212⟩) (.leaf ⟨4117,-1502,-2068,6688,-2218⟩) (.leaf ⟨4122,-1495,-2108,6612,-2201⟩)) (.branch (.leaf ⟨4130,-1508,-2152,6550,-2193⟩) (.leaf ⟨4135,-1500,-2193,6462,-2173⟩) (.leaf ⟨4128,-1488,-2148,6528,-2183⟩) (.leaf ⟨4133,-1480,-2189,6438,-2164⟩)) (.branch (.leaf ⟨4115,-1482,-2064,6670,-2207⟩) (.leaf ⟨4120,-1475,-2104,6592,-2191⟩) (.leaf ⟨4112,-1463,-2061,6654,-2196⟩) (.leaf ⟨4118,-1455,-2100,6573,-2181⟩)) (.branch (.leaf ⟨4125,-1468,-2144,6507,-2174⟩) (.leaf ⟨4130,-1459,-2184,6415,-2156⟩) (.leaf ⟨4123,-1448,-2140,6485,-2166⟩) (.leaf ⟨4128,-1439,-2180,6390,-2149⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001333 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4140,-1429,-2267,6367,-2153⟩) (.leaf ⟨4146,-1482,-2275,6263,-2132⟩) (.leaf ⟨4138,-1471,-2229,6340,-2145⟩) (.leaf ⟨4143,-1462,-2271,6234,-2126⟩)) (.branch (.leaf ⟨4151,-1473,-2317,6152,-2111⟩) (.leaf ⟨4156,-1463,-2359,6034,-2088⟩) (.leaf ⟨4148,-1293,-2397,6120,-2105⟩) (.leaf ⟨4153,-1233,-2465,5998,-2084⟩)) (.branch (.leaf ⟨4136,-1450,-2225,6312,-2139⟩) (.leaf ⟨4141,-1441,-2266,6203,-2120⟩) (.leaf ⟨4133,-1430,-2220,6286,-2133⟩) (.leaf ⟨4139,-1421,-2261,6170,-2116⟩)) (.branch (.leaf ⟨4146,-1431,-2307,6085,-2101⟩) (.leaf ⟨4151,-1169,-2490,5958,-2081⟩) (.leaf ⟨4144,-1411,-2302,6048,-2097⟩) (.leaf ⟨4149,-1400,-2343,5916,-2078⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003100 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4068,-1485,-1756,7006,-2374⟩) (.leaf ⟨4073,-1482,-1792,6994,-2326⟩) (.leaf ⟨4065,-1467,-1755,6980,-2377⟩) (.leaf ⟨4070,-1463,-1791,6970,-2327⟩)) (.branch (.leaf ⟨4078,-1478,-1829,6972,-2288⟩) (.leaf ⟨4083,-1473,-1867,6938,-2261⟩) (.leaf ⟨4076,-1459,-1827,6952,-2284⟩) (.leaf ⟨4081,-1454,-1864,6922,-2253⟩)) (.branch (.leaf ⟨4062,-1449,-1753,6955,-2380⟩) (.leaf ⟨4068,-1445,-1789,6945,-2329⟩) (.leaf ⟨4060,-1431,-1751,6929,-2384⟩) (.leaf ⟨4065,-1427,-1786,6920,-2333⟩)) (.branch (.leaf ⟨4073,-1441,-1825,6930,-2282⟩) (.leaf ⟨4078,-1436,-1862,6904,-2246⟩) (.leaf ⟨4070,-1423,-1823,6907,-2284⟩) (.leaf ⟨4076,-1418,-1859,6885,-2243⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003101 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4089,-1468,-1904,6892,-2243⟩) (.leaf ⟨4094,-1463,-1942,6839,-2228⟩) (.leaf ⟨4086,-1449,-1901,6879,-2232⟩) (.leaf ⟨4091,-1444,-1939,6826,-2216⟩)) (.branch (.leaf ⟨4099,-1457,-1980,6779,-2214⟩) (.leaf ⟨4105,-1450,-2019,6710,-2201⟩) (.leaf ⟨4097,-1438,-1977,6764,-2203⟩) (.leaf ⟨4102,-1431,-2015,6696,-2190⟩)) (.branch (.leaf ⟨4084,-1431,-1899,6864,-2222⟩) (.leaf ⟨4089,-1425,-1936,6812,-2206⟩) (.leaf ⟨4081,-1412,-1896,6848,-2215⟩) (.leaf ⟨4086,-1406,-1933,6798,-2196⟩)) (.branch (.leaf ⟨4094,-1419,-1974,6750,-2192⟩) (.leaf ⟨4100,-1412,-2012,6680,-2181⟩) (.leaf ⟨4092,-1400,-1970,6736,-2183⟩) (.leaf ⟨4097,-1393,-2008,6665,-2172⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003102 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4057,-1413,-1749,6903,-2388⟩) (.leaf ⟨4063,-1409,-1784,6894,-2337⟩) (.leaf ⟨4055,-1396,-1747,6877,-2392⟩) (.leaf ⟨4060,-1391,-1782,6868,-2341⟩)) (.branch (.leaf ⟨4068,-1405,-1820,6882,-2287⟩) (.leaf ⟨4073,-1399,-1856,6864,-2242⟩) (.leaf ⟨4065,-1387,-1818,6858,-2290⟩) (.leaf ⟨4071,-1381,-1854,6841,-2244⟩)) (.branch (.leaf ⟨4052,-1378,-1744,6852,-2396⟩) (.leaf ⟨4058,-1374,-1780,6843,-2346⟩) (.leaf ⟨4050,-1361,-1742,6827,-2401⟩) (.leaf ⟨4055,-1356,-1777,6818,-2350⟩)) (.branch (.leaf ⟨4063,-1369,-1815,6832,-2295⟩) (.leaf ⟨4068,-1363,-1851,6818,-2247⟩) (.leaf ⟨4060,-1351,-1812,6807,-2300⟩) (.leaf ⟨4066,-1345,-1848,6793,-2251⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003103 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4079,-1394,-1893,6831,-2210⟩) (.leaf ⟨4084,-1388,-1930,6783,-2189⟩) (.leaf ⟨4076,-1375,-1890,6813,-2207⟩) (.leaf ⟨4081,-1369,-1927,6767,-2183⟩)) (.branch (.leaf ⟨4089,-1381,-1967,6721,-2175⟩) (.leaf ⟨4095,-1374,-2004,6648,-2165⟩) (.leaf ⟨4087,-1362,-1963,6705,-2169⟩) (.leaf ⟨4092,-1355,-2001,6632,-2158⟩)) (.branch (.leaf ⟨4074,-1357,-1887,6792,-2207⟩) (.leaf ⟨4079,-1351,-1923,6749,-2180⟩) (.leaf ⟨4071,-1339,-1884,6770,-2208⟩) (.leaf ⟨4077,-1333,-1920,6730,-2178⟩)) (.branch (.leaf ⟨4084,-1344,-1960,6689,-2163⟩) (.leaf ⟨4090,-1337,-1997,6614,-2153⟩) (.leaf ⟨4082,-1326,-1956,6670,-2160⟩) (.leaf ⟨4087,-1318,-1993,6595,-2149⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003110 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4110,-1443,-2057,6636,-2187⟩) (.leaf ⟨4115,-1436,-2096,6554,-2172⟩) (.leaf ⟨4107,-1424,-2054,6619,-2177⟩) (.leaf ⟨4113,-1416,-2093,6534,-2164⟩)) (.branch (.leaf ⟨4120,-1428,-2136,6464,-2158⟩) (.leaf ⟨4126,-1419,-2176,6364,-2143⟩) (.leaf ⟨4118,-1408,-2132,6441,-2151⟩) (.leaf ⟨4123,-1399,-2171,6339,-2137⟩)) (.branch (.leaf ⟨4105,-1404,-2050,6601,-2169⟩) (.leaf ⟨4110,-1397,-2089,6515,-2157⟩) (.leaf ⟨4102,-1385,-2046,6585,-2161⟩) (.leaf ⟨4108,-1377,-2084,6494,-2151⟩)) (.branch (.leaf ⟨4116,-1388,-2127,6417,-2145⟩) (.leaf ⟨4121,-1379,-2167,6312,-2133⟩) (.leaf ⟨4113,-1369,-2123,6395,-2140⟩) (.leaf ⟨4119,-1360,-2162,6283,-2129⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003111 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4131,-1410,-2216,6256,-2128⟩) (.leaf ⟨4136,-1400,-2256,6139,-2111⟩) (.leaf ⟨4129,-1390,-2211,6225,-2123⟩) (.leaf ⟨4134,-1380,-2251,6104,-2108⟩)) (.branch (.leaf ⟨4142,-1390,-2297,6009,-2095⟩) (.leaf ⟨4147,-1379,-2338,5873,-2077⟩) (.leaf ⟨4139,-1370,-2291,5972,-2092⟩) (.leaf ⟨4145,-1359,-2332,5827,-2076⟩)) (.branch (.leaf ⟨4126,-1370,-2206,6196,-2120⟩) (.leaf ⟨4132,-1360,-2246,6067,-2106⟩) (.leaf ⟨4124,-1350,-2201,6163,-2117⟩) (.leaf ⟨4129,-1340,-2241,6031,-2104⟩)) (.branch (.leaf ⟨4137,-1350,-2286,5930,-2091⟩) (.leaf ⟨4142,-1338,-2327,5783,-2075⟩) (.leaf ⟨4134,-1329,-2281,5889,-2090⟩) (.leaf ⟨4140,-1318,-2321,5732,-2076⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003112 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4100,-1366,-2042,6566,-2155⟩) (.leaf ⟨4105,-1358,-2080,6474,-2145⟩) (.leaf ⟨4098,-1347,-2038,6546,-2149⟩) (.leaf ⟨4103,-1339,-2076,6451,-2141⟩)) (.branch (.leaf ⟨4111,-1350,-2119,6369,-2136⟩) (.leaf ⟨4116,-1340,-2157,6255,-2126⟩) (.leaf ⟨4108,-1330,-2114,6345,-2132⟩) (.leaf ⟨4114,-1321,-2153,6224,-2124⟩)) (.branch (.leaf ⟨4095,-1329,-2034,6527,-2145⟩) (.leaf ⟨4101,-1320,-2072,6427,-2138⟩) (.leaf ⟨4093,-1310,-2030,6505,-2142⟩) (.leaf ⟨4098,-1301,-2067,6403,-2135⟩)) (.branch (.leaf ⟨4106,-1311,-2110,6316,-2130⟩) (.leaf ⟨4111,-1302,-2148,6193,-2122⟩) (.leaf ⟨4104,-1292,-2105,6285,-2129⟩) (.leaf ⟨4109,-1283,-2143,6156,-2122⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003113 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4121,-1331,-2196,6130,-2115⟩) (.leaf ⟨4127,-1320,-2236,5990,-2104⟩) (.leaf ⟨4119,-1311,-2191,6093,-2114⟩) (.leaf ⟨4124,-1301,-2230,5951,-2103⟩)) (.branch (.leaf ⟨4132,-1310,-2275,5842,-2091⟩) (.leaf ⟨4137,-1298,-2315,5684,-2077⟩) (.leaf ⟨4130,-1290,-2270,5793,-2092⟩) (.leaf ⟨4135,-1278,-2309,5627,-2079⟩)) (.branch (.leaf ⟨4117,-1292,-2186,6053,-2114⟩) (.leaf ⟨4122,-1281,-2225,5905,-2105⟩) (.leaf ⟨4114,-1273,-2181,6014,-2115⟩) (.leaf ⟨4120,-1262,-2219,5855,-2107⟩)) (.branch (.leaf ⟨4127,-1270,-2264,5744,-2094⟩) (.leaf ⟨4133,-1258,-2303,5568,-2082⟩) (.leaf ⟨4125,-1251,-2258,5687,-2097⟩) (.leaf ⟨4130,-1239,-2297,5509,-2086⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003120 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4047,-1343,-1740,6802,-2405⟩) (.leaf ⟨4052,-1339,-1775,6792,-2355⟩) (.leaf ⟨4045,-1326,-1738,6777,-2410⟩) (.leaf ⟨4050,-1321,-1772,6767,-2360⟩)) (.branch (.leaf ⟨4058,-1333,-1810,6782,-2305⟩) (.leaf ⟨4063,-1328,-1845,6768,-2255⟩) (.leaf ⟨4055,-1316,-1807,6757,-2310⟩) (.leaf ⟨4061,-1310,-1842,6743,-2261⟩)) (.branch (.leaf ⟨4042,-1309,-1735,6752,-2414⟩) (.leaf ⟨4047,-1304,-1769,6743,-2365⟩) (.leaf ⟨4039,-1292,-1733,6728,-2419⟩) (.leaf ⟨4045,-1287,-1767,6718,-2370⟩)) (.branch (.leaf ⟨4053,-1298,-1804,6732,-2316⟩) (.leaf ⟨4058,-1292,-1839,6718,-2267⟩) (.leaf ⟨4050,-1281,-1801,6706,-2321⟩) (.leaf ⟨4056,-1275,-1836,6691,-2273⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003121 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4069,-1321,-1881,6747,-2211⟩) (.leaf ⟨4074,-1315,-1916,6709,-2179⟩) (.leaf ⟨4066,-1303,-1877,6722,-2216⟩) (.leaf ⟨4072,-1297,-1913,6685,-2182⟩)) (.branch (.leaf ⟨4079,-1307,-1953,6651,-2159⟩) (.leaf ⟨4085,-1300,-1989,6574,-2148⟩) (.leaf ⟨4077,-1289,-1949,6628,-2160⟩) (.leaf ⟨4082,-1281,-1985,6551,-2147⟩)) (.branch (.leaf ⟨4064,-1286,-1874,6696,-2222⟩) (.leaf ⟨4069,-1279,-1909,6659,-2186⟩) (.leaf ⟨4061,-1268,-1870,6669,-2228⟩) (.leaf ⟨4067,-1261,-1906,6631,-2193⟩)) (.branch (.leaf ⟨4075,-1271,-1945,6602,-2163⟩) (.leaf ⟨4080,-1263,-1981,6524,-2149⟩) (.leaf ⟨4072,-1253,-1941,6574,-2168⟩) (.leaf ⟨4078,-1245,-1977,6493,-2153⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003122 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4037,-1275,-1730,6704,-2424⟩) (.leaf ⟨4042,-1270,-1764,6693,-2376⟩) (.leaf ⟨4034,-1259,-1728,6680,-2429⟩) (.leaf ⟨4040,-1253,-1761,6667,-2381⟩)) (.branch (.leaf ⟨4048,-1264,-1798,6680,-2327⟩) (.leaf ⟨4053,-1258,-1832,6664,-2280⟩) (.leaf ⟨4045,-1247,-1795,6654,-2333⟩) (.leaf ⟨4051,-1240,-1829,6636,-2287⟩)) (.branch (.outside) (.leaf ⟨4037,-1236,-1758,6641,-2387⟩) (.outside) (.leaf ⟨4035,-1220,-1755,6615,-2392⟩)) (.branch (.leaf ⟨4043,-1230,-1792,6626,-2340⟩) (.leaf ⟨4048,-1223,-1826,6607,-2293⟩) (.leaf ⟨4041,-1213,-1788,6599,-2345⟩) (.leaf ⟨4046,-1206,-1822,6577,-2300⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003123 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4059,-1251,-1867,6640,-2236⟩) (.leaf ⟨4064,-1243,-1902,6602,-2199⟩) (.leaf ⟨4056,-1233,-1863,6610,-2243⟩) (.leaf ⟨4062,-1226,-1898,6569,-2208⟩)) (.branch (.leaf ⟨4070,-1236,-1937,6542,-2174⟩) (.leaf ⟨4075,-1227,-1973,6461,-2158⟩) (.leaf ⟨4067,-1218,-1933,6508,-2181⟩) (.leaf ⟨4073,-1210,-1968,6422,-2166⟩)) (.branch (.leaf ⟨4054,-1216,-1860,6579,-2251⟩) (.leaf ⟨4060,-1209,-1894,6534,-2216⟩) (.leaf ⟨4052,-1199,-1856,6545,-2259⟩) (.leaf ⟨4057,-1191,-1890,6497,-2224⟩)) (.branch (.leaf ⟨4065,-1201,-1929,6469,-2190⟩) (.leaf ⟨4070,-1192,-1964,6380,-2173⟩) (.leaf ⟨4063,-1183,-1925,6426,-2199⟩) (.leaf ⟨4068,-1175,-1960,6331,-2183⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003130 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4090,-1291,-2026,6483,-2140⟩) (.leaf ⟨4096,-1283,-2063,6375,-2134⟩) (.leaf ⟨4088,-1273,-2022,6456,-2140⟩) (.leaf ⟨4093,-1264,-2058,6346,-2134⟩)) (.branch (.leaf ⟨4101,-1273,-2100,6255,-2129⟩) (.leaf ⟨4107,-1264,-2138,6117,-2123⟩) (.leaf ⟨4099,-1255,-2095,6218,-2130⟩) (.leaf ⟨4104,-1245,-2133,6077,-2125⟩)) (.branch (.leaf ⟨4086,-1255,-2017,6426,-2142⟩) (.leaf ⟨4091,-1246,-2054,6311,-2137⟩) (.leaf ⟨4083,-1237,-2013,6394,-2145⟩) (.leaf ⟨4089,-1228,-2049,6272,-2140⟩)) (.branch (.leaf ⟨4096,-1236,-2091,6180,-2132⟩) (.leaf ⟨4102,-1226,-2128,6029,-2129⟩) (.leaf ⟨4094,-1218,-2086,6135,-2137⟩) (.leaf ⟨4100,-1208,-2123,5976,-2134⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003131 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4112,-1253,-2176,5968,-2117⟩) (.leaf ⟨4117,-1243,-2214,5806,-2109⟩) (.leaf ⟨4110,-1234,-2170,5917,-2120⟩) (.leaf ⟨4115,-1224,-2208,5748,-2113⟩)) (.branch (.leaf ⟨4123,-1231,-2252,5627,-2101⟩) (.leaf ⟨4127,-251,-3047,5447,-2090⟩) (.leaf ⟨4120,-1212,-2247,5567,-2105⟩) (.leaf ⟨4123,-149,-3110,5387,-2095⟩)) (.branch (.leaf ⟨4107,-1216,-2165,5867,-2124⟩) (.leaf ⟨4113,-1205,-2203,5686,-2118⟩) (.leaf ⟨4105,-1197,-2160,5806,-2129⟩) (.leaf ⟨4110,-1186,-2197,5623,-2124⟩)) (.branch (.leaf ⟨4116,-163,-3076,5509,-2110⟩) (.leaf ⟨4119,-48,-3170,5324,-2100⟩) (.leaf ⟨4113,-65,-3134,5440,-2116⟩) (.leaf ⟨4117,49,-3225,5244,-2107⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003132 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4081,-1219,-2008,6355,-2150⟩) (.leaf ⟨4086,-1209,-2044,6231,-2145⟩) (.leaf ⟨4078,-1201,-2004,6314,-2156⟩) (.leaf ⟨4084,-1191,-2040,6180,-2152⟩)) (.branch (.leaf ⟨4092,-1200,-2081,6083,-2142⟩) (.leaf ⟨4097,-1189,-2117,5922,-2139⟩) (.leaf ⟨4089,-1181,-2076,6030,-2148⟩) (.leaf ⟨4095,-1171,-2112,5857,-2146⟩)) (.branch (.leaf ⟨4076,-1183,-1999,6264,-2164⟩) (.leaf ⟨4081,-1173,-2035,6128,-2159⟩) (.leaf ⟨4074,-1165,-1995,6208,-2173⟩) (.leaf ⟨4079,-1156,-2030,6065,-2168⟩)) (.branch (.leaf ⟨4087,-1163,-2071,5966,-2156⟩) (.leaf ⟨4092,-1153,-2107,5791,-2153⟩) (.leaf ⟨4085,-1146,-2065,5895,-2165⟩) (.leaf ⟨4089,-28,-3072,5718,-2161⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003133 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4103,-1178,-2154,5740,-2136⟩) (.leaf ⟨4106,-82,-3097,5561,-2129⟩) (.leaf ⟨4099,-99,-3061,5679,-2142⟩) (.leaf ⟨4103,10,-3149,5489,-2137⟩)) (.branch (.leaf ⟨4110,29,-3187,5367,-2123⟩) (.leaf ⟨4116,143,-3275,5153,-2116⟩) (.leaf ⟨4109,120,-3236,5276,-2132⟩) (.leaf ⟨4114,233,-3319,5063,-2124⟩)) (.branch (.leaf ⟨4096,-9,-3111,5606,-2149⟩) (.leaf ⟨4101,98,-3196,5404,-2145⟩) (.leaf ⟨4094,76,-3156,5521,-2159⟩) (.leaf ⟨4100,182,-3236,5306,-2156⟩)) (.branch (.leaf ⟨4107,207,-3278,5186,-2141⟩) (.leaf ⟨4112,318,-3357,4969,-2134⟩) (.leaf ⟨4105,290,-3315,5090,-2151⟩) (.leaf ⟨4110,398,-3389,4870,-2144⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003300 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4038,-1196,-1785,6571,-2351⟩) (.leaf ⟨4044,-1190,-1819,6546,-2307⟩) (.leaf ⟨4036,-1180,-1782,6542,-2357⟩) (.leaf ⟨4041,-1173,-1815,6515,-2314⟩)) (.outside) (.branch (.leaf ⟨4033,-1163,-1778,6510,-2363⟩) (.leaf ⟨4039,-1156,-1811,6480,-2320⟩) (.outside) (.leaf ⟨4036,-1140,-1808,6443,-2326⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003301 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4049,-1182,-1852,6511,-2267⟩) (.leaf ⟨4055,-1174,-1886,6456,-2233⟩) (.leaf ⟨4047,-1165,-1848,6473,-2274⟩) (.leaf ⟨4052,-1157,-1882,6414,-2242⟩)) (.branch (.leaf ⟨4060,-1166,-1921,6381,-2208⟩) (.leaf ⟨4066,-1157,-1955,6276,-2193⟩) (.leaf ⟨4058,-1149,-1916,6329,-2218⟩) (.leaf ⟨4063,-1140,-1950,6220,-2202⟩)) (.branch (.leaf ⟨4044,-1149,-1845,6435,-2281⟩) (.leaf ⟨4050,-1140,-1878,6367,-2250⟩) (.leaf ⟨4042,-1132,-1841,6392,-2289⟩) (.leaf ⟨4047,-1124,-1874,6319,-2258⟩)) (.branch (.leaf ⟨4055,-1132,-1912,6276,-2227⟩) (.leaf ⟨4061,-1123,-1946,6154,-2212⟩) (.leaf ⟨4053,-1115,-1907,6215,-2237⟩) (.leaf ⟨4059,-1106,-1941,6082,-2223⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003302 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4034,-1123,-1804,6400,-2332⟩) (.outside) (.leaf ⟨4032,-1107,-1800,6350,-2337⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003303 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4039,-1115,-1837,6347,-2295⟩) (.leaf ⟨4045,-1107,-1870,6263,-2267⟩) (.leaf ⟨4037,-1099,-1832,6292,-2302⟩) (.leaf ⟨4043,-1091,-1865,6201,-2275⟩)) (.branch (.leaf ⟨4051,-1098,-1903,6149,-2246⟩) (.leaf ⟨4056,-1089,-1936,6011,-2232⟩) (.leaf ⟨4048,-1082,-1898,6083,-2255⟩) (.leaf ⟨4054,-1072,-1932,5930,-2243⟩)) (.branch (.leaf ⟨4035,-1083,-1828,6230,-2309⟩) (.leaf ⟨4040,-1074,-1861,6138,-2282⟩) (.leaf ⟨4032,-1067,-1824,6164,-2315⟩) (.leaf ⟨4038,-1058,-1856,6062,-2290⟩)) (.branch (.leaf ⟨4046,-1065,-1894,6007,-2264⟩) (.leaf ⟨4051,-1055,-1927,5851,-2252⟩) (.leaf ⟨4043,-1049,-1889,5931,-2273⟩) (.leaf ⟨4049,-1039,-1922,5761,-2263⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003310 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4071,-1148,-1990,6150,-2182⟩) (.leaf ⟨4077,-1138,-2025,5994,-2178⟩) (.leaf ⟨4069,-1130,-1985,6081,-2193⟩) (.leaf ⟨4074,-1121,-2020,5922,-2187⟩)) (.branch (.leaf ⟨4082,-1128,-2060,5822,-2174⟩) (.leaf ⟨4087,54,-3115,5633,-2171⟩) (.leaf ⟨4079,33,-3074,5744,-2184⟩) (.leaf ⟨4085,-1099,-2090,5541,-2182⟩)) (.branch (.leaf ⟨4066,-1113,-1980,6011,-2203⟩) (.leaf ⟨4072,-1103,-2015,5838,-2198⟩) (.leaf ⟨4064,-1096,-1975,5929,-2214⟩) (.leaf ⟨4070,-1086,-2009,5748,-2209⟩)) (.branch (.leaf ⟨4077,-1093,-2049,5652,-2195⟩) (.leaf ⟨4083,-1082,-2084,5443,-2193⟩) (.leaf ⟨4075,-1075,-2044,5555,-2206⟩) (.leaf ⟨4081,-1064,-2079,5340,-2205⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003311 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4092,158,-3194,5430,-2169⟩) (.leaf ⟨4098,262,-3271,5210,-2166⟩) (.leaf ⟨4090,234,-3227,5333,-2180⟩) (.leaf ⟨4096,-1076,-2161,5108,-2177⟩)) (.branch (.leaf ⟨4103,368,-3345,4990,-2161⟩) (.leaf ⟨4108,474,-3416,4768,-2156⟩) (.leaf ⟨4100,441,-3370,4894,-2172⟩) (.leaf ⟨4105,545,-3437,4672,-2167⟩)) (.branch (.leaf ⟨4088,-1070,-2120,5230,-2191⟩) (.leaf ⟨4093,408,-3323,5010,-2188⟩) (.leaf ⟨4086,-1052,-2114,5123,-2203⟩) (.leaf ⟨4090,474,-3341,4909,-2201⟩)) (.branch (.leaf ⟨4098,509,-3389,4787,-2185⟩) (.leaf ⟨4102,611,-3452,4573,-2180⟩) (.leaf ⟨4095,573,-3403,4686,-2197⟩) (.leaf ⟨4099,673,-3462,4473,-2193⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003312 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4062,-1079,-1970,5843,-2225⟩) (.leaf ⟨4067,-1069,-2004,5660,-2220⟩) (.leaf ⟨4059,-1062,-1965,5759,-2235⟩) (.leaf ⟨4065,-1052,-1999,5560,-2232⟩)) (.branch (.leaf ⟨4073,-1058,-2038,5452,-2219⟩) (.leaf ⟨4078,-1047,-2073,5241,-2217⟩) (.leaf ⟨4070,-1041,-2033,5355,-2230⟩) (.leaf ⟨4075,404,-3243,5139,-2229⟩)) (.branch (.leaf ⟨4057,-1045,-1960,5664,-2247⟩) (.leaf ⟨4062,-1035,-1994,5466,-2243⟩) (.leaf ⟨4055,-1029,-1955,5565,-2258⟩) (.leaf ⟨4060,-1018,-1988,5360,-2256⟩)) (.branch (.leaf ⟨4068,-1024,-2027,5246,-2243⟩) (.leaf ⟨4072,461,-3253,5036,-2242⟩) (.leaf ⟨4065,425,-3203,5145,-2256⟩) (.leaf ⟨4069,514,-3259,4932,-2256⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003313 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4083,438,-3292,5021,-2216⟩) (.leaf ⟨4087,535,-3353,4807,-2213⟩) (.leaf ⟨4080,498,-3304,4918,-2229⟩) (.leaf ⟨4084,592,-3361,4703,-2227⟩)) (.branch (.leaf ⟨4092,632,-3412,4585,-2211⟩) (.leaf ⟨4096,730,-3467,4374,-2207⟩) (.leaf ⟨4088,687,-3416,4491,-2224⟩) (.leaf ⟨4092,783,-3468,4282,-2221⟩)) (.branch (.leaf ⟨4077,553,-3310,4814,-2242⟩) (.leaf ⟨4081,645,-3364,4600,-2241⟩) (.leaf ⟨4073,604,-3313,4718,-2256⟩) (.leaf ⟨4077,695,-3364,4505,-2255⟩)) (.branch (.leaf ⟨4085,738,-3416,4389,-2239⟩) (.leaf ⟨4088,832,-3465,4192,-2236⟩) (.leaf ⟨4081,786,-3412,4297,-2254⟩) (.leaf ⟨4084,877,-3458,4103,-2252⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003330 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4052,-1012,-1950,5472,-2269⟩) (.leaf ⟨4057,390,-3153,5262,-2268⟩) (.leaf ⟨4050,-996,-1944,5368,-2282⟩) (.leaf ⟨4054,439,-3156,5164,-2281⟩)) (.branch (.leaf ⟨4062,476,-3208,5043,-2269⟩) (.leaf ⟨4066,564,-3261,4829,-2270⟩) (.leaf ⟨4058,524,-3209,4951,-2282⟩) (.leaf ⟨4062,610,-3258,4736,-2284⟩)) (.branch (.leaf ⟨4047,-980,-1939,5271,-2294⟩) (.leaf ⟨4051,485,-3157,5064,-2294⟩) (.leaf ⟨4043,447,-3105,5181,-2306⟩) (.leaf ⟨4047,528,-3153,4975,-2307⟩)) (.branch (.leaf ⟨4055,568,-3206,4850,-2296⟩) (.leaf ⟨4059,652,-3253,4635,-2299⟩) (.leaf ⟨4051,610,-3200,4760,-2310⟩) (.leaf ⟨4055,692,-3245,4545,-2314⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003331 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4070,652,-3311,4615,-2271⟩) (.leaf ⟨4073,740,-3359,4412,-2270⟩) (.leaf ⟨4066,696,-3306,4522,-2285⟩) (.leaf ⟨4070,782,-3351,4313,-2287⟩)) (.branch (.leaf ⟨4077,829,-3405,4207,-2270⟩) (.leaf ⟨4081,919,-3448,4009,-2269⟩) (.leaf ⟨4073,869,-3394,4119,-2286⟩) (.leaf ⟨4076,957,-3435,3932,-2285⟩)) (.branch (.leaf ⟨4062,736,-3298,4431,-2301⟩) (.leaf ⟨4066,821,-3341,4224,-2303⟩) (.leaf ⟨4058,774,-3287,4342,-2317⟩) (.leaf ⟨4062,857,-3327,4138,-2319⟩)) (.branch (.leaf ⟨4069,907,-3381,4033,-2303⟩) (.leaf ⟨4072,992,-3419,3851,-2302⟩) (.leaf ⟨4065,941,-3365,3951,-2320⟩) (.leaf ⟨4068,1025,-3401,3772,-2320⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003332 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4040,489,-3101,5080,-2320⟩) (.leaf ⟨4044,568,-3147,4875,-2322⟩) (.leaf ⟨4036,528,-3095,4987,-2334⟩) (.leaf ⟨4040,606,-3138,4786,-2336⟩)) (.branch (.leaf ⟨4047,648,-3191,4671,-2325⟩) (.leaf ⟨4051,728,-3233,4457,-2330⟩) (.leaf ⟨4043,684,-3180,4584,-2340⟩) (.leaf ⟨4047,762,-3220,4372,-2346⟩)) (.branch (.leaf ⟨4032,564,-3085,4891,-2348⟩) (.leaf ⟨4036,640,-3127,4696,-2351⟩) (.leaf ⟨4029,598,-3074,4784,-2365⟩) (.leaf ⟨4032,672,-3113,4606,-2367⟩)) (.branch (.leaf ⟨4039,717,-3166,4498,-2356⟩) (.leaf ⟨4043,794,-3204,4289,-2362⟩) (.leaf ⟨4035,748,-3151,4414,-2372⟩) (.leaf ⟨4039,823,-3186,4209,-2379⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003333 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4054,809,-3273,4257,-2333⟩) (.leaf ⟨4058,891,-3311,4055,-2337⟩) (.leaf ⟨4050,842,-3258,4174,-2350⟩) (.leaf ⟨4053,921,-3293,3983,-2354⟩)) (.branch (.leaf ⟨4061,972,-3347,3872,-2338⟩) (.leaf ⟨4064,1055,-3381,3698,-2339⟩) (.leaf ⟨4056,1002,-3327,3803,-2356⟩) (.leaf ⟨4060,1083,-3360,3626,-2358⟩)) (.branch (.leaf ⟨4046,872,-3240,4094,-2367⟩) (.leaf ⟨4049,950,-3274,3907,-2372⟩) (.leaf ⟨4042,899,-3220,4017,-2385⟩) (.leaf ⟨4045,976,-3252,3834,-2390⟩)) (.branch (.leaf ⟨4052,1029,-3306,3730,-2375⟩) (.leaf ⟨4055,1108,-3336,3564,-2376⟩) (.leaf ⟨4048,1054,-3283,3661,-2394⟩) (.leaf ⟨4051,1132,-3312,3500,-2396⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010020 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4210,-1908,-2495,6551,-2288⟩) (.leaf ⟨4214,-1900,-2544,6472,-2244⟩) (.leaf ⟨4207,-1884,-2491,6524,-2270⟩) (.leaf ⟨4212,-1876,-2540,6442,-2226⟩)) (.branch (.leaf ⟨4219,-1892,-2593,6388,-2199⟩) (.leaf ⟨4224,-1883,-2643,6300,-2153⟩) (.leaf ⟨4217,-1867,-2589,6356,-2182⟩) (.leaf ⟨4221,-1824,-2638,6268,-2138⟩)) (.branch (.leaf ⟨4205,-1860,-2487,6496,-2252⟩) (.leaf ⟨4209,-1836,-2536,6414,-2210⟩) (.leaf ⟨4202,-1836,-2483,6469,-2235⟩) (.leaf ⟨4207,-1827,-2531,6384,-2193⟩)) (.branch (.leaf ⟨4214,-1818,-2585,6326,-2167⟩) (.leaf ⟨4219,-1833,-2633,6234,-2123⟩) (.leaf ⟨4212,-1818,-2580,6294,-2151⟩) (.leaf ⟨4217,-1809,-2628,6200,-2109⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010021 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4229,-1873,-2693,6208,-2108⟩) (.leaf ⟨4233,-1798,-2741,6114,-2062⟩) (.leaf ⟨4226,-1798,-2688,6174,-2093⟩) (.leaf ⟨4231,-1767,-2737,6076,-2048⟩)) (.branch (.leaf ⟨4238,-1763,-2791,6013,-2015⟩) (.leaf ⟨4242,-1724,-2841,5912,-1969⟩) (.leaf ⟨4235,-1731,-2787,5976,-2003⟩) (.leaf ⟨4239,-1690,-2837,5872,-1958⟩)) (.branch (.leaf ⟨4224,-1823,-2683,6138,-2079⟩) (.leaf ⟨4228,-1736,-2733,6040,-2036⟩) (.leaf ⟨4221,-1738,-2680,6103,-2067⟩) (.leaf ⟨4226,-1704,-2730,6000,-2023⟩)) (.branch (.leaf ⟨4233,-1698,-2783,5935,-1991⟩) (.leaf ⟨4237,-1655,-2833,5828,-1947⟩) (.leaf ⟨4230,-1664,-2780,5896,-1980⟩) (.leaf ⟨4235,-1620,-2830,5784,-1936⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010022 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4200,-1812,-2479,6440,-2218⟩) (.leaf ⟨4205,-1803,-2527,6353,-2178⟩) (.leaf ⟨4197,-1788,-2475,6412,-2203⟩) (.leaf ⟨4202,-1780,-2522,6323,-2164⟩)) (.branch (.leaf ⟨4209,-1763,-2577,6263,-2138⟩) (.leaf ⟨4214,-1737,-2626,6167,-2096⟩) (.leaf ⟨4207,-1770,-2570,6229,-2124⟩) (.leaf ⟨4212,-1760,-2618,6131,-2084⟩)) (.branch (.leaf ⟨4195,-1765,-2471,6382,-2188⟩) (.leaf ⟨4200,-1756,-2518,6291,-2150⟩) (.leaf ⟨4192,-1722,-2470,6354,-2175⟩) (.leaf ⟨4197,-1732,-2513,6261,-2138⟩)) (.branch (.leaf ⟨4205,-1746,-2565,6195,-2111⟩) (.leaf ⟨4209,-1676,-2619,6096,-2072⟩) (.leaf ⟨4202,-1675,-2567,6162,-2100⟩) (.leaf ⟨4207,-1712,-2608,6059,-2062⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010023 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4219,-1707,-2676,6066,-2054⟩) (.leaf ⟨4223,-1670,-2726,5963,-2013⟩) (.leaf ⟨4216,-1674,-2673,6030,-2043⟩) (.leaf ⟨4221,-1636,-2723,5922,-2002⟩)) (.branch (.leaf ⟨4228,-1629,-2777,5853,-1970⟩) (.leaf ⟨4232,-1583,-2827,5741,-1927⟩) (.leaf ⟨4225,-1593,-2774,5812,-1961⟩) (.leaf ⟨4230,-1544,-2825,5694,-1918⟩)) (.branch (.leaf ⟨4214,-1641,-2670,5990,-2033⟩) (.leaf ⟨4218,-1601,-2720,5882,-1993⟩) (.leaf ⟨4211,-1607,-2667,5953,-2023⟩) (.leaf ⟨4216,-1564,-2718,5839,-1984⟩)) (.branch (.leaf ⟨4223,-1555,-2772,5767,-1952⟩) (.leaf ⟨4227,-1504,-2824,5649,-1911⟩) (.leaf ⟨4220,-1516,-2771,5724,-1944⟩) (.leaf ⟨4225,-1462,-2824,5600,-1903⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4246,-1680,-2891,5806,-1923⟩) (.leaf ⟨4250,-1631,-2941,5696,-1876⟩) (.leaf ⟨4244,-1644,-2887,5761,-1911⟩) (.leaf ⟨4248,-1594,-2937,5649,-1866⟩)) (.branch (.leaf ⟨4255,-1579,-2991,5580,-1828⟩) (.leaf ⟨4259,-1522,-3041,5463,-1781⟩) (.leaf ⟨4252,-1540,-2988,5533,-1819⟩) (.leaf ⟨4256,-1481,-3038,5413,-1773⟩)) (.branch (.leaf ⟨4241,-1608,-2884,5717,-1902⟩) (.leaf ⟨4246,-1556,-2935,5600,-1856⟩) (.leaf ⟨4239,-1570,-2881,5670,-1892⟩) (.leaf ⟨4243,-1516,-2932,5553,-1848⟩)) (.branch (.leaf ⟨4250,-1500,-2985,5481,-1811⟩) (.leaf ⟨4254,-1439,-3037,5358,-1765⟩) (.leaf ⟨4247,-1458,-2984,5431,-1804⟩) (.leaf ⟨4251,-1396,-3036,5306,-1759⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4262,-1462,-3091,5346,-1735⟩) (.leaf ⟨4266,-1397,-3141,5222,-1687⟩) (.leaf ⟨4260,-1419,-3089,5290,-1727⟩) (.leaf ⟨4264,-1353,-3140,5163,-1680⟩)) (.branch (.leaf ⟨4270,-1330,-3191,5094,-1640⟩) (.leaf ⟨4274,-1258,-3240,4964,-1593⟩) (.leaf ⟨4268,-1283,-3190,5033,-1634⟩) (.leaf ⟨4271,-1210,-3240,4904,-1588⟩)) (.branch (.leaf ⟨4258,-1375,-3088,5232,-1719⟩) (.leaf ⟨4261,-1307,-3139,5106,-1674⟩) (.leaf ⟨4255,-1329,-3088,5177,-1714⟩) (.leaf ⟨4259,-1258,-3140,5044,-1669⟩)) (.branch (.leaf ⟨4265,-1235,-3190,4974,-1629⟩) (.leaf ⟨4269,-1159,-3241,4838,-1583⟩) (.leaf ⟨4263,-1184,-3192,4909,-1624⟩) (.leaf ⟨4266,-1105,-3244,4775,-1579⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4236,-1531,-2879,5625,-1884⟩) (.leaf ⟨4241,-1475,-2931,5501,-1840⟩) (.leaf ⟨4234,-1490,-2877,5575,-1876⟩) (.leaf ⟨4238,-1432,-2930,5452,-1833⟩)) (.branch (.leaf ⟨4245,-1415,-2983,5377,-1796⟩) (.leaf ⟨4249,-1350,-3036,5248,-1752⟩) (.leaf ⟨4242,-1369,-2983,5324,-1791⟩) (.leaf ⟨4246,-1302,-3037,5193,-1747⟩)) (.branch (.leaf ⟨4231,-1448,-2877,5527,-1869⟩) (.leaf ⟨4236,-1387,-2930,5397,-1827⟩) (.leaf ⟨4229,-1403,-2877,5475,-1863⟩) (.leaf ⟨4233,-1340,-2932,5345,-1822⟩)) (.branch (.leaf ⟨4240,-1321,-2984,5267,-1785⟩) (.leaf ⟨4244,-1251,-3039,5133,-1742⟩) (.leaf ⟨4237,-1271,-2987,5212,-1780⟩) (.leaf ⟨4241,-1198,-3043,5074,-1739⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4253,-1281,-3088,5116,-1708⟩) (.leaf ⟨4256,-1208,-3141,4985,-1665⟩) (.leaf ⟨4250,-1230,-3091,5058,-1704⟩) (.leaf ⟨4254,-1154,-3145,4920,-1660⟩)) (.branch (.leaf ⟨4260,-1131,-3195,4847,-1620⟩) (.leaf ⟨4264,-1049,-3248,4706,-1576⟩) (.leaf ⟨4258,-1074,-3199,4779,-1617⟩) (.leaf ⟨4261,-990,-3253,4640,-1574⟩)) (.branch (.leaf ⟨4248,-1177,-3094,4995,-1700⟩) (.leaf ⟨4251,-1098,-3150,4858,-1657⟩) (.leaf ⟨4245,-1120,-3100,4934,-1697⟩) (.leaf ⟨4249,-1038,-3157,4790,-1655⟩)) (.branch (.leaf ⟨4255,-1015,-3205,4714,-1614⟩) (.leaf ⟨4258,-927,-3261,4572,-1572⟩) (.leaf ⟨4252,-952,-3214,4648,-1613⟩) (.leaf ⟨4256,-861,-3271,4499,-1571⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010200 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4190,-1718,-2462,6323,-2162⟩) (.leaf ⟨4195,-1709,-2508,6227,-2126⟩) (.leaf ⟨4187,-1667,-2463,6294,-2150⟩) (.leaf ⟨4192,-1642,-2512,6196,-2114⟩)) (.branch (.leaf ⟨4200,-1699,-2555,6127,-2089⟩) (.leaf ⟨4204,-1610,-2614,6023,-2052⟩) (.leaf ⟨4197,-1612,-2562,6093,-2079⟩) (.leaf ⟨4202,-1576,-2612,5984,-2042⟩)) (.branch (.leaf ⟨4185,-1672,-2453,6262,-2138⟩) (.leaf ⟨4190,-1663,-2499,6161,-2104⟩) (.leaf ⟨4183,-1650,-2448,6229,-2127⟩) (.leaf ⟨4187,-1579,-2508,6129,-2094⟩)) (.branch (.leaf ⟨4195,-1652,-2545,6055,-2069⟩) (.leaf ⟨4199,-1539,-2611,5946,-2034⟩) (.leaf ⟨4192,-1543,-2559,6020,-2061⟩) (.leaf ⟨4197,-1500,-2612,5905,-2026⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010201 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4209,-1571,-2665,5912,-2014⟩) (.leaf ⟨4213,-1526,-2717,5798,-1976⟩) (.leaf ⟨4206,-1533,-2664,5872,-2006⟩) (.leaf ⟨4211,-1485,-2717,5752,-1968⟩)) (.branch (.leaf ⟨4218,-1474,-2770,5676,-1937⟩) (.leaf ⟨4222,-1418,-2824,5553,-1897⟩) (.leaf ⟨4215,-1431,-2771,5631,-1930⟩) (.leaf ⟨4220,-1371,-2827,5500,-1891⟩)) (.branch (.leaf ⟨4204,-1494,-2664,5829,-1998⟩) (.leaf ⟨4208,-1442,-2718,5709,-1962⟩) (.leaf ⟨4201,-1452,-2666,5787,-1991⟩) (.leaf ⟨4206,-1397,-2721,5661,-1956⟩)) (.branch (.leaf ⟨4213,-1385,-2774,5581,-1924⟩) (.leaf ⟨4217,-1322,-2831,5450,-1887⟩) (.leaf ⟨4210,-1336,-2778,5532,-1920⟩) (.leaf ⟨4215,-1270,-2837,5395,-1882⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010202 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4180,-1627,-2443,6198,-2118⟩) (.leaf ⟨4185,-1545,-2507,6092,-2085⟩) (.leaf ⟨4178,-1605,-2438,6164,-2108⟩) (.leaf ⟨4183,-1595,-2483,6055,-2077⟩)) (.branch (.leaf ⟨4190,-1505,-2559,5980,-2053⟩) (.leaf ⟨4194,-1459,-2613,5865,-2019⟩) (.leaf ⟨4187,-1465,-2561,5943,-2046⟩) (.leaf ⟨4192,-1416,-2617,5822,-2013⟩)) (.branch (.leaf ⟨4175,-1509,-2457,6132,-2100⟩) (.leaf ⟨4180,-1469,-2510,6020,-2070⟩) (.leaf ⟨4173,-1560,-2428,6096,-2092⟩) (.leaf ⟨4178,-1550,-2473,5981,-2063⟩)) (.branch (.leaf ⟨4185,-1422,-2565,5902,-2039⟩) (.leaf ⟨4189,-1369,-2622,5780,-2008⟩) (.leaf ⟨4182,-1376,-2571,5862,-2034⟩) (.leaf ⟨4187,-1318,-2631,5733,-2003⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010203 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4199,-1407,-2669,5741,-1985⟩) (.leaf ⟨4203,-1349,-2726,5615,-1951⟩) (.leaf ⟨4196,-1359,-2674,5697,-1980⟩) (.leaf ⟨4201,-1297,-2733,5564,-1946⟩)) (.branch (.leaf ⟨4208,-1284,-2785,5479,-1915⟩) (.leaf ⟨4212,-1213,-2846,5342,-1879⟩) (.leaf ⟨4205,-1228,-2795,5428,-1912⟩) (.leaf ⟨4210,-1153,-2858,5284,-1876⟩)) (.branch (.leaf ⟨4194,-1308,-2682,5648,-1975⟩) (.leaf ⟨4198,-1241,-2744,5515,-1943⟩) (.leaf ⟨4191,-1253,-2693,5602,-1972⟩) (.leaf ⟨4196,-1181,-2758,5460,-1939⟩)) (.branch (.leaf ⟨4203,-1168,-2808,5372,-1909⟩) (.leaf ⟨4207,-1089,-2874,5227,-1874⟩) (.leaf ⟨4200,-1103,-2825,5317,-1906⟩) (.leaf ⟨4204,-1019,-2894,5169,-1873⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010210 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4226,-1356,-2879,5424,-1858⟩) (.leaf ⟨4231,-1290,-2935,5288,-1817⟩) (.leaf ⟨4224,-1307,-2883,5369,-1852⟩) (.leaf ⟨4228,-1237,-2940,5233,-1813⟩)) (.branch (.leaf ⟨4235,-1218,-2992,5151,-1776⟩) (.leaf ⟨4239,-1142,-3049,5011,-1735⟩) (.leaf ⟨4232,-1162,-2999,5093,-1773⟩) (.leaf ⟨4236,-1082,-3058,4950,-1733⟩)) (.branch (.leaf ⟨4221,-1254,-2889,5316,-1849⟩) (.leaf ⟨4225,-1180,-2948,5177,-1810⟩) (.leaf ⟨4219,-1198,-2897,5257,-1845⟩) (.leaf ⟨4223,-1120,-2958,5114,-1807⟩)) (.branch (.leaf ⟨4229,-1101,-3008,5033,-1771⟩) (.leaf ⟨4233,-1018,-3070,4887,-1731⟩) (.leaf ⟨4227,-1037,-3021,4968,-1769⟩) (.leaf ⟨4231,-949,-3084,4818,-1730⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010211 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4242,-1060,-3108,4871,-1695⟩) (.leaf ⟨4246,-975,-3166,4724,-1653⟩) (.leaf ⟨4240,-997,-3118,4803,-1692⟩) (.leaf ⟨4243,-907,-3178,4658,-1652⟩)) (.branch (.leaf ⟨4250,-885,-3225,4575,-1612⟩) (.leaf ⟨4253,-790,-3284,4428,-1571⟩) (.leaf ⟨4247,-813,-3239,4506,-1612⟩) (.leaf ⟨4250,-715,-3300,4357,-1572⟩)) (.branch (.leaf ⟨4237,-929,-3132,4737,-1691⟩) (.leaf ⟨4241,-835,-3194,4585,-1651⟩) (.leaf ⟨4234,-856,-3149,4670,-1691⟩) (.leaf ⟨4238,-758,-3213,4515,-1652⟩)) (.branch (.leaf ⟨4244,-737,-3257,4435,-1612⟩) (.leaf ⟨4247,-634,-3320,4284,-1573⟩) (.leaf ⟨4241,-656,-3278,4363,-1613⟩) (.leaf ⟨4245,-549,-3343,4205,-1574⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010212 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4216,-1137,-2908,5201,-1842⟩) (.leaf ⟨4220,-1055,-2972,5055,-1805⟩) (.leaf ⟨4214,-1073,-2923,5138,-1840⟩) (.leaf ⟨4218,-986,-2989,4989,-1804⟩)) (.branch (.leaf ⟨4224,-968,-3037,4905,-1768⟩) (.leaf ⟨4228,-876,-3103,4752,-1730⟩) (.leaf ⟨4221,-894,-3057,4840,-1767⟩) (.leaf ⟨4225,-797,-3125,4685,-1730⟩)) (.branch (.leaf ⟨4211,-1003,-2941,5078,-1839⟩) (.leaf ⟨4215,-912,-3011,4926,-1803⟩) (.leaf ⟨4208,-928,-2965,5017,-1839⟩) (.leaf ⟨4212,-832,-3037,4861,-1804⟩)) (.branch (.leaf ⟨4219,-815,-3081,4770,-1767⟩) (.leaf ⟨4222,-713,-3153,4616,-1731⟩) (.leaf ⟨4216,-731,-3110,4702,-1768⟩) (.leaf ⟨4219,-624,-3185,4545,-1733⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010213 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4231,-778,-3169,4601,-1692⟩) (.leaf ⟨4235,-676,-3237,4444,-1653⟩) (.leaf ⟨4229,-695,-3195,4526,-1692⟩) (.leaf ⟨4232,-588,-3264,4372,-1655⟩)) (.branch (.leaf ⟨4238,-569,-3304,4290,-1616⟩) (.leaf ⟨4242,-458,-3371,4130,-1577⟩) (.leaf ⟨4235,-477,-3334,4216,-1618⟩) (.leaf ⟨4239,-361,-3403,4054,-1581⟩)) (.branch (.leaf ⟨4226,-606,-3225,4455,-1694⟩) (.leaf ⟨4229,-495,-3297,4298,-1658⟩) (.leaf ⟨4223,-512,-3259,4382,-1697⟩) (.leaf ⟨4226,-396,-3334,4223,-1661⟩)) (.branch (.leaf ⟨4232,-379,-3368,4140,-1622⟩) (.leaf ⟨4235,-259,-3440,3983,-1586⟩) (.leaf ⟨4229,-276,-3408,4064,-1626⟩) (.leaf ⟨4232,-152,-3481,3905,-1591⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010220 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,-1431,-2463,6062,-2085⟩) (.leaf ⟨4175,-1382,-2520,5944,-2057⟩) (.leaf ⟨4168,-1387,-2470,6025,-2079⟩) (.leaf ⟨4173,-1333,-2529,5902,-2052⟩)) (.branch (.leaf ⟨4180,-1326,-2580,5818,-2029⟩) (.leaf ⟨4184,-1263,-2642,5689,-1999⟩) (.leaf ⟨4177,-1272,-2592,5776,-2024⟩) (.leaf ⟨4182,-1204,-2658,5639,-1996⟩)) (.branch (.leaf ⟨4165,-1338,-2480,5989,-2074⟩) (.leaf ⟨4170,-1280,-2543,5862,-2048⟩) (.leaf ⟨4163,-1286,-2494,5948,-2069⟩) (.leaf ⟨4168,-1221,-2560,5818,-2044⟩)) (.branch (.leaf ⟨4175,-1213,-2609,5729,-2021⟩) (.leaf ⟨4179,-1139,-2679,5592,-1993⟩) (.leaf ⟨4172,-1149,-2631,5684,-2018⟩) (.leaf ⟨4177,-1069,-2705,5538,-1991⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010221 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4189,-1193,-2708,5550,-1968⟩) (.leaf ⟨4193,-1117,-2776,5408,-1937⟩) (.leaf ⟨4186,-1129,-2727,5500,-1966⟩) (.leaf ⟨4191,-1046,-2799,5350,-1935⟩)) (.branch (.leaf ⟨4198,-1033,-2846,5257,-1905⟩) (.leaf ⟨4202,-944,-2918,5105,-1872⟩) (.leaf ⟨4195,-958,-2873,5199,-1904⟩) (.leaf ⟨4199,-863,-2949,5044,-1872⟩)) (.branch (.leaf ⟨4184,-1058,-2751,5444,-1964⟩) (.leaf ⟨4188,-971,-2827,5294,-1935⟩) (.leaf ⟨4181,-982,-2781,5390,-1963⟩) (.leaf ⟨4186,-889,-2861,5232,-1934⟩)) (.branch (.leaf ⟨4192,-876,-2905,5140,-1904⟩) (.leaf ⟨4196,-776,-2984,4980,-1873⟩) (.leaf ⟨4190,-789,-2942,5073,-1905⟩) (.leaf ⟨4193,-684,-3025,4915,-1874⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010222 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4161,-1227,-2512,5907,-2065⟩) (.leaf ⟨4165,-1157,-2583,5776,-2041⟩) (.leaf ⟨4158,-1164,-2537,5867,-2062⟩) (.leaf ⟨4163,-1087,-2612,5728,-2039⟩)) (.branch (.leaf ⟨4170,-1079,-2658,5633,-2016⟩) (.leaf ⟨4174,-993,-2736,5487,-1990⟩) (.leaf ⟨4168,-1002,-2692,5580,-2015⟩) (.leaf ⟨4172,-911,-2774,5430,-1990⟩)) (.branch (.leaf ⟨4156,-1094,-2567,5822,-2060⟩) (.leaf ⟨4161,-1011,-2648,5678,-2038⟩) (.leaf ⟨4154,-1018,-2604,5775,-2058⟩) (.leaf ⟨4158,-928,-2690,5630,-2037⟩)) (.branch (.leaf ⟨4165,-920,-2732,5530,-2014⟩) (.leaf ⟨4169,-823,-2818,5375,-1990⟩) (.leaf ⟨4163,-832,-2778,5473,-2015⟩) (.leaf ⟨4167,-729,-2869,5313,-1991⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010223 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4179,-900,-2817,5331,-1963⟩) (.leaf ⟨4183,-801,-2901,5173,-1935⟩) (.leaf ⟨4176,-813,-2859,5273,-1963⟩) (.leaf ⟨4180,-708,-2946,5111,-1936⟩)) (.branch (.leaf ⟨4187,-696,-2986,5010,-1906⟩) (.leaf ⟨4191,-585,-3072,4843,-1876⟩) (.leaf ⟨4184,-598,-3035,4944,-1908⟩) (.leaf ⟨4188,-482,-3124,4774,-1879⟩)) (.branch (.leaf ⟨4174,-719,-2907,5209,-1965⟩) (.leaf ⟨4178,-609,-2998,5042,-1938⟩) (.leaf ⟨4171,-620,-2961,5147,-1966⟩) (.leaf ⟨4175,-506,-3054,4976,-1941⟩)) (.branch (.leaf ⟨4181,-494,-3089,4877,-1911⟩) (.leaf ⟨4185,-374,-3180,4703,-1882⟩) (.leaf ⟨4178,-386,-3147,4808,-1914⟩) (.leaf ⟨4182,-263,-3240,4631,-1887⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010230 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4206,-848,-2993,4949,-1838⟩) (.leaf ⟨4209,-747,-3068,4795,-1805⟩) (.leaf ⟨4203,-762,-3026,4884,-1839⟩) (.leaf ⟨4207,-656,-3105,4721,-1806⟩)) (.branch (.leaf ⟨4213,-640,-3145,4632,-1770⟩) (.leaf ⟨4217,-528,-3222,4468,-1735⟩) (.leaf ⟨4210,-544,-3184,4561,-1772⟩) (.leaf ⟨4214,-428,-3264,4395,-1738⟩)) (.branch (.leaf ⟨4200,-670,-3065,4817,-1841⟩) (.leaf ⟨4204,-559,-3147,4652,-1808⟩) (.leaf ⟨4197,-572,-3109,4749,-1843⟩) (.leaf ⟨4201,-456,-3194,4580,-1811⟩)) (.branch (.leaf ⟨4207,-442,-3229,4489,-1775⟩) (.leaf ⟨4210,-321,-3311,4326,-1742⟩) (.leaf ⟨4204,-335,-3279,4415,-1779⟩) (.leaf ⟨4207,-210,-3362,4250,-1747⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010231 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4220,-412,-3299,4308,-1700⟩) (.leaf ⟨4223,-292,-3376,4147,-1665⟩) (.leaf ⟨4217,-307,-3344,4233,-1704⟩) (.leaf ⟨4220,-182,-3422,4071,-1670⟩)) (.branch (.leaf ⟨4226,-167,-3451,3987,-1631⟩) (.leaf ⟨4229,-39,-3526,3827,-1596⟩) (.leaf ⟨4223,-54,-3499,3909,-1636⟩) (.leaf ⟨4227,78,-3575,3744,-1602⟩)) (.branch (.leaf ⟨4214,-196,-3392,4157,-1709⟩) (.leaf ⟨4217,-68,-3472,3993,-1676⟩) (.leaf ⟨4210,-82,-3445,4085,-1715⟩) (.leaf ⟨4214,50,-3526,3915,-1682⟩)) (.branch (.leaf ⟨4221,64,-3551,3826,-1642⟩) (.leaf ⟨4226,199,-3627,3656,-1608⟩) (.leaf ⟨4220,185,-3605,3737,-1648⟩) (.leaf ⟨4225,323,-3681,3567,-1615⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010232 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4194,-469,-3159,4679,-1846⟩) (.leaf ⟨4198,-349,-3246,4507,-1815⟩) (.leaf ⟨4191,-362,-3213,4607,-1850⟩) (.leaf ⟨4195,-237,-3302,4433,-1819⟩)) (.branch (.leaf ⟨4201,-224,-3332,4340,-1784⟩) (.leaf ⟨4204,-95,-3417,4173,-1752⟩) (.leaf ⟨4198,-109,-3389,4264,-1789⟩) (.leaf ⟨4201,23,-3475,4096,-1758⟩)) (.branch (.leaf ⟨4188,-250,-3271,4533,-1854⟩) (.leaf ⟨4191,-122,-3361,4363,-1825⟩) (.leaf ⟨4185,-135,-3332,4459,-1859⟩) (.leaf ⟨4188,-5,-3422,4286,-1830⟩)) (.branch (.leaf ⟨4195,9,-3449,4187,-1795⟩) (.leaf ⟨4200,144,-3535,4007,-1764⟩) (.leaf ⟨4194,129,-3510,4098,-1800⟩) (.leaf ⟨4200,265,-3595,3912,-1770⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010233 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4208,37,-3501,4002,-1720⟩) (.leaf ⟨4213,172,-3583,3827,-1688⟩) (.leaf ⟨4207,158,-3559,3913,-1726⟩) (.leaf ⟨4213,295,-3640,3733,-1694⟩)) (.branch (.leaf ⟨4219,309,-3661,3649,-1655⟩) (.leaf ⟨4224,448,-3737,3480,-1622⟩) (.leaf ⟨4218,434,-3719,3561,-1662⟩) (.leaf ⟨4223,575,-3794,3393,-1631⟩)) (.branch (.leaf ⟨4206,280,-3618,3824,-1733⟩) (.leaf ⟨4212,419,-3699,3644,-1701⟩) (.leaf ⟨4205,404,-3678,3734,-1740⟩) (.leaf ⟨4210,544,-3757,3561,-1710⟩)) (.branch (.leaf ⟨4217,560,-3776,3473,-1671⟩) (.leaf ⟨4222,702,-3850,3307,-1641⟩) (.leaf ⟨4215,685,-3832,3392,-1681⟩) (.leaf ⟨4220,828,-3904,3228,-1652⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010300 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4256,-691,-3343,4280,-1530⟩) (.leaf ⟨4260,-588,-3401,4126,-1489⟩) (.leaf ⟨4254,-612,-3360,4202,-1531⟩) (.leaf ⟨4257,-505,-3420,4051,-1492⟩)) (.leaf ⟨4301,-383,-3498,1985,-927⟩) (.branch (.leaf ⟨4251,-527,-3382,4127,-1533⟩) (.leaf ⟨4254,-417,-3444,3975,-1495⟩) (.leaf ⟨4248,-438,-3407,4052,-1536⟩) (.leaf ⟨4251,-323,-3471,3898,-1498⟩)) (.leaf ⟨4294,-194,-3549,1964,-996⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010301 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.leaf ⟨4304,-152,-3609,1843,-884⟩) (.leaf ⟨4310,92,-3714,1696,-845⟩) (.leaf ⟨4299,52,-3666,1823,-956⟩) (.leaf ⟨4310,309,-3774,1678,-920⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010302 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4245,-342,-3437,3975,-1540⟩) (.leaf ⟨4248,-223,-3502,3820,-1503⟩) (.leaf ⟨4242,-242,-3471,3898,-1544⟩) (.leaf ⟨4245,-119,-3538,3742,-1508⟩)) (.leaf ⟨4287,16,-3616,1944,-1065⟩) (.branch (.leaf ⟨4238,-135,-3510,3825,-1550⟩) (.leaf ⟨4241,-8,-3578,3669,-1515⟩) (.leaf ⟨4235,-24,-3552,3747,-1556⟩) (.leaf ⟨4240,107,-3622,3581,-1520⟩)) (.branch (.leaf ⟨4246,121,-3644,3504,-1478⟩) (.leaf ⟨4252,254,-3708,3336,-1442⟩) (.leaf ⟨4245,240,-3689,3416,-1484⟩) (.leaf ⟨4250,375,-3754,3254,-1450⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010303 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4259,153,-3689,3351,-1394⟩) (.leaf ⟨4264,284,-3746,3191,-1358⟩) (.leaf ⟨4258,269,-3728,3263,-1400⟩) (.leaf ⟨4263,403,-3786,3104,-1365⟩)) (.branch (.leaf ⟨4269,417,-3801,3033,-1323⟩) (.leaf ⟨4273,552,-3853,2883,-1291⟩) (.leaf ⟨4267,539,-3841,2952,-1333⟩) (.leaf ⟨4272,676,-3893,2798,-1300⟩)) (.branch (.leaf ⟨4257,389,-3770,3176,-1407⟩) (.leaf ⟨4261,526,-3828,3023,-1375⟩) (.leaf ⟨4255,513,-3815,3095,-1416⟩) (.leaf ⟨4260,652,-3874,2938,-1384⟩)) (.branch (.leaf ⟨4266,664,-3884,2868,-1342⟩) (.leaf ⟨4271,804,-3935,2716,-1311⟩) (.leaf ⟨4265,793,-3928,2785,-1353⟩) (.leaf ⟨4269,935,-3979,2640,-1324⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010310 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.leaf ⟨4321,345,-3809,1543,-810⟩) (.leaf ⟨4332,606,-3893,1386,-779⟩) (.branch (.leaf ⟨4281,448,-3831,2895,-1240⟩) (.leaf ⟨4285,581,-3876,2746,-1208⟩) (.leaf ⟨4279,566,-3865,2814,-1249⟩) (.leaf ⟨4284,702,-3910,2662,-1217⟩)) (.branch (.leaf ⟨4290,715,-3918,2595,-1176⟩) (.leaf ⟨4294,851,-3956,2450,-1147⟩) (.leaf ⟨4288,838,-3951,2517,-1188⟩) (.leaf ⟨4292,976,-3989,2374,-1160⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010311 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4301,747,-3933,2468,-1096⟩) (.leaf ⟨4305,880,-3964,2324,-1068⟩) (.leaf ⟨4299,865,-3960,2389,-1108⟩) (.leaf ⟨4303,1000,-3991,2246,-1081⟩)) (.branch (.leaf ⟨4309,1014,-3991,2181,-1042⟩) (.leaf ⟨4313,1148,-4014,2040,-1018⟩) (.leaf ⟨4307,1136,-4017,2105,-1056⟩) (.leaf ⟨4311,1272,-4040,1967,-1033⟩)) (.branch (.leaf ⟨4298,987,-3990,2308,-1120⟩) (.leaf ⟨4302,1124,-4020,2167,-1095⟩) (.leaf ⟨4296,1114,-4023,2233,-1134⟩) (.leaf ⟨4300,1252,-4052,2094,-1110⟩)) (.branch (.leaf ⟨4305,1262,-4046,2032,-1072⟩) (.leaf ⟨4309,1399,-4067,1895,-1050⟩) (.leaf ⟨4304,1391,-4077,1958,-1088⟩) (.leaf ⟨4307,1530,-4097,1827,-1068⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010312 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4278,688,-3902,2730,-1259⟩) (.leaf ⟨4282,826,-3947,2584,-1229⟩) (.leaf ⟨4276,815,-3941,2652,-1270⟩) (.leaf ⟨4281,954,-3986,2504,-1241⟩)) (.branch (.leaf ⟨4286,965,-3988,2440,-1201⟩) (.leaf ⟨4290,1104,-4025,2299,-1175⟩) (.leaf ⟨4285,1095,-4026,2362,-1214⟩) (.leaf ⟨4289,1236,-4062,2224,-1189⟩)) (.branch (.leaf ⟨4275,945,-3983,2571,-1282⟩) (.leaf ⟨4279,1086,-4027,2430,-1255⟩) (.leaf ⟨4273,1077,-4026,2498,-1296⟩) (.leaf ⟨4277,1220,-4069,2358,-1270⟩)) (.branch (.leaf ⟨4283,1228,-4066,2291,-1230⟩) (.leaf ⟨4287,1370,-4101,2154,-1206⟩) (.leaf ⟨4281,1363,-4107,2222,-1246⟩) (.leaf ⟨4285,1507,-4141,2088,-1223⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010313 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4294,1244,-4057,2161,-1150⟩) (.leaf ⟨4298,1384,-4086,2024,-1127⟩) (.leaf ⟨4293,1377,-4094,2087,-1166⟩) (.leaf ⟨4296,1518,-4121,1957,-1145⟩)) (.branch (.leaf ⟨4302,1524,-4109,1890,-1106⟩) (.leaf ⟨4305,1664,-4128,1762,-1088⟩) (.leaf ⟨4300,1659,-4143,1825,-1125⟩) (.leaf ⟨4303,1800,-4161,1699,-1108⟩)) (.branch (.leaf ⟨4291,1513,-4131,2021,-1184⟩) (.leaf ⟨4294,1655,-4157,1893,-1164⟩) (.leaf ⟨4289,1650,-4170,1957,-1203⟩) (.leaf ⟨4292,1793,-4194,1831,-1184⟩)) (.branch (.leaf ⟨4298,1796,-4178,1764,-1146⟩) (.leaf ⟨4301,1938,-4194,1640,-1130⟩) (.leaf ⟨4296,1935,-4214,1705,-1167⟩) (.leaf ⟨4299,2076,-4228,1584,-1152⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010320 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4234,92,-3598,3659,-1561⟩) (.leaf ⟨4239,226,-3669,3492,-1526⟩) (.leaf ⟨4233,212,-3648,3571,-1567⟩) (.leaf ⟨4238,349,-3719,3405,-1533⟩)) (.branch (.leaf ⟨4244,362,-3737,3329,-1492⟩) (.leaf ⟨4249,500,-3801,3168,-1458⟩) (.leaf ⟨4243,488,-3787,3242,-1500⟩) (.leaf ⟨4248,629,-3851,3083,-1467⟩)) (.branch (.leaf ⟨4232,336,-3701,3483,-1574⟩) (.leaf ⟨4237,475,-3771,3318,-1541⟩) (.leaf ⟨4231,462,-3755,3395,-1581⟩) (.leaf ⟨4236,603,-3825,3232,-1550⟩)) (.branch (.leaf ⟨4242,616,-3839,3157,-1509⟩) (.leaf ⟨4247,759,-3903,2999,-1477⟩) (.leaf ⟨4240,746,-3892,3078,-1519⟩) (.leaf ⟨4245,890,-3955,2922,-1489⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010321 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4254,640,-3863,3010,-1426⟩) (.leaf ⟨4259,782,-3921,2856,-1394⟩) (.leaf ⟨4253,770,-3912,2927,-1436⟩) (.leaf ⟨4257,914,-3970,2779,-1407⟩)) (.branch (.leaf ⟨4263,924,-3975,2709,-1365⟩) (.leaf ⟨4267,1068,-4025,2566,-1338⟩) (.leaf ⟨4262,1058,-4023,2631,-1378⟩) (.leaf ⟨4266,1202,-4072,2490,-1352⟩)) (.branch (.leaf ⟨4251,902,-3963,2850,-1448⟩) (.leaf ⟨4256,1047,-4019,2701,-1419⟩) (.leaf ⟨4250,1035,-4014,2772,-1461⟩) (.leaf ⟨4254,1180,-4068,2629,-1434⟩)) (.branch (.leaf ⟨4260,1192,-4071,2559,-1393⟩) (.leaf ⟨4264,1337,-4118,2421,-1368⟩) (.leaf ⟨4258,1326,-4118,2490,-1409⟩) (.leaf ⟨4262,1472,-4164,2355,-1385⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010322 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4229,590,-3810,3314,-1591⟩) (.leaf ⟨4234,732,-3879,3153,-1560⟩) (.leaf ⟨4228,718,-3866,3229,-1601⟩) (.leaf ⟨4233,862,-3933,3070,-1571⟩)) (.branch (.leaf ⟨4239,876,-3945,2996,-1530⟩) (.leaf ⟨4243,1021,-4006,2847,-1502⟩) (.leaf ⟨4237,1006,-3997,2920,-1543⟩) (.leaf ⟨4242,1151,-4057,2770,-1516⟩)) (.branch (.leaf ⟨4227,845,-3920,3146,-1611⟩) (.leaf ⟨4231,990,-3986,2994,-1584⟩) (.leaf ⟨4225,972,-3972,3069,-1624⟩) (.leaf ⟨4229,1116,-4036,2919,-1597⟩)) (.branch (.leaf ⟨4236,1135,-4048,2842,-1556⟩) (.leaf ⟨4240,1280,-4105,2700,-1531⟩) (.leaf ⟨4234,1261,-4095,2771,-1571⟩) (.leaf ⟨4238,1406,-4150,2632,-1547⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010323 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,1167,-4064,2699,-1475⟩) (.leaf ⟨4252,1312,-4116,2559,-1449⟩) (.leaf ⟨4246,1297,-4112,2629,-1490⟩) (.leaf ⟨4250,1443,-4163,2492,-1466⟩)) (.branch (.leaf ⟨4256,1459,-4165,2423,-1425⟩) (.leaf ⟨4260,1605,-4209,2291,-1403⟩) (.leaf ⟨4254,1590,-4209,2360,-1443⟩) (.leaf ⟨4257,1736,-4251,2234,-1422⟩)) (.branch (.leaf ⟨4244,1426,-4158,2562,-1507⟩) (.leaf ⟨4248,1572,-4207,2428,-1484⟩) (.leaf ⟨4241,1551,-4201,2500,-1524⟩) (.leaf ⟨4245,1697,-4247,2370,-1503⟩)) (.branch (.leaf ⟨4251,1718,-4250,2302,-1463⟩) (.leaf ⟨4255,1863,-4290,2176,-1442⟩) (.leaf ⟨4249,1842,-4288,2243,-1482⟩) (.leaf ⟨4252,1987,-4325,2124,-1464⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010330 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4272,1211,-4071,2422,-1311⟩) (.leaf ⟨4276,1356,-4113,2285,-1286⟩) (.leaf ⟨4270,1347,-4116,2353,-1327⟩) (.leaf ⟨4274,1492,-4156,2219,-1303⟩)) (.branch (.leaf ⟨4279,1500,-4150,2155,-1264⟩) (.leaf ⟨4283,1644,-4182,2024,-1242⟩) (.leaf ⟨4277,1637,-4192,2092,-1282⟩) (.leaf ⟨4281,1782,-4222,1964,-1262⟩)) (.branch (.leaf ⟨4268,1483,-4161,2287,-1344⟩) (.leaf ⟨4272,1628,-4200,2156,-1322⟩) (.leaf ⟨4266,1618,-4205,2224,-1362⟩) (.leaf ⟨4269,1764,-4242,2099,-1342⟩)) (.branch (.leaf ⟨4275,1774,-4233,2031,-1302⟩) (.leaf ⟨4279,1919,-4262,1906,-1283⟩) (.leaf ⟨4273,1909,-4273,1974,-1323⟩) (.leaf ⟨4276,2054,-4300,1854,-1306⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010331 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4287,1788,-4209,1896,-1223⟩) (.leaf ⟨4290,1931,-4232,1773,-1206⟩) (.leaf ⟨4284,1926,-4248,1841,-1245⟩) (.leaf ⟨4288,2070,-4268,1718,-1228⟩)) (.branch (.leaf ⟨4293,2074,-4249,1653,-1190⟩) (.leaf ⟨4296,2216,-4261,1534,-1177⟩) (.leaf ⟨4291,2212,-4284,1600,-1214⟩) (.leaf ⟨4294,2354,-4294,1484,-1202⟩)) (.branch (.leaf ⟨4282,2063,-4285,1786,-1267⟩) (.leaf ⟨4285,2207,-4304,1669,-1252⟩) (.leaf ⟨4280,2199,-4322,1735,-1290⟩) (.leaf ⟨4283,2342,-4338,1620,-1277⟩)) (.branch (.leaf ⟨4288,2350,-4318,1554,-1239⟩) (.leaf ⟨4291,2492,-4326,1440,-1228⟩) (.leaf ⟨4286,2485,-4350,1508,-1265⟩) (.leaf ⟨4289,2627,-4356,1397,-1255⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010332 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4263,1751,-4248,2166,-1382⟩) (.leaf ⟨4267,1897,-4282,2041,-1363⟩) (.leaf ⟨4261,1882,-4287,2108,-1403⟩) (.leaf ⟨4264,2027,-4319,1989,-1385⟩)) (.branch (.leaf ⟨4270,2042,-4311,1922,-1345⟩) (.leaf ⟨4274,2187,-4336,1803,-1329⟩) (.leaf ⟨4268,2172,-4347,1870,-1368⟩) (.leaf ⟨4271,2317,-4369,1757,-1354⟩)) (.branch (.leaf ⟨4258,2009,-4324,2057,-1424⟩) (.leaf ⟨4262,2154,-4354,1938,-1407⟩) (.leaf ⟨4256,2132,-4357,2005,-1446⟩) (.leaf ⟨4259,2276,-4384,1892,-1431⟩)) (.branch (.leaf ⟨4265,2299,-4379,1824,-1392⟩) (.leaf ⟨4268,2443,-4399,1714,-1379⟩) (.leaf ⟨4262,2420,-4407,1781,-1417⟩) (.leaf ⟨4265,2564,-4425,1673,-1405⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010333 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4277,2332,-4355,1689,-1315⟩) (.leaf ⟨4280,2475,-4370,1577,-1303⟩) (.leaf ⟨4274,2461,-4386,1646,-1341⟩) (.leaf ⟨4277,2604,-4399,1536,-1329⟩)) (.branch (.leaf ⟨4283,2617,-4379,1467,-1292⟩) (.leaf ⟨4286,2759,-4384,1359,-1283⟩) (.leaf ⟨4280,2746,-4406,1429,-1320⟩) (.leaf ⟨4283,2887,-4408,1324,-1312⟩)) (.branch (.leaf ⟨4271,2586,-4414,1605,-1367⟩) (.leaf ⟨4274,2729,-4424,1499,-1357⟩) (.leaf ⟨4268,2707,-4437,1567,-1394⟩) (.leaf ⟨4271,2849,-4445,1464,-1385⟩)) (.branch (.leaf ⟨4277,2871,-4429,1394,-1348⟩) (.leaf ⟨4279,3011,-4429,1293,-1341⟩) (.leaf ⟨4273,2990,-4449,1363,-1377⟩) (.leaf ⟨4276,3130,-4447,1262,-1371⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011100 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4393,1706,-3695,0,0⟩) (.leaf ⟨4395,1826,-3643,0,0⟩) (.leaf ⟨4391,1791,-3694,0,0⟩) (.leaf ⟨4394,1911,-3642,0,0⟩)) (.branch (.leaf ⟨4398,1945,-3587,0,0⟩) (.leaf ⟨4400,2063,-3524,0,0⟩) (.leaf ⟨4396,2030,-3585,0,0⟩) (.leaf ⟨4398,2149,-3522,0,0⟩)) (.branch (.leaf ⟨4390,1877,-3693,0,0⟩) (.leaf ⟨4392,1998,-3641,0,0⟩) (.leaf ⟨4388,1966,-3691,0,0⟩) (.leaf ⟨4390,2087,-3638,0,0⟩)) (.branch (.leaf ⟨4394,2118,-3583,0,0⟩) (.leaf ⟨4396,2237,-3519,0,0⟩) (.leaf ⟨4392,2207,-3580,0,0⟩) (.leaf ⟨4394,2326,-3516,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011101 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4402,2180,-3456,0,0⟩) (.leaf ⟨4403,2296,-3382,0,0⟩) (.leaf ⟨4400,2266,-3453,0,0⟩) (.leaf ⟨4401,2382,-3379,0,0⟩)) (.branch (.leaf ⟨4405,2410,-3302,0,0⟩) (.leaf ⟨4407,2523,-3216,0,0⟩) (.leaf ⟨4403,2496,-3298,0,0⟩) (.leaf ⟨4405,2609,-3212,0,0⟩)) (.branch (.leaf ⟨4398,2354,-3450,0,0⟩) (.leaf ⟨4400,2470,-3375,0,0⟩) (.leaf ⟨4396,2443,-3446,0,0⟩) (.leaf ⟨4398,2559,-3370,0,0⟩)) (.branch (.leaf ⟨4401,2584,-3294,0,0⟩) (.leaf ⟨4403,2696,-3207,0,0⟩) (.leaf ⟨4399,2673,-3289,0,0⟩) (.leaf ⟨4401,2785,-3201,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011102 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4386,2057,-3689,0,0⟩) (.leaf ⟨4388,2179,-3636,0,0⟩) (.leaf ⟨4384,2151,-3687,0,0⟩) (.leaf ⟨4386,2272,-3633,0,0⟩)) (.branch (.leaf ⟨4390,2299,-3577,0,0⟩) (.leaf ⟨4392,2418,-3512,0,0⟩) (.leaf ⟨4388,2392,-3573,0,0⟩) (.leaf ⟨4390,2511,-3508,0,0⟩)) (.branch (.leaf ⟨4382,2247,-3685,0,0⟩) (.leaf ⟨4384,2368,-3630,0,0⟩) (.leaf ⟨4380,2345,-3682,0,0⟩) (.leaf ⟨4382,2466,-3627,0,0⟩)) (.leaf ⟨4416,2596,-3534,18,-708⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011103 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4394,2535,-3441,0,0⟩) (.leaf ⟨4396,2650,-3365,0,0⟩) (.leaf ⟨4392,2628,-3436,0,0⟩) (.leaf ⟨4394,2743,-3359,0,0⟩)) (.branch (.leaf ⟨4397,2764,-3283,0,0⟩) (.leaf ⟨4399,2876,-3194,0,0⟩) (.leaf ⟨4395,2857,-3276,0,0⟩) (.leaf ⟨4397,2968,-3187,0,0⟩)) (.branch (.leaf ⟨4390,2723,-3431,0,0⟩) (.leaf ⟨4392,2838,-3353,0,0⟩) (.leaf ⟨4388,2820,-3425,0,0⟩) (.leaf ⟨4389,2934,-3346,0,0⟩)) (.branch (.leaf ⟨4393,2951,-3269,0,0⟩) (.leaf ⟨4395,3061,-3179,0,0⟩) (.leaf ⟨4391,3047,-3261,0,0⟩) (.leaf ⟨4392,3156,-3170,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011200 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4316,1283,-4033,1905,-997⟩) (.leaf ⟨4320,1419,-4047,1768,-976⟩) (.leaf ⟨4314,1408,-4057,1833,-1013⟩) (.leaf ⟨4318,1544,-4071,1698,-994⟩)) (.branch (.leaf ⟨4323,1554,-4057,1635,-959⟩) (.leaf ⟨4326,1688,-4062,1504,-944⟩) (.leaf ⟨4321,1680,-4079,1567,-978⟩) (.leaf ⟨4324,1816,-4083,1438,-964⟩)) (.branch (.leaf ⟨4313,1537,-4084,1760,-1030⟩) (.leaf ⟨4316,1674,-4096,1631,-1014⟩) (.leaf ⟨4311,1668,-4113,1694,-1050⟩) (.leaf ⟨4314,1806,-4123,1567,-1034⟩)) (.branch (.leaf ⟨4319,1810,-4104,1502,-999⟩) (.leaf ⟨4322,1946,-4106,1375,-986⟩) (.leaf ⟨4317,1944,-4129,1441,-1020⟩) (.leaf ⟨4320,2080,-4130,1316,-1009⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011201 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4330,1823,-4062,1370,-930⟩) (.leaf ⟨4333,1956,-4058,1242,-919⟩) (.leaf ⟨4327,1951,-4082,1310,-953⟩) (.leaf ⟨4330,2085,-4076,1183,-943⟩)) (.leaf ⟨4377,2219,-4049,337,-706⟩) (.branch (.leaf ⟨4325,2082,-4103,1249,-975⟩) (.leaf ⟨4328,2216,-4096,1125,-967⟩) (.leaf ⟨4323,2215,-4126,1192,-999⟩) (.leaf ⟨4326,2350,-4116,1070,-992⟩)) (.branch (.leaf ⟨4331,2349,-4083,1001,-960⟩) (.leaf ⟨4334,2480,-4065,879,-956⟩) (.leaf ⟨4329,2482,-4102,949,-987⟩) (.leaf ⟨4331,2614,-4082,831,-984⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011202 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4309,1803,-4142,1631,-1070⟩) (.leaf ⟨4312,1941,-4152,1506,-1056⟩) (.leaf ⟨4306,1939,-4173,1575,-1093⟩) (.leaf ⟨4310,2079,-4181,1449,-1079⟩)) (.branch (.leaf ⟨4315,2079,-4156,1382,-1043⟩) (.leaf ⟨4318,2216,-4155,1260,-1033⟩) (.leaf ⟨4313,2217,-4183,1328,-1068⟩) (.leaf ⟨4316,2353,-4181,1208,-1058⟩)) (.branch (.leaf ⟨4304,2078,-4205,1518,-1116⟩) (.leaf ⟨4307,2217,-4211,1398,-1104⟩) (.leaf ⟨4302,2217,-4237,1465,-1140⟩) (.leaf ⟨4305,2357,-4241,1347,-1129⟩)) (.branch (.leaf ⟨4310,2355,-4212,1279,-1093⟩) (.leaf ⟨4313,2492,-4207,1161,-1085⟩) (.leaf ⟨4308,2495,-4240,1230,-1120⟩) (.leaf ⟨4311,2632,-4233,1115,-1113⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011203 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4321,2351,-4149,1139,-1025⟩) (.leaf ⟨4324,2486,-4138,1019,-1018⟩) (.leaf ⟨4318,2489,-4173,1091,-1052⟩) (.leaf ⟨4321,2623,-4160,974,-1046⟩)) (.branch (.leaf ⟨4326,2618,-4121,902,-1015⟩) (.leaf ⟨4329,2749,-4100,784,-1013⟩) (.leaf ⟨4324,2755,-4141,857,-1043⟩) (.leaf ⟨4326,2886,-4118,743,-1043⟩)) (.branch (.leaf ⟨4316,2628,-4197,1045,-1079⟩) (.leaf ⟨4319,2761,-4182,929,-1075⟩) (.leaf ⟨4313,2767,-4221,1004,-1108⟩) (.leaf ⟨4316,2900,-4204,891,-1105⟩)) (.branch (.leaf ⟨4321,2893,-4162,817,-1074⟩) (.leaf ⟨4324,3024,-4136,704,-1074⟩) (.leaf ⟨4319,3032,-4182,779,-1104⟩) (.leaf ⟨4321,3161,-4154,669,-1106⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011220 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4300,2356,-4269,1415,-1165⟩) (.leaf ⟨4303,2496,-4271,1299,-1155⟩) (.leaf ⟨4297,2495,-4300,1370,-1191⟩) (.leaf ⟨4300,2635,-4300,1257,-1183⟩)) (.branch (.leaf ⟨4305,2634,-4268,1188,-1148⟩) (.leaf ⟨4308,2771,-4259,1075,-1142⟩) (.leaf ⟨4303,2773,-4295,1146,-1176⟩) (.leaf ⟨4305,2909,-4284,1038,-1171⟩)) (.branch (.leaf ⟨4294,2632,-4329,1329,-1219⟩) (.leaf ⟨4297,2772,-4327,1218,-1211⟩) (.leaf ⟨4292,2767,-4357,1288,-1247⟩) (.leaf ⟨4294,2906,-4353,1182,-1240⟩)) (.branch (.leaf ⟨4300,2909,-4320,1109,-1205⟩) (.leaf ⟨4303,3046,-4308,1002,-1202⟩) (.leaf ⟨4297,3044,-4344,1076,-1236⟩) (.leaf ⟨4300,3180,-4330,970,-1233⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011221 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4311,2906,-4245,964,-1138⟩) (.leaf ⟨4313,3039,-4226,855,-1136⟩) (.leaf ⟨4308,3044,-4268,929,-1168⟩) (.leaf ⟨4310,3177,-4247,822,-1168⟩)) (.branch (.leaf ⟨4316,3170,-4202,745,-1136⟩) (.leaf ⟨4318,3299,-4172,638,-1138⟩) (.leaf ⟨4313,3307,-4221,715,-1169⟩) (.leaf ⟨4315,3436,-4189,610,-1172⟩)) (.branch (.leaf ⟨4305,3180,-4290,897,-1200⟩) (.leaf ⟨4308,3312,-4267,791,-1200⟩) (.leaf ⟨4302,3314,-4310,868,-1232⟩) (.leaf ⟨4304,3446,-4285,765,-1233⟩)) (.branch (.leaf ⟨4310,3443,-4238,687,-1202⟩) (.leaf ⟨4312,3571,-4204,584,-1206⟩) (.leaf ⟨4307,3576,-4254,662,-1236⟩) (.leaf ⟨4309,3704,-4219,561,-1241⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011222 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4289,2899,-4383,1252,-1276⟩) (.leaf ⟨4291,3038,-4377,1149,-1270⟩) (.leaf ⟨4285,3027,-4405,1221,-1306⟩) (.leaf ⟨4288,3166,-4397,1118,-1301⟩)) (.branch (.leaf ⟨4294,3175,-4366,1045,-1267⟩) (.leaf ⟨4296,3311,-4349,943,-1265⟩) (.leaf ⟨4291,3303,-4384,1017,-1298⟩) (.leaf ⟨4293,3438,-4366,917,-1298⟩)) (.branch (.leaf ⟨4282,3151,-4425,1191,-1336⟩) (.leaf ⟨4285,3289,-4415,1090,-1332⟩) (.leaf ⟨4279,3269,-4440,1163,-1367⟩) (.leaf ⟨4281,3407,-4428,1066,-1364⟩)) (.branch (.leaf ⟨4287,3426,-4400,992,-1331⟩) (.leaf ⟨4290,3561,-4380,894,-1330⟩) (.leaf ⟨4284,3543,-4412,969,-1363⟩) (.leaf ⟨4286,3678,-4390,874,-1364⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011223 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4299,3445,-4328,841,-1265⟩) (.leaf ⟨4301,3577,-4301,741,-1267⟩) (.leaf ⟨4295,3572,-4343,819,-1299⟩) (.leaf ⟨4298,3703,-4314,719,-1301⟩)) (.branch (.leaf ⟨4303,3706,-4268,642,-1271⟩) (.leaf ⟨4306,3834,-4231,541,-1276⟩) (.leaf ⟨4300,3833,-4280,622,-1306⟩) (.leaf ⟨4302,3960,-4241,524,-1312⟩)) (.branch (.leaf ⟨4292,3694,-4355,797,-1332⟩) (.leaf ⟨4294,3826,-4324,701,-1336⟩) (.leaf ⟨4288,3811,-4363,779,-1367⟩) (.leaf ⟨4291,3943,-4331,684,-1371⟩)) (.branch (.leaf ⟨4296,3955,-4289,605,-1341⟩) (.leaf ⟨4299,4082,-4248,509,-1348⟩) (.leaf ⟨4293,4072,-4294,590,-1377⟩) (.leaf ⟨4295,4199,-4252,496,-1385⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012000 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4151,-935,-2648,5731,-2057⟩) (.leaf ⟨4156,-840,-2738,5576,-2037⟩) (.leaf ⟨4149,-847,-2699,5679,-2057⟩) (.leaf ⟨4154,-746,-2792,5519,-2038⟩)) (.branch (.leaf ⟨4160,-738,-2830,5418,-2015⟩) (.leaf ⟨4164,-630,-2924,5253,-1993⟩) (.leaf ⟨4158,-639,-2888,5356,-2017⟩) (.leaf ⟨4162,-527,-2984,5186,-1995⟩)) (.branch (.leaf ⟨4147,-1327,-2367,5626,-2058⟩) (.leaf ⟨4151,-648,-2852,5465,-2039⟩) (.leaf ⟨4145,-1306,-2361,5569,-2059⟩) (.leaf ⟨4149,-545,-2915,5403,-2042⟩)) (.branch (.leaf ⟨4155,-536,-2949,5296,-2019⟩) (.leaf ⟨4159,-420,-3047,5122,-1998⟩) (.leaf ⟨4152,-430,-3014,5234,-2022⟩) (.leaf ⟨4156,-311,-3112,5055,-2002⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012001 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4168,-516,-3019,5083,-1969⟩) (.leaf ⟨4172,-398,-3114,4909,-1944⟩) (.leaf ⟨4166,-409,-3081,5012,-1972⟩) (.leaf ⟨4169,-287,-3177,4839,-1948⟩)) (.branch (.leaf ⟨4175,-275,-3208,4736,-1918⟩) (.leaf ⟨4179,-149,-3302,4557,-1892⟩) (.leaf ⟨4172,-162,-3272,4663,-1923⟩) (.leaf ⟨4175,-33,-3365,4487,-1897⟩)) (.branch (.leaf ⟨4163,-299,-3145,4943,-1976⟩) (.leaf ⟨4166,-175,-3241,4766,-1953⟩) (.leaf ⟨4159,-188,-3210,4878,-1981⟩) (.leaf ⟨4162,-61,-3306,4698,-1958⟩)) (.branch (.leaf ⟨4169,-47,-3336,4588,-1928⟩) (.leaf ⟨4174,84,-3428,4398,-1903⟩) (.leaf ⟨4167,68,-3399,4506,-1934⟩) (.leaf ⟨4173,200,-3490,4308,-1910⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012002 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4142,-554,-2880,5515,-2061⟩) (.leaf ⟨4146,-440,-2980,5343,-2044⟩) (.leaf ⟨4139,-450,-2947,5457,-2064⟩) (.leaf ⟨4143,-334,-3047,5280,-2048⟩)) (.branch (.leaf ⟨4149,-322,-3080,5169,-2026⟩) (.leaf ⟨4153,-201,-3178,4986,-2007⟩) (.leaf ⟨4146,-214,-3146,5102,-2031⟩) (.leaf ⟨4149,-90,-3243,4920,-2012⟩)) (.branch (.leaf ⟨4136,-344,-3014,5397,-2068⟩) (.leaf ⟨4140,-226,-3113,5214,-2052⟩) (.leaf ⟨4133,-239,-3080,5333,-2072⟩) (.leaf ⟨4136,-120,-3178,5151,-2057⟩)) (.branch (.leaf ⟨4143,-105,-3211,5031,-2036⟩) (.leaf ⟨4146,19,-3306,4846,-2018⟩) (.leaf ⟨4139,2,-3273,4964,-2041⟩) (.leaf ⟨4145,127,-3366,4757,-2024⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012003 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4156,-76,-3275,4805,-1986⟩) (.leaf ⟨4160,52,-3369,4616,-1964⟩) (.leaf ⟨4153,36,-3338,4730,-1992⟩) (.leaf ⟨4159,164,-3430,4526,-1971⟩)) (.branch (.leaf ⟨4166,182,-3461,4416,-1941⟩) (.leaf ⟨4172,314,-3550,4216,-1917⟩) (.leaf ⟨4165,294,-3520,4324,-1948⟩) (.leaf ⟨4171,426,-3606,4124,-1925⟩)) (.branch (.leaf ⟨4152,146,-3399,4640,-1998⟩) (.leaf ⟨4158,274,-3488,4434,-1978⟩) (.leaf ⟨4151,253,-3456,4548,-2006⟩) (.leaf ⟨4157,380,-3542,4341,-1986⟩)) (.branch (.leaf ⟨4164,404,-3575,4231,-1956⟩) (.leaf ⟨4169,535,-3657,4036,-1934⟩) (.leaf ⟨4162,509,-3625,4142,-1965⟩) (.leaf ⟨4167,639,-3704,3949,-1944⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012010 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4182,-19,-3394,4382,-1864⟩) (.leaf ⟨4187,114,-3484,4197,-1836⟩) (.leaf ⟨4181,99,-3456,4293,-1870⟩) (.leaf ⟨4186,234,-3545,4107,-1842⟩)) (.branch (.leaf ⟨4193,250,-3571,4008,-1807⟩) (.leaf ⟨4199,387,-3655,3822,-1777⟩) (.leaf ⟨4192,370,-3631,3918,-1814⟩) (.leaf ⟨4197,508,-3713,3738,-1786⟩)) (.branch (.leaf ⟨4180,217,-3518,4203,-1877⟩) (.leaf ⟨4185,352,-3605,4016,-1850⟩) (.leaf ⟨4179,334,-3578,4112,-1884⟩) (.leaf ⟨4184,469,-3663,3925,-1858⟩)) (.branch (.leaf ⟨4191,489,-3689,3827,-1822⟩) (.leaf ⟨4196,628,-3769,3649,-1795⟩) (.leaf ⟨4189,606,-3744,3743,-1832⟩) (.leaf ⟨4194,744,-3821,3566,-1805⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012011 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4204,527,-3736,3646,-1748⟩) (.leaf ⟨4209,667,-3813,3474,-1719⟩) (.leaf ⟨4203,648,-3792,3557,-1757⟩) (.leaf ⟨4208,789,-3867,3388,-1730⟩)) (.branch (.leaf ⟨4214,809,-3887,3307,-1691⟩) (.leaf ⟨4219,952,-3956,3145,-1663⟩) (.leaf ⟨4212,930,-3938,3228,-1703⟩) (.leaf ⟨4217,1073,-4005,3069,-1676⟩)) (.branch (.leaf ⟨4201,767,-3845,3475,-1768⟩) (.leaf ⟨4206,907,-3917,3308,-1741⟩) (.leaf ⟨4199,883,-3894,3395,-1779⟩) (.leaf ⟨4204,1022,-3964,3230,-1754⟩)) (.branch (.leaf ⟨4210,1048,-3986,3151,-1716⟩) (.leaf ⟨4214,1190,-4050,3000,-1691⟩) (.leaf ⟨4208,1162,-4029,3076,-1729⟩) (.leaf ⟨4212,1302,-4090,2928,-1706⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012012 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4178,448,-3635,4020,-1892⟩) (.leaf ⟨4183,583,-3717,3834,-1867⟩) (.leaf ⟨4176,560,-3688,3934,-1901⟩) (.leaf ⟨4181,694,-3767,3749,-1877⟩)) (.branch (.leaf ⟨4188,719,-3795,3653,-1841⟩) (.leaf ⟨4192,856,-3869,3484,-1817⟩) (.leaf ⟨4186,829,-3841,3570,-1853⟩) (.leaf ⟨4190,965,-3912,3403,-1829⟩)) (.branch (.leaf ⟨4174,667,-3736,3847,-1911⟩) (.leaf ⟨4179,800,-3811,3664,-1888⟩) (.leaf ⟨4172,770,-3779,3761,-1922⟩) (.leaf ⟨4177,902,-3850,3581,-1899⟩)) (.branch (.leaf ⟨4184,934,-3882,3488,-1864⟩) (.leaf ⟨4188,1068,-3949,3324,-1842⟩) (.leaf ⟨4181,1033,-3918,3412,-1878⟩) (.leaf ⟨4185,1166,-3981,3251,-1856⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012013 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4197,994,-3939,3315,-1792⟩) (.leaf ⟨4201,1132,-4005,3158,-1768⟩) (.leaf ⟨4195,1101,-3978,3238,-1805⟩) (.leaf ⟨4199,1237,-4041,3084,-1782⟩)) (.branch (.leaf ⟨4205,1271,-4067,3007,-1744⟩) (.leaf ⟨4209,1410,-4124,2863,-1722⟩) (.leaf ⟨4203,1374,-4099,2937,-1760⟩) (.leaf ⟨4206,1511,-4153,2799,-1739⟩)) (.branch (.leaf ⟨4192,1202,-4012,3166,-1819⟩) (.leaf ⟨4196,1337,-4071,3016,-1798⟩) (.leaf ⟨4189,1298,-4040,3097,-1835⟩) (.leaf ⟨4193,1431,-4096,2950,-1814⟩)) (.branch (.leaf ⟨4200,1472,-4126,2872,-1777⟩) (.leaf ⟨4203,1607,-4177,2739,-1757⟩) (.leaf ⟨4197,1564,-4147,2810,-1794⟩) (.leaf ⟨4200,1697,-4194,2681,-1775⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012020 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4130,-134,-3144,5266,-2077⟩) (.leaf ⟨4133,-15,-3239,5079,-2063⟩) (.leaf ⟨4126,-31,-3205,5201,-2083⟩) (.leaf ⟨4131,88,-3297,4997,-2070⟩)) (.branch (.leaf ⟨4138,107,-3332,4876,-2048⟩) (.leaf ⟨4144,231,-3422,4665,-2032⟩) (.leaf ⟨4137,209,-3386,4784,-2056⟩) (.leaf ⟨4143,332,-3472,4570,-2040⟩)) (.branch (.leaf ⟨4124,69,-3261,5120,-2090⟩) (.leaf ⟨4130,187,-3350,4906,-2078⟩) (.leaf ⟨4123,165,-3313,5029,-2098⟩) (.leaf ⟨4129,283,-3398,4810,-2086⟩)) (.branch (.leaf ⟨4136,308,-3436,4689,-2064⟩) (.leaf ⟨4141,429,-3518,4479,-2049⟩) (.leaf ⟨4134,402,-3479,4597,-2073⟩) (.leaf ⟨4139,522,-3557,4387,-2059⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012021 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4150,357,-3508,4454,-2014⟩) (.leaf ⟨4155,483,-3591,4252,-1995⟩) (.leaf ⟨4148,457,-3555,4364,-2023⟩) (.leaf ⟨4153,582,-3634,4162,-2005⟩)) (.branch (.leaf ⟨4160,611,-3670,4054,-1975⟩) (.leaf ⟨4165,739,-3745,3861,-1954⟩) (.leaf ⟨4158,708,-3709,3965,-1986⟩) (.leaf ⟨4163,834,-3780,3774,-1966⟩)) (.branch (.leaf ⟨4146,552,-3596,4273,-2033⟩) (.leaf ⟨4151,675,-3671,4071,-2015⟩) (.leaf ⟨4144,642,-3632,4180,-2043⟩) (.leaf ⟨4149,764,-3703,3980,-2026⟩)) (.branch (.leaf ⟨4156,799,-3742,3876,-1997⟩) (.leaf ⟨4160,924,-3810,3694,-1978⟩) (.leaf ⟨4153,885,-3770,3793,-2009⟩) (.leaf ⟨4157,1007,-3833,3614,-1991⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012022 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4122,258,-3359,4933,-2107⟩) (.leaf ⟨4127,374,-3440,4717,-2096⟩) (.leaf ⟨4120,346,-3399,4839,-2116⟩) (.leaf ⟨4125,460,-3476,4622,-2106⟩)) (.branch (.leaf ⟨4132,491,-3517,4503,-2083⟩) (.leaf ⟨4137,609,-3591,4293,-2069⟩) (.leaf ⟨4130,575,-3549,4408,-2094⟩) (.leaf ⟨4134,691,-3619,4204,-2081⟩)) (.branch (.leaf ⟨4118,429,-3433,4742,-2126⟩) (.leaf ⟨4122,542,-3506,4532,-2116⟩) (.leaf ⟨4115,508,-3461,4650,-2137⟩) (.leaf ⟨4120,618,-3530,4432,-2128⟩)) (.branch (.leaf ⟨4127,655,-3575,4317,-2105⟩) (.leaf ⟨4131,768,-3640,4116,-2093⟩) (.leaf ⟨4124,729,-3595,4226,-2117⟩) (.leaf ⟨4128,840,-3656,4027,-2105⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012023 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4141,728,-3661,4094,-2054⟩) (.leaf ⟨4146,847,-3728,3896,-2039⟩) (.leaf ⟨4139,807,-3685,4001,-2067⟩) (.leaf ⟨4143,924,-3748,3812,-2052⟩)) (.branch (.leaf ⟨4150,966,-3791,3712,-2022⟩) (.leaf ⟨4154,1086,-3851,3536,-2005⟩) (.leaf ⟨4147,1041,-3807,3631,-2036⟩) (.leaf ⟨4151,1158,-3862,3459,-2020⟩)) (.branch (.leaf ⟨4136,882,-3703,3915,-2079⟩) (.leaf ⟨4140,996,-3761,3729,-2065⟩) (.leaf ⟨4132,951,-3715,3835,-2093⟩) (.leaf ⟨4136,1063,-3770,3653,-2080⟩)) (.branch (.leaf ⟨4143,1111,-3817,3557,-2051⟩) (.leaf ⟨4147,1226,-3869,3389,-2036⟩) (.leaf ⟨4140,1175,-3821,3480,-2066⟩) (.leaf ⟨4143,1288,-3870,3321,-2052⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,868,-3816,3676,-1933⟩) (.leaf ⟨4174,998,-3884,3503,-1912⟩) (.leaf ⟨4167,961,-3848,3597,-1946⟩) (.leaf ⟨4171,1088,-3911,3428,-1926⟩)) (.branch (.leaf ⟨4178,1128,-3947,3338,-1891⟩) (.leaf ⟨4182,1258,-4007,3180,-1871⟩) (.leaf ⟨4175,1216,-3971,3266,-1906⟩) (.leaf ⟨4179,1344,-4027,3112,-1887⟩)) (.branch (.leaf ⟨4164,1048,-3873,3520,-1959⟩) (.leaf ⟨4168,1173,-3933,3353,-1940⟩) (.leaf ⟨4161,1130,-3893,3443,-1974⟩) (.leaf ⟨4165,1253,-3949,3281,-1956⟩)) (.branch (.leaf ⟨4172,1299,-3989,3195,-1922⟩) (.leaf ⟨4176,1424,-4041,3045,-1903⟩) (.leaf ⟨4169,1376,-4001,3127,-1938⟩) (.leaf ⟨4172,1499,-4049,2985,-1920⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4186,1388,-4063,3030,-1851⟩) (.leaf ⟨4190,1519,-4114,2887,-1831⟩) (.leaf ⟨4183,1472,-4079,2965,-1868⟩) (.leaf ⟨4186,1601,-4127,2830,-1849⟩)) (.branch (.leaf ⟨4193,1650,-4162,2755,-1813⟩) (.leaf ⟨4196,1781,-4206,2628,-1795⟩) (.leaf ⟨4190,1729,-4171,2698,-1831⟩) (.leaf ⟨4193,1858,-4212,2575,-1815⟩)) (.branch (.leaf ⟨4179,1550,-4089,2907,-1885⟩) (.leaf ⟨4182,1676,-4134,2775,-1868⟩) (.leaf ⟨4175,1622,-4094,2850,-1904⟩) (.leaf ⟨4179,1746,-4136,2719,-1887⟩)) (.branch (.leaf ⟨4186,1803,-4175,2646,-1851⟩) (.leaf ⟨4189,1929,-4213,2527,-1835⟩) (.leaf ⟨4182,1870,-4174,2597,-1872⟩) (.leaf ⟨4185,1994,-4208,2482,-1857⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4158,1206,-3906,3369,-1989⟩) (.leaf ⟨4161,1326,-3959,3215,-1972⟩) (.leaf ⟨4154,1276,-3914,3301,-2004⟩) (.leaf ⟨4158,1394,-3963,3147,-1988⟩)) (.branch (.leaf ⟨4165,1447,-4007,3065,-1955⟩) (.leaf ⟨4168,1567,-4052,2927,-1939⟩) (.leaf ⟨4161,1512,-4008,3005,-1973⟩) (.leaf ⟨4164,1631,-4050,2871,-1957⟩)) (.branch (.leaf ⟨4151,1341,-3917,3230,-2021⟩) (.leaf ⟨4154,1456,-3962,3085,-2006⟩) (.leaf ⟨4147,1401,-3915,3167,-2038⟩) (.leaf ⟨4150,1514,-3957,3025,-2024⟩)) (.branch (.leaf ⟨4157,1572,-4004,2947,-1991⟩) (.leaf ⟨4160,1688,-4043,2817,-1976⟩) (.leaf ⟨4153,1627,-3996,2892,-2010⟩) (.leaf ⟨4156,1741,-4032,2766,-1996⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4172,1689,-4094,2792,-1922⟩) (.leaf ⟨4175,1810,-4132,2669,-1907⟩) (.leaf ⟨4167,1749,-4089,2744,-1942⟩) (.leaf ⟨4171,1868,-4124,2621,-1928⟩)) (.branch (.leaf ⟨4178,1932,-4167,2551,-1892⟩) (.leaf ⟨4181,2054,-4199,2439,-1878⟩) (.leaf ⟨4173,1988,-4156,2509,-1914⟩) (.leaf ⟨4176,2108,-4185,2401,-1901⟩)) (.branch (.leaf ⟨4163,1805,-4079,2694,-1962⟩) (.leaf ⟨4166,1922,-4111,2578,-1949⟩) (.leaf ⟨4159,1855,-4065,2647,-1983⟩) (.leaf ⟨4162,1970,-4094,2534,-1970⟩)) (.branch (.leaf ⟨4169,2039,-4141,2467,-1936⟩) (.leaf ⟨4172,2157,-4167,2362,-1923⟩) (.leaf ⟨4165,2085,-4121,2428,-1958⟩) (.leaf ⟨4167,2201,-4145,2328,-1947⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012100 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4223,1095,-4022,2994,-1637⟩) (.leaf ⟨4227,1239,-4083,2847,-1612⟩) (.leaf ⟨4221,1215,-4068,2921,-1651⟩) (.leaf ⟨4225,1359,-4126,2778,-1627⟩)) (.branch (.leaf ⟨4231,1383,-4140,2706,-1587⟩) (.leaf ⟨4235,1528,-4192,2570,-1564⟩) (.leaf ⟨4229,1502,-4180,2640,-1604⟩) (.leaf ⟨4233,1646,-4230,2507,-1582⟩)) (.branch (.leaf ⟨4219,1331,-4109,2850,-1666⟩) (.leaf ⟨4223,1474,-4165,2710,-1643⟩) (.leaf ⟨4216,1443,-4146,2786,-1683⟩) (.leaf ⟨4220,1584,-4198,2650,-1661⟩)) (.branch (.leaf ⟨4226,1616,-4216,2580,-1622⟩) (.leaf ⟨4230,1758,-4262,2450,-1601⟩) (.leaf ⟨4223,1724,-4246,2522,-1641⟩) (.leaf ⟨4227,1865,-4290,2396,-1621⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012101 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4239,1673,-4240,2438,-1542⟩) (.leaf ⟨4243,1817,-4283,2311,-1522⟩) (.leaf ⟨4236,1789,-4275,2382,-1562⟩) (.leaf ⟨4240,1933,-4315,2258,-1543⟩)) (.branch (.leaf ⟨4246,1962,-4322,2191,-1503⟩) (.leaf ⟨4249,2106,-4356,2074,-1486⟩) (.leaf ⟨4243,2076,-4351,2141,-1525⟩) (.leaf ⟨4246,2220,-4383,2028,-1509⟩)) (.branch (.leaf ⟨4233,1901,-4305,2328,-1582⟩) (.leaf ⟨4237,2043,-4342,2208,-1564⟩) (.leaf ⟨4230,2006,-4329,2277,-1604⟩) (.leaf ⟨4234,2147,-4364,2160,-1587⟩)) (.branch (.leaf ⟨4240,2185,-4376,2094,-1548⟩) (.leaf ⟨4243,2327,-4404,1984,-1533⟩) (.leaf ⟨4237,2288,-4394,2050,-1571⟩) (.leaf ⟨4240,2429,-4421,1942,-1557⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012102 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4213,1549,-4177,2724,-1700⟩) (.leaf ⟨4217,1688,-4226,2591,-1680⟩) (.leaf ⟨4210,1649,-4203,2664,-1718⟩) (.leaf ⟨4214,1786,-4249,2535,-1699⟩)) (.branch (.leaf ⟨4220,1827,-4271,2467,-1661⟩) (.leaf ⟨4224,1966,-4312,2344,-1642⟩) (.leaf ⟨4217,1924,-4291,2414,-1681⟩) (.leaf ⟨4220,2061,-4328,2298,-1664⟩)) (.branch (.leaf ⟨4207,1743,-4223,2607,-1737⟩) (.leaf ⟨4210,1878,-4266,2485,-1719⟩) (.leaf ⟨4203,1830,-4238,2556,-1757⟩) (.leaf ⟨4207,1964,-4277,2434,-1740⟩)) (.branch (.leaf ⟨4213,2014,-4304,2367,-1702⟩) (.leaf ⟨4217,2150,-4339,2252,-1686⟩) (.leaf ⟨4210,2098,-4312,2320,-1724⟩) (.leaf ⟨4213,2231,-4344,2210,-1709⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012103 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4227,2106,-4348,2229,-1625⟩) (.leaf ⟨4230,2245,-4380,2118,-1610⟩) (.leaf ⟨4223,2199,-4361,2186,-1648⟩) (.leaf ⟨4226,2337,-4391,2078,-1634⟩)) (.branch (.leaf ⟨4233,2384,-4408,2010,-1595⟩) (.leaf ⟨4236,2524,-4431,1906,-1582⟩) (.leaf ⟨4229,2474,-4416,1973,-1620⟩) (.leaf ⟨4232,2612,-4437,1871,-1608⟩)) (.branch (.leaf ⟨4220,2285,-4369,2143,-1671⟩) (.leaf ⟨4223,2421,-4396,2038,-1658⟩) (.leaf ⟨4216,2365,-4372,2105,-1695⟩) (.leaf ⟨4219,2500,-4395,2003,-1683⟩)) (.branch (.leaf ⟨4225,2558,-4418,1938,-1646⟩) (.leaf ⟨4228,2694,-4437,1839,-1634⟩) (.leaf ⟨4221,2634,-4416,1905,-1671⟩) (.leaf ⟨4224,2769,-4432,1809,-1661⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012110 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4253,2250,-4386,1959,-1470⟩) (.leaf ⟨4256,2394,-4411,1848,-1455⟩) (.leaf ⟨4249,2363,-4410,1917,-1494⟩) (.leaf ⟨4253,2505,-4432,1808,-1481⟩)) (.branch (.leaf ⟨4259,2537,-4431,1741,-1443⟩) (.leaf ⟨4262,2680,-4446,1635,-1431⟩) (.leaf ⟨4255,2647,-4450,1705,-1469⟩) (.leaf ⟨4258,2789,-4463,1602,-1459⟩)) (.branch (.leaf ⟨4246,2469,-4429,1876,-1519⟩) (.leaf ⟨4249,2611,-4449,1772,-1507⟩) (.leaf ⟨4243,2569,-4442,1838,-1544⟩) (.leaf ⟨4245,2710,-4460,1738,-1533⟩)) (.branch (.leaf ⟨4252,2752,-4464,1670,-1496⟩) (.leaf ⟨4255,2893,-4475,1570,-1487⟩) (.leaf ⟨4248,2850,-4473,1638,-1524⟩) (.leaf ⟨4251,2990,-4482,1541,-1515⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012111 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4265,2822,-4457,1532,-1421⟩) (.leaf ⟨4267,2963,-4463,1433,-1413⟩) (.leaf ⟨4261,2931,-4472,1502,-1450⟩) (.leaf ⟨4264,3071,-4475,1403,-1443⟩)) (.branch (.leaf ⟨4270,3104,-4464,1333,-1407⟩) (.leaf ⟨4273,3243,-4460,1235,-1402⟩) (.leaf ⟨4266,3211,-4474,1307,-1437⟩) (.leaf ⟨4269,3350,-4469,1211,-1433⟩)) (.branch (.leaf ⟨4257,3033,-4481,1473,-1479⟩) (.leaf ⟨4260,3173,-4483,1377,-1472⟩) (.leaf ⟨4254,3129,-4486,1445,-1508⟩) (.leaf ⟨4256,3268,-4486,1352,-1503⟩)) (.branch (.leaf ⟨4262,3312,-4480,1283,-1468⟩) (.leaf ⟨4265,3451,-4473,1189,-1464⟩) (.leaf ⟨4259,3407,-4481,1260,-1498⟩) (.leaf ⟨4261,3544,-4472,1169,-1496⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012112 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4239,2663,-4451,1804,-1571⟩) (.leaf ⟨4242,2802,-4466,1705,-1560⟩) (.leaf ⟨4235,2750,-4454,1772,-1597⟩) (.leaf ⟨4238,2888,-4467,1676,-1588⟩)) (.branch (.leaf ⟨4244,2941,-4477,1610,-1552⟩) (.leaf ⟨4247,3080,-4483,1514,-1544⟩) (.leaf ⟨4240,3025,-4475,1583,-1580⟩) (.leaf ⟨4243,3163,-4480,1490,-1573⟩)) (.branch (.leaf ⟨4231,2830,-4452,1743,-1625⟩) (.leaf ⟨4234,2966,-4462,1649,-1616⟩) (.leaf ⟨4227,2903,-4444,1715,-1652⟩) (.leaf ⟨4229,3038,-4453,1625,-1644⟩)) (.branch (.leaf ⟨4236,3103,-4469,1558,-1609⟩) (.leaf ⟨4239,3239,-4472,1467,-1603⟩) (.leaf ⟨4232,3173,-4457,1535,-1638⟩) (.leaf ⟨4234,3309,-4458,1448,-1633⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012113 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4250,3218,-4486,1421,-1538⟩) (.leaf ⟨4252,3356,-4484,1330,-1533⟩) (.leaf ⟨4245,3300,-4481,1400,-1568⟩) (.leaf ⟨4248,3437,-4477,1310,-1564⟩)) (.branch (.leaf ⟨4254,3494,-4478,1241,-1530⟩) (.leaf ⟨4257,3631,-4467,1151,-1528⟩) (.leaf ⟨4250,3574,-4469,1223,-1561⟩) (.leaf ⟨4253,3711,-4457,1135,-1560⟩)) (.branch (.leaf ⟨4241,3375,-4470,1380,-1598⟩) (.leaf ⟨4244,3512,-4465,1292,-1595⟩) (.leaf ⟨4237,3444,-4455,1361,-1629⟩) (.leaf ⟨4239,3579,-4448,1276,-1626⟩)) (.branch (.leaf ⟨4246,3648,-4455,1206,-1593⟩) (.leaf ⟨4248,3783,-4442,1121,-1593⟩) (.leaf ⟨4241,3714,-4437,1192,-1625⟩) (.leaf ⟨4244,3849,-4422,1108,-1625⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012120 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4200,1912,-4246,2504,-1777⟩) (.leaf ⟨4203,2043,-4282,2389,-1762⟩) (.leaf ⟨4196,1987,-4249,2458,-1799⟩) (.leaf ⟨4199,2116,-4282,2346,-1784⟩)) (.branch (.leaf ⟨4206,2175,-4315,2278,-1746⟩) (.leaf ⟨4209,2307,-4344,2171,-1733⟩) (.leaf ⟨4202,2246,-4312,2238,-1770⟩) (.leaf ⟨4205,2376,-4338,2135,-1757⟩)) (.branch (.leaf ⟨4192,2056,-4247,2414,-1820⟩) (.leaf ⟨4195,2183,-4277,2305,-1806⟩) (.leaf ⟨4188,2119,-4239,2372,-1843⟩) (.leaf ⟨4191,2244,-4267,2266,-1829⟩)) (.branch (.leaf ⟨4198,2311,-4304,2200,-1793⟩) (.leaf ⟨4200,2439,-4327,2102,-1781⟩) (.leaf ⟨4193,2370,-4291,2167,-1817⟩) (.leaf ⟨4196,2496,-4312,2069,-1806⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012121 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4212,2439,-4369,2069,-1720⟩) (.leaf ⟨4215,2571,-4390,1969,-1708⟩) (.leaf ⟨4208,2506,-4360,2035,-1745⟩) (.leaf ⟨4210,2637,-4379,1940,-1734⟩)) (.branch (.leaf ⟨4217,2704,-4408,1875,-1697⟩) (.leaf ⟨4220,2837,-4421,1781,-1688⟩) (.leaf ⟨4213,2768,-4395,1846,-1724⟩) (.leaf ⟨4215,2899,-4406,1757,-1715⟩)) (.branch (.leaf ⟨4203,2567,-4347,2005,-1770⟩) (.leaf ⟨4206,2696,-4364,1911,-1760⟩) (.leaf ⟨4199,2622,-4330,1975,-1795⟩) (.leaf ⟨4201,2749,-4344,1885,-1786⟩)) (.branch (.leaf ⟨4208,2825,-4377,1821,-1751⟩) (.leaf ⟨4211,2955,-4387,1733,-1743⟩) (.leaf ⟨4204,2877,-4356,1797,-1778⟩) (.leaf ⟨4206,3005,-4363,1711,-1771⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012122 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4183,2177,-4227,2334,-1865⟩) (.leaf ⟨4186,2300,-4252,2232,-1853⟩) (.leaf ⟨4179,2229,-4211,2297,-1888⟩) (.leaf ⟨4182,2350,-4234,2198,-1877⟩)) (.branch (.leaf ⟨4189,2423,-4274,2134,-1841⟩) (.leaf ⟨4192,2547,-4293,2039,-1831⟩) (.leaf ⟨4184,2471,-4253,2104,-1866⟩) (.leaf ⟨4187,2593,-4270,2012,-1856⟩)) (.branch (.leaf ⟨4175,2275,-4190,2262,-1912⟩) (.leaf ⟨4177,2394,-4211,2167,-1901⟩) (.leaf ⟨4170,2318,-4167,2231,-1936⟩) (.leaf ⟨4173,2435,-4185,2137,-1926⟩)) (.branch (.leaf ⟨4180,2514,-4228,2075,-1891⟩) (.leaf ⟨4182,2635,-4243,1987,-1882⟩) (.leaf ⟨4175,2553,-4200,2049,-1916⟩) (.leaf ⟨4178,2671,-4213,1962,-1908⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012123 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4194,2672,-4308,1949,-1821⟩) (.leaf ⟨4197,2797,-4321,1860,-1813⟩) (.leaf ⟨4190,2716,-4283,1923,-1848⟩) (.leaf ⟨4192,2840,-4294,1838,-1840⟩)) (.branch (.leaf ⟨4199,2923,-4330,1775,-1805⟩) (.leaf ⟨4202,3049,-4336,1691,-1799⟩) (.leaf ⟨4195,2964,-4301,1754,-1833⟩) (.leaf ⟨4197,3089,-4305,1673,-1827⟩)) (.branch (.leaf ⟨4185,2756,-4254,1900,-1874⟩) (.leaf ⟨4187,2877,-4263,1818,-1867⟩) (.leaf ⟨4180,2790,-4223,1879,-1901⟩) (.leaf ⟨4182,2910,-4230,1798,-1894⟩)) (.branch (.leaf ⟨4190,3000,-4269,1736,-1861⟩) (.leaf ⟨4192,3123,-4271,1656,-1855⟩) (.leaf ⟨4185,3031,-4234,1718,-1888⟩) (.leaf ⟨4187,3153,-4235,1641,-1884⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012130 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4222,2970,-4432,1691,-1680⟩) (.leaf ⟨4225,3104,-4438,1602,-1673⟩) (.leaf ⟨4218,3031,-4415,1668,-1708⟩) (.leaf ⟨4220,3163,-4419,1582,-1702⟩)) (.branch (.leaf ⟨4227,3237,-4441,1515,-1667⟩) (.leaf ⟨4230,3371,-4440,1429,-1663⟩) (.leaf ⟨4223,3295,-4420,1496,-1697⟩) (.leaf ⟨4225,3428,-4418,1413,-1693⟩)) (.branch (.leaf ⟨4213,3085,-4393,1647,-1736⟩) (.leaf ⟨4216,3215,-4396,1562,-1731⟩) (.leaf ⟨4209,3133,-4368,1627,-1765⟩) (.leaf ⟨4211,3262,-4369,1545,-1760⟩)) (.branch (.leaf ⟨4218,3346,-4396,1479,-1726⟩) (.leaf ⟨4221,3478,-4391,1397,-1723⟩) (.leaf ⟨4214,3392,-4367,1463,-1756⟩) (.leaf ⟨4216,3522,-4361,1383,-1754⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012131 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4232,3505,-4436,1345,-1660⟩) (.leaf ⟨4235,3640,-4427,1261,-1658⟩) (.leaf ⟨4228,3560,-4412,1330,-1690⟩) (.leaf ⟨4230,3694,-4402,1248,-1689⟩)) (.branch (.leaf ⟨4237,3774,-4415,1179,-1657⟩) (.leaf ⟨4239,3908,-4399,1097,-1658⟩) (.leaf ⟨4232,3827,-4388,1168,-1689⟩) (.leaf ⟨4234,3960,-4371,1088,-1690⟩)) (.branch (.leaf ⟨4223,3609,-4384,1316,-1721⟩) (.leaf ⟨4225,3741,-4373,1237,-1721⟩) (.leaf ⟨4218,3652,-4352,1305,-1752⟩) (.leaf ⟨4220,3783,-4340,1226,-1752⟩)) (.branch (.leaf ⟨4227,3874,-4358,1158,-1721⟩) (.leaf ⟨4229,4006,-4339,1079,-1723⟩) (.leaf ⟨4222,3915,-4324,1149,-1753⟩) (.leaf ⟨4225,4046,-4304,1071,-1756⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012132 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4204,3176,-4339,1609,-1794⟩) (.leaf ⟨4206,3304,-4338,1529,-1789⟩) (.leaf ⟨4199,3214,-4306,1593,-1822⟩) (.leaf ⟨4202,3340,-4304,1514,-1819⟩)) (.branch (.leaf ⟨4209,3432,-4335,1449,-1786⟩) (.leaf ⟨4211,3561,-4328,1371,-1784⟩) (.leaf ⟨4204,3467,-4299,1437,-1816⟩) (.leaf ⟨4206,3594,-4291,1360,-1815⟩)) (.branch (.leaf ⟨4194,3247,-4271,1578,-1851⟩) (.leaf ⟨4197,3372,-4268,1501,-1848⟩) (.leaf ⟨4189,3275,-4233,1565,-1880⟩) (.leaf ⟨4192,3399,-4228,1489,-1877⟩)) (.branch (.leaf ⟨4199,3497,-4261,1425,-1846⟩) (.leaf ⟨4201,3623,-4252,1350,-1845⟩) (.leaf ⟨4194,3523,-4221,1415,-1876⟩) (.leaf ⟨4196,3647,-4210,1342,-1875⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012133 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4213,3690,-4317,1294,-1783⟩) (.leaf ⟨4215,3820,-4304,1217,-1784⟩) (.leaf ⟨4208,3722,-4280,1284,-1814⟩) (.leaf ⟨4210,3851,-4265,1209,-1815⟩)) (.branch (.leaf ⟨4217,3950,-4287,1141,-1785⟩) (.leaf ⟨4220,4080,-4266,1065,-1788⟩) (.leaf ⟨4212,3980,-4246,1134,-1817⟩) (.leaf ⟨4215,4109,-4225,1060,-1820⟩)) (.branch (.leaf ⟨4203,3750,-4239,1276,-1845⟩) (.leaf ⟨4205,3877,-4223,1202,-1847⟩) (.leaf ⟨4198,3773,-4196,1269,-1876⟩) (.leaf ⟨4200,3899,-4179,1196,-1878⟩)) (.branch (.leaf ⟨4207,4005,-4204,1129,-1849⟩) (.leaf ⟨4209,4133,-4181,1055,-1853⟩) (.leaf ⟨4202,4026,-4159,1124,-1881⟩) (.leaf ⟨4204,4153,-4136,1052,-1885⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012200 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4112,582,-3484,4555,-2148⟩) (.leaf ⟨4117,689,-3548,4338,-2140⟩) (.leaf ⟨4109,650,-3500,4459,-2160⟩) (.leaf ⟨4114,756,-3561,4244,-2153⟩)) (.branch (.leaf ⟨4121,798,-3609,4135,-2130⟩) (.leaf ⟨4125,906,-3667,3938,-2119⟩) (.leaf ⟨4118,862,-3618,4043,-2144⟩) (.leaf ⟨4122,968,-3672,3851,-2133⟩)) (.branch (.leaf ⟨4106,714,-3512,4362,-2173⟩) (.leaf ⟨4110,817,-3569,4157,-2166⟩) (.leaf ⟨4103,774,-3518,4265,-2187⟩) (.leaf ⟨4107,874,-3571,4064,-2181⟩)) (.branch (.leaf ⟨4114,921,-3622,3960,-2158⟩) (.leaf ⟨4118,1025,-3673,3771,-2148⟩) (.leaf ⟨4111,976,-3622,3870,-2173⟩) (.leaf ⟨4114,1077,-3669,3693,-2164⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012201 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4129,1016,-3722,3751,-2107⟩) (.leaf ⟨4133,1125,-3773,3573,-2095⟩) (.leaf ⟨4125,1075,-3723,3674,-2122⟩) (.leaf ⟨4129,1182,-3771,3500,-2111⟩)) (.branch (.leaf ⟨4136,1235,-3821,3409,-2082⟩) (.leaf ⟨4139,1345,-3866,3255,-2069⟩) (.leaf ⟨4132,1289,-3816,3341,-2099⟩) (.leaf ⟨4135,1397,-3858,3191,-2086⟩)) (.branch (.leaf ⟨4121,1129,-3721,3598,-2138⟩) (.leaf ⟨4125,1234,-3765,3429,-2127⟩) (.leaf ⟨4117,1180,-3714,3524,-2155⟩) (.leaf ⟨4121,1282,-3756,3360,-2145⟩)) (.branch (.leaf ⟨4128,1339,-3807,3274,-2116⟩) (.leaf ⟨4131,1445,-3846,3129,-2105⟩) (.leaf ⟨4124,1385,-3795,3210,-2134⟩) (.leaf ⟨4127,1488,-3831,3070,-2123⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012202 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4099,828,-3520,4176,-2201⟩) (.leaf ⟨4103,927,-3570,3978,-2195⟩) (.leaf ⟨4096,879,-3518,4080,-2217⟩) (.leaf ⟨4099,976,-3564,3894,-2211⟩)) (.branch (.leaf ⟨4107,1026,-3617,3789,-2188⟩) (.leaf ⟨4110,1126,-3661,3616,-2180⟩) (.leaf ⟨4103,1073,-3609,3710,-2205⟩) (.leaf ⟨4106,1170,-3650,3542,-2197⟩)) (.branch (.leaf ⟨4092,926,-3511,3994,-2232⟩) (.leaf ⟨4095,1020,-3555,3812,-2227⟩) (.leaf ⟨4088,969,-3502,3909,-2249⟩) (.leaf ⟨4091,1061,-3543,3732,-2244⟩)) (.branch (.leaf ⟨4099,1115,-3597,3633,-2222⟩) (.leaf ⟨4102,1210,-3635,3469,-2215⟩) (.leaf ⟨4094,1154,-3582,3564,-2239⟩) (.leaf ⟨4098,1247,-3618,3400,-2233⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012203 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4113,1226,-3703,3452,-2172⟩) (.leaf ⟨4117,1326,-3742,3293,-2162⟩) (.leaf ⟨4109,1268,-3689,3383,-2189⟩) (.leaf ⟨4112,1366,-3725,3234,-2181⟩)) (.branch (.leaf ⟨4120,1427,-3778,3149,-2153⟩) (.leaf ⟨4123,1528,-3812,3013,-2142⟩) (.leaf ⟨4115,1465,-3759,3094,-2171⟩) (.leaf ⟨4118,1564,-3791,2962,-2162⟩)) (.branch (.leaf ⟨4105,1306,-3672,3316,-2207⟩) (.leaf ⟨4108,1402,-3706,3172,-2199⟩) (.leaf ⟨4101,1341,-3652,3252,-2226⟩) (.leaf ⟨4103,1436,-3684,3117,-2219⟩)) (.branch (.leaf ⟨4111,1499,-3737,3037,-2191⟩) (.leaf ⟨4114,1597,-3767,2911,-2182⟩) (.leaf ⟨4106,1531,-3713,2987,-2211⟩) (.leaf ⟨4109,1626,-3741,2865,-2202⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012210 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4143,1455,-3908,3105,-2056⟩) (.leaf ⟨4146,1566,-3947,2968,-2042⟩) (.leaf ⟨4138,1505,-3897,3050,-2074⟩) (.leaf ⟨4142,1614,-3934,2913,-2062⟩)) (.branch (.leaf ⟨4149,1677,-3983,2839,-2029⟩) (.leaf ⟨4152,1789,-4016,2717,-2016⟩) (.leaf ⟨4144,1723,-3967,2792,-2049⟩) (.leaf ⟨4147,1832,-3997,2674,-2037⟩)) (.branch (.leaf ⟨4134,1551,-3883,2993,-2093⟩) (.leaf ⟨4137,1657,-3916,2864,-2081⟩) (.leaf ⟨4130,1592,-3865,2938,-2112⟩) (.leaf ⟨4133,1696,-3896,2814,-2101⟩)) (.branch (.leaf ⟨4140,1764,-3947,2743,-2070⟩) (.leaf ⟨4143,1871,-3975,2630,-2058⟩) (.leaf ⟨4136,1801,-3924,2697,-2091⟩) (.leaf ⟨4138,1907,-3950,2590,-2080⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012211 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4155,1901,-4047,2602,-2004⟩) (.leaf ⟨4157,2014,-4074,2496,-1992⟩) (.leaf ⟨4150,1942,-4025,2562,-2026⟩) (.leaf ⟨4153,2053,-4050,2457,-2014⟩)) (.branch (.leaf ⟨4160,2127,-4099,2392,-1981⟩) (.leaf ⟨4163,2241,-4120,2294,-1970⟩) (.leaf ⟨4156,2164,-4073,2357,-2004⟩) (.leaf ⟨4158,2276,-4092,2263,-1994⟩)) (.branch (.leaf ⟨4146,1979,-4001,2522,-2047⟩) (.leaf ⟨4148,2088,-4024,2423,-2037⟩) (.leaf ⟨4141,2013,-3974,2486,-2070⟩) (.leaf ⟨4144,2120,-3995,2388,-2060⟩)) (.branch (.leaf ⟨4151,2198,-4044,2326,-2027⟩) (.leaf ⟨4153,2308,-4062,2235,-2018⟩) (.leaf ⟨4146,2227,-4013,2296,-2050⟩) (.leaf ⟨4149,2336,-4029,2206,-2042⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012212 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4125,1630,-3844,2889,-2132⟩) (.leaf ⟨4128,1732,-3872,2769,-2122⟩) (.leaf ⟨4121,1664,-3820,2839,-2152⟩) (.leaf ⟨4124,1764,-3846,2724,-2143⟩)) (.branch (.leaf ⟨4131,1835,-3899,2657,-2112⟩) (.leaf ⟨4134,1939,-3923,2551,-2102⟩) (.leaf ⟨4126,1865,-3871,2618,-2133⟩) (.leaf ⟨4129,1967,-3893,2516,-2124⟩)) (.branch (.leaf ⟨4116,1695,-3794,2795,-2173⟩) (.leaf ⟨4119,1793,-3818,2684,-2164⟩) (.leaf ⟨4112,1723,-3766,2751,-2194⟩) (.leaf ⟨4114,1820,-3788,2646,-2186⟩)) (.branch (.leaf ⟨4122,1893,-3841,2579,-2155⟩) (.leaf ⟨4124,1993,-3861,2483,-2146⟩) (.leaf ⟨4117,1917,-3809,2545,-2177⟩) (.leaf ⟨4120,2016,-3828,2450,-2169⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012213 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4136,2043,-3944,2453,-2092⟩) (.leaf ⟨4139,2148,-3963,2357,-2083⟩) (.leaf ⟨4132,2070,-3912,2419,-2115⟩) (.leaf ⟨4134,2173,-3930,2329,-2106⟩)) (.branch (.leaf ⟨4141,2254,-3980,2268,-2074⟩) (.leaf ⟨4144,2361,-3994,2182,-2066⟩) (.leaf ⟨4136,2278,-3945,2242,-2098⟩) (.leaf ⟨4139,2383,-3958,2158,-2090⟩)) (.branch (.leaf ⟨4127,2094,-3879,2389,-2138⟩) (.leaf ⟨4129,2196,-3895,2302,-2130⟩) (.leaf ⟨4122,2116,-3844,2361,-2161⟩) (.leaf ⟨4124,2216,-3859,2276,-2153⟩)) (.branch (.leaf ⟨4132,2299,-3909,2217,-2122⟩) (.leaf ⟨4134,2402,-3920,2136,-2115⟩) (.leaf ⟨4127,2317,-3871,2194,-2146⟩) (.leaf ⟨4129,2419,-3881,2116,-2140⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012220 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4084,1009,-3489,3827,-2266⟩) (.leaf ⟨4087,1099,-3528,3655,-2262⟩) (.leaf ⟨4080,1045,-3473,3748,-2283⟩) (.leaf ⟨4083,1134,-3510,3580,-2280⟩)) (.branch (.leaf ⟨4090,1190,-3564,3492,-2257⟩) (.leaf ⟨4093,1281,-3598,3339,-2251⟩) (.leaf ⟨4086,1223,-3544,3423,-2276⟩) (.leaf ⟨4089,1313,-3576,3275,-2271⟩)) (.branch (.leaf ⟨4075,1079,-3455,3678,-2301⟩) (.leaf ⟨4079,1166,-3490,3509,-2298⟩) (.leaf ⟨4071,1110,-3435,3604,-2319⟩) (.leaf ⟨4074,1195,-3467,3446,-2317⟩)) (.branch (.leaf ⟨4082,1253,-3522,3357,-2295⟩) (.leaf ⟨4084,1341,-3552,3219,-2290⟩) (.leaf ⟨4077,1281,-3498,3299,-2314⟩) (.leaf ⟨4080,1367,-3526,3161,-2310⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012221 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4096,1373,-3630,3195,-2245⟩) (.leaf ⟨4099,1466,-3659,3061,-2238⟩) (.leaf ⟨4092,1403,-3606,3136,-2265⟩) (.leaf ⟨4094,1494,-3633,3011,-2258⟩)) (.branch (.leaf ⟨4102,1559,-3687,2935,-2231⟩) (.leaf ⟨4104,1653,-3712,2821,-2223⟩) (.leaf ⟨4097,1585,-3659,2890,-2251⟩) (.leaf ⟨4100,1678,-3683,2777,-2244⟩)) (.branch (.leaf ⟨4087,1430,-3580,3085,-2285⟩) (.leaf ⟨4090,1519,-3605,2960,-2279⟩) (.leaf ⟨4083,1454,-3552,3032,-2305⟩) (.leaf ⟨4085,1542,-3576,2916,-2299⟩)) (.branch (.leaf ⟨4093,1609,-3629,2844,-2272⟩) (.leaf ⟨4095,1700,-3652,2738,-2265⟩) (.leaf ⟨4088,1631,-3599,2804,-2293⟩) (.leaf ⟨4090,1720,-3619,2702,-2287⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012222 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4067,1138,-3413,3534,-2338⟩) (.leaf ⟨4070,1222,-3444,3381,-2336⟩) (.leaf ⟨4062,1164,-3390,3473,-2357⟩) (.leaf ⟨4065,1246,-3418,3325,-2356⟩)) (.branch (.leaf ⟨4073,1306,-3472,3239,-2334⟩) (.leaf ⟨4075,1391,-3498,3110,-2330⟩) (.leaf ⟨4068,1329,-3445,3186,-2353⟩) (.leaf ⟨4071,1413,-3470,3058,-2350⟩)) (.branch (.leaf ⟨4058,1188,-3365,3410,-2377⟩) (.leaf ⟨4061,1269,-3392,3266,-2376⟩) (.leaf ⟨4054,1211,-3339,3350,-2397⟩) (.leaf ⟨4056,1290,-3364,3215,-2396⟩)) (.branch (.leaf ⟨4063,1351,-3417,3137,-2374⟩) (.leaf ⟨4066,1433,-3440,3013,-2371⟩) (.leaf ⟨4059,1370,-3388,3086,-2394⟩) (.leaf ⟨4062,1451,-3410,2967,-2392⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012223 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4078,1477,-3523,2986,-2325⟩) (.leaf ⟨4081,1563,-3546,2870,-2320⟩) (.leaf ⟨4073,1497,-3493,2942,-2346⟩) (.leaf ⟨4076,1582,-3514,2831,-2341⟩)) (.branch (.leaf ⟨4083,1650,-3567,2766,-2315⟩) (.leaf ⟨4086,1738,-3586,2665,-2309⟩) (.leaf ⟨4079,1668,-3534,2727,-2336⟩) (.leaf ⟨4081,1755,-3552,2632,-2331⟩)) (.branch (.leaf ⟨4069,1516,-3462,2898,-2367⟩) (.leaf ⟨4071,1600,-3482,2794,-2362⟩) (.leaf ⟨4064,1533,-3430,2859,-2388⟩) (.leaf ⟨4067,1616,-3449,2756,-2384⟩)) (.branch (.leaf ⟨4074,1684,-3500,2693,-2358⟩) (.leaf ⟨4076,1770,-3517,2602,-2352⟩) (.leaf ⟨4069,1699,-3466,2662,-2379⟩) (.leaf ⟨4071,1784,-3482,2574,-2374⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012230 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4107,1748,-3736,2711,-2215⟩) (.leaf ⟨4110,1843,-3757,2608,-2207⟩) (.leaf ⟨4102,1771,-3704,2674,-2237⟩) (.leaf ⟨4105,1865,-3724,2574,-2229⟩)) (.branch (.leaf ⟨4112,1940,-3776,2513,-2200⟩) (.leaf ⟨4115,2037,-3793,2420,-2192⟩) (.leaf ⟨4107,1960,-3742,2482,-2222⟩) (.leaf ⟨4110,2055,-3757,2393,-2215⟩)) (.branch (.leaf ⟨4098,1792,-3672,2636,-2259⟩) (.leaf ⟨4100,1884,-3690,2542,-2252⟩) (.leaf ⟨4093,1810,-3638,2603,-2281⟩) (.leaf ⟨4095,1901,-3655,2513,-2274⟩)) (.branch (.leaf ⟨4103,1977,-3706,2452,-2245⟩) (.leaf ⟨4105,2072,-3720,2367,-2238⟩) (.leaf ⟨4098,1993,-3670,2425,-2267⟩) (.leaf ⟨4100,2086,-3683,2344,-2261⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012231 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4117,2135,-3808,2335,-2184⟩) (.leaf ⟨4119,2234,-3821,2253,-2177⟩) (.leaf ⟨4112,2152,-3771,2310,-2208⟩) (.leaf ⟨4115,2249,-3783,2229,-2201⟩)) (.branch (.leaf ⟨4122,2333,-3832,2173,-2171⟩) (.leaf ⟨4124,2434,-3841,2097,-2164⟩) (.leaf ⟨4117,2348,-3792,2153,-2195⟩) (.leaf ⟨4119,2447,-3800,2080,-2189⟩)) (.branch (.leaf ⟨4107,2167,-3733,2287,-2231⟩) (.leaf ⟨4110,2263,-3743,2209,-2225⟩) (.leaf ⟨4102,2180,-3694,2266,-2255⟩) (.leaf ⟨4105,2275,-3703,2190,-2249⟩)) (.branch (.leaf ⟨4112,2360,-3752,2135,-2219⟩) (.leaf ⟨4114,2458,-3758,2063,-2214⟩) (.leaf ⟨4107,2371,-3711,2118,-2243⟩) (.leaf ⟨4109,2468,-3716,2048,-2238⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012232 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4088,1827,-3603,2572,-2303⟩) (.leaf ⟨4091,1917,-3619,2483,-2296⟩) (.leaf ⟨4083,1843,-3568,2543,-2325⟩) (.leaf ⟨4086,1931,-3582,2457,-2319⟩)) (.branch (.leaf ⟨4093,2008,-3633,2400,-2290⟩) (.leaf ⟨4095,2099,-3645,2321,-2284⟩) (.leaf ⟨4088,2021,-3595,2377,-2313⟩) (.leaf ⟨4090,2111,-3606,2300,-2307⟩)) (.branch (.leaf ⟨4079,1856,-3532,2514,-2347⟩) (.leaf ⟨4081,1944,-3545,2432,-2342⟩) (.leaf ⟨4074,1869,-3496,2488,-2369⟩) (.leaf ⟨4076,1955,-3508,2410,-2364⟩)) (.branch (.leaf ⟨4083,2032,-3557,2355,-2336⟩) (.leaf ⟨4086,2121,-3567,2280,-2331⟩) (.leaf ⟨4078,2042,-3519,2335,-2359⟩) (.leaf ⟨4081,2130,-3527,2262,-2354⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012233 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4098,2192,-3655,2244,-2278⟩) (.leaf ⟨4100,2286,-3663,2172,-2273⟩) (.leaf ⟨4093,2203,-3615,2226,-2302⟩) (.leaf ⟨4095,2295,-3622,2156,-2297⟩)) (.branch (.leaf ⟨4102,2380,-3669,2102,-2268⟩) (.leaf ⟨4104,2476,-3674,2034,-2263⟩) (.leaf ⟨4097,2388,-3628,2088,-2292⟩) (.leaf ⟨4099,2483,-3631,2021,-2288⟩)) (.branch (.leaf ⟨4088,2212,-3575,2209,-2326⟩) (.leaf ⟨4090,2303,-3581,2140,-2321⟩) (.leaf ⟨4083,2220,-3535,2193,-2349⟩) (.leaf ⟨4085,2310,-3540,2126,-2345⟩)) (.branch (.leaf ⟨4092,2395,-3586,2074,-2316⟩) (.leaf ⟨4094,2489,-3588,2010,-2312⟩) (.leaf ⟨4087,2401,-3544,2062,-2340⟩) (.leaf ⟨4089,2493,-3545,1999,-2337⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012300 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4165,2355,-4139,2201,-1960⟩) (.leaf ⟨4168,2471,-4156,2111,-1950⟩) (.leaf ⟨4161,2389,-4110,2172,-1984⟩) (.leaf ⟨4163,2502,-4124,2086,-1975⟩)) (.branch (.leaf ⟨4170,2587,-4169,2025,-1942⟩) (.leaf ⟨4173,2703,-4180,1940,-1934⟩) (.leaf ⟨4166,2617,-4136,2001,-1967⟩) (.leaf ⟨4168,2732,-4145,1920,-1960⟩)) (.branch (.leaf ⟨4156,2419,-4077,2146,-2009⟩) (.leaf ⟨4158,2531,-4090,2062,-2001⟩) (.leaf ⟨4151,2445,-4043,2122,-2033⟩) (.leaf ⟨4153,2555,-4054,2041,-2026⟩)) (.branch (.leaf ⟨4161,2643,-4100,1980,-1993⟩) (.leaf ⟨4163,2757,-4108,1901,-1987⟩) (.leaf ⟨4156,2666,-4062,1960,-2019⟩) (.leaf ⟨4158,2778,-4069,1884,-2013⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012301 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4175,2821,-4188,1860,-1927⟩) (.leaf ⟨4178,2940,-4194,1780,-1921⟩) (.leaf ⟨4170,2848,-4152,1841,-1954⟩) (.leaf ⟨4173,2965,-4155,1764,-1949⟩)) (.branch (.leaf ⟨4180,3059,-4196,1703,-1916⟩) (.leaf ⟨4182,3179,-4196,1627,-1912⟩) (.leaf ⟨4175,3082,-4157,1688,-1944⟩) (.leaf ⟨4177,3201,-4155,1614,-1940⟩)) (.branch (.leaf ⟨4165,2871,-4113,1825,-1981⟩) (.leaf ⟨4168,2986,-4115,1749,-1976⟩) (.leaf ⟨4160,2891,-4072,1809,-2008⟩) (.leaf ⟨4163,3005,-4073,1735,-2003⟩)) (.branch (.leaf ⟨4170,3103,-4115,1675,-1972⟩) (.leaf ⟨4172,3220,-4112,1603,-1969⟩) (.leaf ⟨4165,3120,-4072,1663,-2000⟩) (.leaf ⟨4167,3236,-4068,1592,-1997⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012302 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4146,2468,-4006,2100,-2058⟩) (.leaf ⟨4149,2577,-4016,2019,-2051⟩) (.leaf ⟨4141,2489,-3968,2079,-2083⟩) (.leaf ⟨4144,2596,-3977,2000,-2077⟩)) (.branch (.leaf ⟨4151,2687,-4023,1942,-2045⟩) (.leaf ⟨4153,2797,-4028,1868,-2039⟩) (.leaf ⟨4146,2704,-3982,1926,-2071⟩) (.leaf ⟨4148,2813,-3986,1853,-2066⟩)) (.branch (.leaf ⟨4136,2507,-3929,2059,-2108⟩) (.leaf ⟨4139,2612,-3936,1983,-2102⟩) (.leaf ⟨4131,2522,-3889,2041,-2133⟩) (.leaf ⟨4134,2627,-3894,1967,-2128⟩)) (.branch (.leaf ⟨4141,2719,-3941,1910,-2097⟩) (.leaf ⟨4143,2826,-3943,1839,-2092⟩) (.leaf ⟨4136,2732,-3898,1896,-2123⟩) (.leaf ⟨4138,2838,-3899,1826,-2119⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012303 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4155,2908,-4030,1795,-2035⟩) (.leaf ⟨4158,3021,-4030,1722,-2031⟩) (.leaf ⟨4150,2923,-3987,1781,-2062⟩) (.leaf ⟨4153,3034,-3986,1711,-2058⟩)) (.branch (.leaf ⟨4160,3134,-4028,1652,-2028⟩) (.leaf ⟨4162,3248,-4022,1583,-2025⟩) (.leaf ⟨4155,3146,-3982,1642,-2055⟩) (.leaf ⟨4157,3259,-3976,1574,-2054⟩)) (.branch (.leaf ⟨4145,2935,-3943,1769,-2088⟩) (.leaf ⟨4147,3045,-3941,1701,-2085⟩) (.leaf ⟨4140,2945,-3898,1758,-2115⟩) (.leaf ⟨4142,3053,-3895,1691,-2113⟩)) (.branch (.leaf ⟨4150,3155,-3936,1633,-2083⟩) (.leaf ⟨4152,3267,-3929,1566,-2082⟩) (.leaf ⟨4144,3163,-3889,1625,-2111⟩) (.leaf ⟨4146,3273,-3881,1560,-2110⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012310 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4184,3300,-4193,1553,-1909⟩) (.leaf ⟨4187,3422,-4187,1478,-1907⟩) (.leaf ⟨4179,3321,-4151,1541,-1938⟩) (.leaf ⟨4182,3441,-4143,1469,-1936⟩)) (.branch (.leaf ⟨4189,3544,-4178,1406,-1906⟩) (.leaf ⟨4191,3668,-4166,1334,-1906⟩) (.leaf ⟨4184,3562,-4133,1398,-1935⟩) (.leaf ⟨4186,3684,-4121,1327,-1936⟩)) (.branch (.leaf ⟨4174,3338,-4107,1531,-1967⟩) (.leaf ⟨4176,3457,-4098,1461,-1965⟩) (.leaf ⟨4169,3352,-4061,1522,-1995⟩) (.leaf ⟨4171,3470,-4052,1453,-1995⟩)) (.branch (.leaf ⟨4179,3577,-4087,1390,-1965⟩) (.leaf ⟨4181,3698,-4073,1321,-1966⟩) (.leaf ⟨4173,3588,-4040,1384,-1995⟩) (.leaf ⟨4175,3708,-4025,1316,-1996⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012311 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4193,3792,-4151,1262,-1907⟩) (.leaf ⟨4195,3917,-4133,1191,-1909⟩) (.leaf ⟨4188,3807,-4105,1256,-1937⟩) (.leaf ⟨4190,3931,-4086,1186,-1940⟩)) (.branch (.leaf ⟨4197,4042,-4112,1120,-1912⟩) (.leaf ⟨4199,4169,-4088,1049,-1917⟩) (.leaf ⟨4192,4055,-4064,1116,-1944⟩) (.leaf ⟨4194,4180,-4039,1047,-1949⟩)) (.branch (.leaf ⟨4183,3819,-4057,1251,-1968⟩) (.leaf ⟨4185,3942,-4037,1183,-1971⟩) (.leaf ⟨4177,3828,-4007,1248,-1998⟩) (.leaf ⟨4179,3949,-3987,1180,-2002⟩)) (.branch (.leaf ⟨4187,4065,-4014,1114,-1975⟩) (.leaf ⟨4189,4189,-3989,1045,-1980⟩) (.leaf ⟨4181,4071,-3964,1112,-2006⟩) (.leaf ⟨4183,4194,-3937,1044,-2012⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012312 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4164,3364,-4015,1514,-2024⟩) (.leaf ⟨4166,3480,-4004,1446,-2024⟩) (.leaf ⟨4159,3373,-3967,1507,-2053⟩) (.leaf ⟨4161,3488,-3956,1440,-2053⟩)) (.branch (.leaf ⟨4168,3597,-3991,1378,-2024⟩) (.leaf ⟨4170,3715,-3976,1311,-2026⟩) (.leaf ⟨4163,3603,-3942,1373,-2054⟩) (.leaf ⟨4165,3720,-3926,1307,-2056⟩)) (.branch (.leaf ⟨4154,3379,-3919,1500,-2081⟩) (.leaf ⟨4156,3493,-3907,1434,-2081⟩) (.leaf ⟨4148,3384,-3870,1495,-2109⟩) (.leaf ⟨4150,3496,-3857,1430,-2110⟩)) (.branch (.leaf ⟨4158,3607,-3892,1369,-2083⟩) (.leaf ⟨4160,3723,-3875,1304,-2085⟩) (.leaf ⟨4152,3610,-3842,1366,-2112⟩) (.leaf ⟨4154,3724,-3824,1302,-2115⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012313 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4172,3834,-3957,1244,-2029⟩) (.leaf ⟨4174,3954,-3936,1177,-2032⟩) (.leaf ⟨4167,3838,-3906,1241,-2059⟩) (.leaf ⟨4169,3956,-3884,1176,-2063⟩)) (.leaf ⟨4249,4136,-3872,1065,-2055⟩) (.branch (.leaf ⟨4162,3839,-3855,1239,-2088⟩) (.leaf ⟨4163,3957,-3832,1174,-2093⟩) (.leaf ⟨4156,3839,-3803,1238,-2118⟩) (.leaf ⟨4158,3955,-3779,1174,-2123⟩)) (.leaf ⟨4239,4133,-3766,1068,-2116⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012320 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4126,2536,-3847,2024,-2159⟩) (.leaf ⟨4129,2639,-3852,1952,-2153⟩) (.leaf ⟨4121,2548,-3805,2008,-2184⟩) (.leaf ⟨4124,2649,-3809,1938,-2179⟩)) (.branch (.leaf ⟨4131,2742,-3854,1883,-2149⟩) (.leaf ⟨4133,2847,-3854,1815,-2145⟩) (.leaf ⟨4126,2751,-3810,1871,-2175⟩) (.leaf ⟨4128,2855,-3809,1804,-2171⟩)) (.branch (.leaf ⟨4116,2557,-3763,1994,-2209⟩) (.leaf ⟨4119,2658,-3765,1926,-2204⟩) (.leaf ⟨4111,2566,-3720,1981,-2234⟩) (.leaf ⟨4114,2665,-3721,1914,-2230⟩)) (.branch (.leaf ⟨4121,2759,-3765,1859,-2201⟩) (.leaf ⟨4123,2861,-3764,1795,-2198⟩) (.leaf ⟨4116,2765,-3720,1849,-2226⟩) (.leaf ⟨4118,2866,-3718,1786,-2224⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012321 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4135,2953,-3852,1748,-2142⟩) (.leaf ⟨4137,3060,-3848,1682,-2140⟩) (.leaf ⟨4130,2960,-3806,1739,-2169⟩) (.leaf ⟨4132,3065,-3801,1675,-2167⟩)) (.branch (.leaf ⟨4139,3168,-3841,1618,-2138⟩) (.leaf ⟨4141,3277,-3832,1553,-2137⟩) (.leaf ⟨4134,3172,-3793,1611,-2166⟩) (.leaf ⟨4136,3279,-3784,1548,-2165⟩)) (.branch (.leaf ⟨4125,2964,-3760,1731,-2195⟩) (.leaf ⟨4127,3069,-3754,1667,-2194⟩) (.leaf ⟨4120,2968,-3713,1723,-2222⟩) (.leaf ⟨4122,3071,-3706,1661,-2220⟩)) (.branch (.leaf ⟨4129,3174,-3745,1605,-2193⟩) (.leaf ⟨4131,3281,-3735,1543,-2193⟩) (.leaf ⟨4124,3175,-3697,1600,-2220⟩) (.leaf ⟨4126,3280,-3686,1538,-2220⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012322 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4106,2573,-3676,1968,-2259⟩) (.leaf ⟨4108,2671,-3677,1904,-2255⟩) (.leaf ⟨4101,2578,-3633,1957,-2284⟩) (.leaf ⟨4103,2675,-3632,1894,-2280⟩)) (.branch (.leaf ⟨4111,2769,-3675,1840,-2252⟩) (.leaf ⟨4113,2869,-3672,1778,-2250⟩) (.leaf ⟨4105,2773,-3630,1832,-2278⟩) (.leaf ⟨4107,2871,-3626,1771,-2276⟩)) (.branch (.leaf ⟨4096,2583,-3589,1947,-2309⟩) (.leaf ⟨4098,2679,-3588,1885,-2306⟩) (.leaf ⟨4091,2587,-3545,1937,-2333⟩) (.leaf ⟨4093,2681,-3543,1877,-2331⟩)) (.branch (.leaf ⟨4100,2775,-3585,1824,-2303⟩) (.leaf ⟨4102,2873,-3580,1764,-2301⟩) (.leaf ⟨4095,2776,-3540,1817,-2329⟩) (.leaf ⟨4097,2873,-3534,1758,-2327⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012323 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4115,2970,-3666,1716,-2248⟩) (.leaf ⟨4117,3072,-3659,1655,-2247⟩) (.leaf ⟨4109,2971,-3619,1710,-2274⟩) (.leaf ⟨4111,3072,-3611,1650,-2274⟩)) (.branch (.leaf ⟨4119,3175,-3649,1595,-2247⟩) (.leaf ⟨4120,3279,-3637,1535,-2247⟩) (.leaf ⟨4113,3174,-3600,1591,-2274⟩) (.leaf ⟨4115,3276,-3588,1532,-2275⟩)) (.branch (.leaf ⟨4104,2971,-3573,1705,-2300⟩) (.leaf ⟨4106,3071,-3563,1646,-2300⟩) (.leaf ⟨4099,2970,-3526,1700,-2326⟩) (.leaf ⟨4101,3069,-3516,1642,-2326⟩)) (.branch (.leaf ⟨4108,3171,-3552,1587,-2300⟩) (.leaf ⟨4110,3273,-3539,1529,-2301⟩) (.leaf ⟨4103,3168,-3504,1584,-2327⟩) (.leaf ⟨4105,3269,-3490,1527,-2328⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013000 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4275,3382,-4452,1139,-1398⟩) (.leaf ⟨4278,3519,-4438,1043,-1396⟩) (.leaf ⟨4271,3488,-4459,1117,-1430⟩) (.leaf ⟨4274,3625,-4444,1023,-1429⟩)) (.branch (.leaf ⟨4280,3655,-4420,949,-1396⟩) (.leaf ⟨4282,3790,-4396,856,-1398⟩) (.leaf ⟨4276,3761,-4424,931,-1430⟩) (.leaf ⟨4278,3896,-4399,840,-1432⟩)) (.branch (.leaf ⟨4267,3588,-4461,1097,-1463⟩) (.leaf ⟨4270,3725,-4444,1005,-1462⟩) (.leaf ⟨4263,3682,-4459,1079,-1495⟩) (.leaf ⟨4266,3818,-4441,989,-1495⟩)) (.branch (.leaf ⟨4272,3861,-4423,915,-1464⟩) (.leaf ⟨4274,3995,-4397,826,-1467⟩) (.leaf ⟨4268,3953,-4418,901,-1497⟩) (.leaf ⟨4270,4087,-4391,813,-1501⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013001 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4285,3923,-4368,762,-1401⟩) (.leaf ⟨4287,4055,-4335,669,-1406⟩) (.leaf ⟨4281,4029,-4369,748,-1436⟩) (.leaf ⟨4283,4160,-4334,657,-1442⟩)) (.branch (.leaf ⟨4289,4184,-4296,577,-1413⟩) (.leaf ⟨4291,4311,-4253,486,-1421⟩) (.leaf ⟨4285,4290,-4295,567,-1449⟩) (.leaf ⟨4287,4417,-4250,477,-1458⟩)) (.branch (.leaf ⟨4277,4128,-4366,735,-1471⟩) (.leaf ⟨4279,4259,-4330,646,-1477⟩) (.leaf ⟨4272,4220,-4358,725,-1506⟩) (.leaf ⟨4274,4352,-4321,638,-1513⟩)) (.leaf ⟨4341,4500,-4262,405,-1488⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013002 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4259,3768,-4452,1063,-1528⟩) (.leaf ⟨4261,3904,-4432,976,-1529⟩) (.leaf ⟨4255,3847,-4440,1049,-1561⟩) (.leaf ⟨4257,3982,-4419,963,-1562⟩)) (.branch (.leaf ⟨4264,4039,-4408,889,-1532⟩) (.leaf ⟨4266,4173,-4380,802,-1536⟩) (.leaf ⟨4259,4117,-4394,878,-1566⟩) (.leaf ⟨4261,4251,-4365,794,-1571⟩)) (.branch (.leaf ⟨4250,3919,-4424,1037,-1594⟩) (.leaf ⟨4253,4054,-4402,952,-1596⟩) (.leaf ⟨4246,3984,-4403,1025,-1627⟩) (.leaf ⟨4248,4118,-4380,943,-1630⟩)) (.branch (.leaf ⟨4255,4188,-4376,869,-1600⟩) (.leaf ⟨4257,4322,-4345,786,-1605⟩) (.leaf ⟨4250,4252,-4353,861,-1634⟩) (.leaf ⟨4252,4385,-4321,779,-1640⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013003 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4268,4305,-4347,716,-1542⟩) (.leaf ⟨4270,4437,-4309,630,-1549⟩) (.leaf ⟨4264,4383,-4330,708,-1577⟩) (.leaf ⟨4266,4515,-4292,624,-1585⟩)) (.leaf ⟨4334,4671,-4234,473,-1577⟩) (.leaf ⟨4323,4553,-4279,581,-1621⟩) (.leaf ⟨4326,4814,-4190,473,-1651⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021110 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4025,629,-3061,4684,-2382⟩) (.leaf ⟨4028,702,-3098,4515,-2384⟩) (.leaf ⟨4021,659,-3045,4583,-2399⟩) (.leaf ⟨4024,730,-3081,4424,-2402⟩)) (.branch (.leaf ⟨4031,776,-3134,4330,-2389⟩) (.leaf ⟨4034,850,-3167,4139,-2396⟩) (.leaf ⟨4027,803,-3115,4247,-2407⟩) (.leaf ⟨4030,876,-3147,4063,-2414⟩)) (.branch (.leaf ⟨4017,686,-3029,4481,-2418⟩) (.leaf ⟨4020,757,-3062,4332,-2421⟩) (.outside) (.leaf ⟨4016,781,-3042,4239,-2440⟩)) (.branch (.leaf ⟨4023,828,-3094,4165,-2426⟩) (.leaf ⟨4026,899,-3125,3989,-2433⟩) (.leaf ⟨4019,851,-3073,4084,-2445⟩) (.leaf ⟨4022,921,-3102,3917,-2452⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021111 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4038,925,-3199,3944,-2403⟩) (.leaf ⟨4041,1001,-3230,3764,-2409⟩) (.leaf ⟨4033,949,-3177,3880,-2421⟩) (.leaf ⟨4036,1023,-3206,3705,-2427⟩)) (.branch (.leaf ⟨4043,1077,-3259,3602,-2412⟩) (.leaf ⟨4046,1154,-3286,3444,-2415⟩) (.leaf ⟨4039,1098,-3233,3539,-2432⟩) (.leaf ⟨4042,1174,-3259,3386,-2435⟩)) (.branch (.leaf ⟨4029,972,-3154,3812,-2440⟩) (.leaf ⟨4032,1045,-3181,3641,-2446⟩) (.leaf ⟨4025,992,-3130,3746,-2459⟩) (.leaf ⟨4027,1064,-3156,3587,-2465⟩)) (.branch (.leaf ⟨4035,1118,-3207,3480,-2452⟩) (.leaf ⟨4037,1193,-3232,3337,-2455⟩) (.leaf ⟨4030,1137,-3180,3430,-2471⟩) (.leaf ⟨4033,1210,-3203,3285,-2475⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021112 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨4011,804,-3021,4156,-2460⟩) (.outside) (.outside)) (.branch (.leaf ⟨4014,872,-3051,4011,-2464⟩) (.leaf ⟨4017,942,-3078,3853,-2470⟩) (.leaf ⟨4010,893,-3027,3930,-2485⟩) (.leaf ⟨4013,961,-3054,3783,-2491⟩)) (.outside) (.branch (.leaf ⟨4006,912,-3003,3849,-2507⟩) (.leaf ⟨4009,979,-3028,3713,-2512⟩) (.outside) (.leaf ⟨4004,996,-3003,3652,-2532⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021113 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4020,1012,-3104,3690,-2478⟩) (.leaf ⟨4023,1083,-3129,3530,-2485⟩) (.leaf ⟨4016,1030,-3079,3628,-2498⟩) (.leaf ⟨4018,1100,-3102,3481,-2504⟩)) (.branch (.leaf ⟨4026,1154,-3153,3378,-2491⟩) (.leaf ⟨4028,1226,-3175,3241,-2495⟩) (.leaf ⟨4021,1170,-3125,3333,-2510⟩) (.leaf ⟨4024,1241,-3146,3196,-2515⟩)) (.branch (.leaf ⟨4011,1047,-3052,3575,-2517⟩) (.leaf ⟨4014,1115,-3075,3428,-2524⟩) (.leaf ⟨4007,1063,-3025,3516,-2538⟩) (.leaf ⟨4010,1130,-3047,3377,-2545⟩)) (.branch (.leaf ⟨4017,1185,-3096,3286,-2531⟩) (.leaf ⟨4019,1255,-3116,3157,-2535⟩) (.leaf ⟨4012,1199,-3067,3246,-2550⟩) (.leaf ⟨4015,1268,-3086,3117,-2556⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030000 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4049,1231,-3311,3298,-2416⟩) (.leaf ⟨4052,1309,-3335,3163,-2416⟩) (.leaf ⟨4044,1250,-3283,3249,-2436⟩) (.leaf ⟨4047,1327,-3306,3118,-2437⟩)) (.branch (.leaf ⟨4054,1388,-3358,3042,-2415⟩) (.leaf ⟨4057,1468,-3379,2927,-2412⟩) (.leaf ⟨4050,1405,-3327,2998,-2436⟩) (.leaf ⟨4052,1484,-3347,2889,-2433⟩)) (.branch (.leaf ⟨4040,1268,-3255,3199,-2457⟩) (.leaf ⟨4043,1344,-3276,3072,-2457⟩) (.leaf ⟨4035,1284,-3225,3156,-2477⟩) (.leaf ⟨4038,1359,-3246,3033,-2478⟩)) (.branch (.leaf ⟨4045,1420,-3296,2959,-2456⟩) (.leaf ⟨4048,1498,-3315,2851,-2455⟩) (.leaf ⟨4040,1435,-3265,2923,-2477⟩) (.leaf ⟨4043,1511,-3282,2818,-2476⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030001 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4059,1549,-3398,2823,-2409⟩) (.leaf ⟨4062,1630,-3416,2723,-2405⟩) (.leaf ⟨4055,1563,-3365,2786,-2431⟩) (.leaf ⟨4057,1644,-3382,2692,-2427⟩)) (.branch (.leaf ⟨4064,1713,-3432,2632,-2401⟩) (.leaf ⟨4067,1796,-3446,2545,-2397⟩) (.leaf ⟨4060,1725,-3397,2603,-2423⟩) (.leaf ⟨4062,1807,-3410,2520,-2419⟩)) (.branch (.leaf ⟨4050,1576,-3332,2754,-2452⟩) (.leaf ⟨4052,1656,-3347,2664,-2448⟩) (.leaf ⟨4045,1589,-3298,2725,-2473⟩) (.leaf ⟨4048,1667,-3313,2635,-2470⟩)) (.branch (.leaf ⟨4055,1736,-3361,2577,-2445⟩) (.leaf ⟨4057,1817,-3374,2497,-2441⟩) (.leaf ⟨4050,1746,-3326,2553,-2467⟩) (.leaf ⟨4052,1826,-3337,2476,-2463⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030002 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4031,1299,-3195,3111,-2498⟩) (.leaf ⟨4033,1373,-3215,2995,-2498⟩) (.leaf ⟨4026,1313,-3165,3073,-2518⟩) (.leaf ⟨4029,1386,-3183,2957,-2519⟩)) (.branch (.leaf ⟨4036,1448,-3233,2886,-2498⟩) (.leaf ⟨4038,1523,-3249,2788,-2497⟩) (.leaf ⟨4031,1460,-3200,2854,-2519⟩) (.leaf ⟨4034,1535,-3216,2757,-2518⟩)) (.branch (.leaf ⟨4022,1326,-3135,3034,-2539⟩) (.leaf ⟨4024,1398,-3152,2925,-2540⟩) (.leaf ⟨4017,1339,-3104,3001,-2559⟩) (.leaf ⟨4020,1410,-3120,2892,-2561⟩)) (.branch (.leaf ⟨4026,1503,-3185,2825,-2540⟩) (.leaf ⟨4029,1545,-3183,2730,-2539⟩) (.leaf ⟨4022,1482,-3135,2795,-2561⟩) (.leaf ⟨4024,1555,-3149,2705,-2560⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030003 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4041,1600,-3264,2695,-2495⟩) (.leaf ⟨4043,1677,-3278,2610,-2492⟩) (.leaf ⟨4036,1610,-3230,2669,-2516⟩) (.leaf ⟨4038,1687,-3243,2587,-2513⟩)) (.branch (.leaf ⟨4045,1756,-3290,2531,-2488⟩) (.leaf ⟨4047,1861,-3314,2456,-2485⟩) (.leaf ⟨4040,1789,-3267,2510,-2510⟩) (.leaf ⟨4043,1842,-3264,2436,-2507⟩)) (.branch (.leaf ⟨4031,1620,-3196,2645,-2537⟩) (.leaf ⟨4033,1719,-3220,2565,-2535⟩) (.leaf ⟨4027,1628,-3162,2620,-2559⟩) (.leaf ⟨4029,1703,-3173,2543,-2557⟩)) (.branch (.leaf ⟨4036,1772,-3219,2489,-2532⟩) (.leaf ⟨4038,1849,-3228,2419,-2529⟩) (.leaf ⟨4031,1779,-3183,2471,-2554⟩) (.leaf ⟨4033,1855,-3192,2403,-2551⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030010 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4069,1880,-3459,2465,-2392⟩) (.leaf ⟨4071,1965,-3470,2388,-2387⟩) (.leaf ⟨4064,1890,-3422,2443,-2414⟩) (.leaf ⟨4066,1974,-3432,2369,-2409⟩)) (.branch (.leaf ⟨4073,2087,-3499,2316,-2382⟩) (.leaf ⟨4076,2138,-3488,2245,-2377⟩) (.leaf ⟨4069,2059,-3441,2297,-2405⟩) (.leaf ⟨4071,2146,-3448,2229,-2400⟩)) (.branch (.leaf ⟨4059,1899,-3385,2422,-2436⟩) (.leaf ⟨4062,1982,-3394,2349,-2432⟩) (.leaf ⟨4054,1935,-3362,2403,-2459⟩) (.leaf ⟨4057,1990,-3356,2332,-2455⟩)) (.branch (.leaf ⟨4064,2067,-3402,2281,-2428⟩) (.leaf ⟨4066,2152,-3408,2215,-2423⟩) (.leaf ⟨4059,2073,-3363,2266,-2450⟩) (.leaf ⟨4061,2157,-3369,2202,-2446⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030011 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4078,2227,-3494,2178,-2373⟩) (.leaf ⟨4080,2316,-3499,2113,-2368⟩) (.leaf ⟨4073,2233,-3454,2164,-2396⟩) (.leaf ⟨4075,2321,-3457,2101,-2392⟩)) (.branch (.leaf ⟨4082,2406,-3501,2050,-2364⟩) (.leaf ⟨4084,2497,-3502,1988,-2361⟩) (.leaf ⟨4077,2410,-3459,2039,-2388⟩) (.leaf ⟨4079,2500,-3460,1979,-2385⟩)) (.branch (.leaf ⟨4068,2238,-3413,2151,-2419⟩) (.leaf ⟨4070,2325,-3416,2090,-2416⟩) (.leaf ⟨4063,2242,-3373,2140,-2443⟩) (.leaf ⟨4065,2328,-3375,2079,-2439⟩)) (.branch (.leaf ⟨4072,2413,-3417,2030,-2412⟩) (.leaf ⟨4074,2502,-3417,1971,-2409⟩) (.leaf ⟨4067,2415,-3375,2021,-2436⟩) (.leaf ⟨4069,2504,-3374,1963,-2434⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030012 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4050,1915,-3310,2384,-2481⟩) (.leaf ⟨4052,1996,-3318,2316,-2477⟩) (.leaf ⟨4045,1922,-3273,2367,-2503⟩) (.leaf ⟨4047,2002,-3280,2302,-2499⟩)) (.branch (.leaf ⟨4054,2078,-3324,2252,-2473⟩) (.leaf ⟨4056,2162,-3329,2189,-2469⟩) (.leaf ⟨4049,2083,-3286,2239,-2496⟩) (.leaf ⟨4051,2166,-3290,2178,-2492⟩)) (.branch (.leaf ⟨4040,1928,-3236,2352,-2525⟩) (.leaf ⟨4042,2007,-3242,2288,-2522⟩) (.leaf ⟨4035,1933,-3199,2338,-2547⟩) (.leaf ⟨4037,2012,-3204,2276,-2544⟩)) (.branch (.leaf ⟨4044,2087,-3247,2227,-2518⟩) (.leaf ⟨4046,2169,-3250,2167,-2515⟩) (.leaf ⟨4039,2104,-3214,2216,-2541⟩) (.leaf ⟨4041,2172,-3211,2158,-2538⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030013 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4058,2246,-3332,2129,-2466⟩) (.leaf ⟨4060,2331,-3334,2070,-2463⟩) (.leaf ⟨4053,2249,-3292,2119,-2489⟩) (.leaf ⟨4055,2333,-3293,2061,-2486⟩)) (.branch (.leaf ⟨4062,2417,-3334,2012,-2460⟩) (.leaf ⟨4064,2504,-3332,1956,-2457⟩) (.leaf ⟨4057,2418,-3292,2005,-2483⟩) (.leaf ⟨4059,2505,-3290,1949,-2481⟩)) (.branch (.leaf ⟨4048,2251,-3252,2110,-2512⟩) (.leaf ⟨4050,2335,-3252,2053,-2509⟩) (.leaf ⟨4043,2253,-3212,2101,-2535⟩) (.leaf ⟨4045,2336,-3212,2046,-2532⟩)) (.branch (.leaf ⟨4052,2419,-3251,1998,-2507⟩) (.leaf ⟨4054,2504,-3248,1943,-2505⟩) (.leaf ⟨4047,2419,-3210,1992,-2530⟩) (.leaf ⟨4049,2503,-3206,1938,-2528⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030020 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4013,1350,-3073,2967,-2579⟩) (.leaf ⟨4015,1420,-3089,2864,-2581⟩) (.leaf ⟨4008,1361,-3042,2938,-2600⟩) (.leaf ⟨4010,1430,-3057,2838,-2602⟩)) (.branch (.leaf ⟨4017,1491,-3103,2769,-2582⟩) (.leaf ⟨4020,1563,-3116,2680,-2582⟩) (.leaf ⟨4013,1500,-3070,2743,-2603⟩) (.leaf ⟨4015,1572,-3083,2659,-2602⟩)) (.branch (.leaf ⟨4003,1370,-3011,2911,-2620⟩) (.leaf ⟨4006,1439,-3025,2811,-2622⟩) (.leaf ⟨3999,1380,-2980,2883,-2640⟩) (.leaf ⟨4001,1448,-2993,2788,-2643⟩)) (.branch (.leaf ⟨4008,1509,-3038,2721,-2623⟩) (.leaf ⟨4010,1579,-3049,2639,-2623⟩) (.leaf ⟨4003,1516,-3005,2700,-2644⟩) (.leaf ⟨4005,1601,-3023,2620,-2644⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030021 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4022,1636,-3128,2600,-2580⟩) (.leaf ⟨4024,1710,-3138,2525,-2578⟩) (.leaf ⟨4017,1644,-3094,2580,-2601⟩) (.leaf ⟨4019,1717,-3103,2507,-2599⟩)) (.branch (.leaf ⟨4026,1785,-3147,2454,-2575⟩) (.leaf ⟨4028,1861,-3155,2388,-2572⟩) (.leaf ⟨4022,1791,-3112,2438,-2597⟩) (.leaf ⟨4024,1866,-3119,2373,-2594⟩)) (.branch (.leaf ⟨4012,1651,-3060,2562,-2622⟩) (.leaf ⟨4015,1723,-3069,2490,-2620⟩) (.leaf ⟨4008,1657,-3026,2544,-2643⟩) (.leaf ⟨4010,1728,-3034,2475,-2642⟩)) (.branch (.leaf ⟨4017,1796,-3077,2423,-2618⟩) (.leaf ⟨4019,1870,-3083,2360,-2616⟩) (.leaf ⟨4012,1801,-3041,2410,-2639⟩) (.leaf ⟨4014,1874,-3047,2349,-2637⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030022 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3994,1388,-2949,2859,-2660⟩) (.leaf ⟨3997,1455,-2961,2764,-2663⟩) (.leaf ⟨3990,1396,-2917,2834,-2681⟩) (.leaf ⟨3992,1463,-2929,2745,-2683⟩)) (.branch (.leaf ⟨3999,1524,-2973,2679,-2665⟩) (.leaf ⟨4001,1593,-2983,2601,-2665⟩) (.leaf ⟨3994,1530,-2940,2662,-2685⟩) (.leaf ⟨3996,1599,-2950,2585,-2685⟩)) (.branch (.leaf ⟨3985,1404,-2886,2813,-2700⟩) (.leaf ⟨3987,1470,-2898,2726,-2703⟩) (.leaf ⟨3980,1423,-2861,2793,-2720⟩) (.leaf ⟨3983,1476,-2866,2707,-2723⟩)) (.branch (.leaf ⟨3990,1536,-2908,2644,-2705⟩) (.leaf ⟨3992,1604,-2917,2569,-2706⟩) (.leaf ⟨3985,1542,-2876,2629,-2725⟩) (.leaf ⟨3987,1609,-2884,2555,-2726⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030023 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4003,1662,-2992,2529,-2664⟩) (.leaf ⟨4005,1733,-3000,2461,-2662⟩) (.leaf ⟨3998,1668,-2958,2514,-2685⟩) (.leaf ⟨4000,1747,-2969,2448,-2683⟩)) (.branch (.leaf ⟨4007,1805,-3006,2398,-2661⟩) (.leaf ⟨4009,1878,-3012,2338,-2658⟩) (.leaf ⟨4003,1809,-2971,2385,-2682⟩) (.leaf ⟨4005,1881,-2976,2327,-2680⟩)) (.branch (.leaf ⟨3994,1673,-2925,2500,-2705⟩) (.leaf ⟨3996,1742,-2931,2435,-2704⟩) (.leaf ⟨3989,1677,-2892,2488,-2726⟩) (.leaf ⟨3991,1746,-2898,2425,-2725⟩)) (.branch (.leaf ⟨3998,1812,-2937,2375,-2702⟩) (.leaf ⟨4000,1884,-2941,2317,-2701⟩) (.leaf ⟨3993,1815,-2902,2365,-2723⟩) (.leaf ⟨3995,1886,-2906,2309,-2721⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4031,1938,-3162,2324,-2569⟩) (.leaf ⟨4033,2015,-3167,2263,-2566⟩) (.leaf ⟨4026,1942,-3125,2312,-2591⟩) (.leaf ⟨4028,2019,-3129,2252,-2588⟩)) (.branch (.leaf ⟨4035,2094,-3170,2205,-2563⟩) (.leaf ⟨4037,2174,-3172,2148,-2560⟩) (.leaf ⟨4030,2097,-3132,2195,-2585⟩) (.leaf ⟨4032,2175,-3134,2140,-2583⟩)) (.branch (.leaf ⟨4021,1945,-3088,2300,-2613⟩) (.leaf ⟨4023,2022,-3092,2242,-2610⟩) (.leaf ⟨4016,1949,-3052,2290,-2634⟩) (.leaf ⟨4018,2024,-3055,2233,-2632⟩)) (.branch (.leaf ⟨4025,2099,-3094,2187,-2607⟩) (.leaf ⟨4027,2177,-3095,2132,-2605⟩) (.leaf ⟨4020,2100,-3057,2179,-2629⟩) (.leaf ⟨4022,2178,-3057,2125,-2627⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4039,2254,-3173,2093,-2558⟩) (.leaf ⟨4041,2336,-3172,2039,-2555⟩) (.leaf ⟨4034,2255,-3133,2086,-2580⟩) (.leaf ⟨4036,2336,-3132,2033,-2578⟩)) (.branch (.leaf ⟨4042,2419,-3169,1986,-2553⟩) (.leaf ⟨4044,2502,-3165,1933,-2552⟩) (.leaf ⟨4037,2418,-3129,1980,-2576⟩) (.leaf ⟨4039,2500,-3124,1929,-2575⟩)) (.branch (.leaf ⟨4029,2256,-3094,2079,-2603⟩) (.leaf ⟨4031,2336,-3092,2027,-2601⟩) (.leaf ⟨4024,2256,-3056,2073,-2625⟩) (.leaf ⟨4026,2335,-3053,2022,-2623⟩)) (.branch (.leaf ⟨4033,2416,-3089,1975,-2599⟩) (.leaf ⟨4034,2498,-3083,1925,-2598⟩) (.leaf ⟨4028,2415,-3049,1971,-2622⟩) (.leaf ⟨4029,2496,-3043,1921,-2621⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4011,1951,-3015,2280,-2656⟩) (.leaf ⟨4013,2026,-3018,2225,-2653⟩) (.leaf ⟨4007,1954,-2979,2271,-2677⟩) (.leaf ⟨4009,2028,-2981,2216,-2675⟩)) (.branch (.leaf ⟨4015,2102,-3019,2171,-2651⟩) (.leaf ⟨4017,2178,-3019,2119,-2649⟩) (.leaf ⟨4011,2102,-2982,2164,-2673⟩) (.leaf ⟨4012,2178,-2981,2113,-2671⟩)) (.branch (.leaf ⟨4002,1956,-2944,2262,-2698⟩) (.leaf ⟨4004,2029,-2945,2209,-2696⟩) (.leaf ⟨3997,1957,-2908,2255,-2720⟩) (.leaf ⟨3999,2030,-2909,2203,-2718⟩)) (.branch (.leaf ⟨4006,2103,-2945,2158,-2694⟩) (.leaf ⟨4008,2178,-2944,2107,-2693⟩) (.leaf ⟨4001,2103,-2909,2152,-2716⟩) (.leaf ⟨4003,2177,-2907,2102,-2714⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4019,2255,-3017,2068,-2647⟩) (.leaf ⟨4021,2334,-3014,2017,-2645⟩) (.leaf ⟨4014,2255,-2979,2062,-2669⟩) (.leaf ⟨4016,2332,-2975,2013,-2668⟩)) (.branch (.leaf ⟨4023,2413,-3009,1967,-2644⟩) (.leaf ⟨4025,2493,-3003,1918,-2644⟩) (.leaf ⟨4018,2410,-2970,1964,-2667⟩) (.leaf ⟨4020,2490,-2963,1915,-2666⟩)) (.branch (.leaf ⟨4009,2254,-2941,2058,-2691⟩) (.leaf ⟨4011,2330,-2937,2009,-2690⟩) (.leaf ⟨4005,2252,-2904,2053,-2713⟩) (.leaf ⟨4006,2328,-2899,2005,-2712⟩)) (.branch (.leaf ⟨4013,2408,-2931,1961,-2689⟩) (.leaf ⟨4015,2486,-2924,1913,-2689⟩) (.leaf ⟨4008,2405,-2893,1958,-2711⟩) (.leaf ⟨4010,2482,-2885,1910,-2711⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030100 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4086,2589,-3502,1928,-2358⟩) (.leaf ⟨4088,2683,-3499,1869,-2356⟩) (.leaf ⟨4081,2591,-3458,1920,-2383⟩) (.leaf ⟨4083,2684,-3455,1862,-2380⟩)) (.branch (.leaf ⟨4090,2777,-3494,1811,-2354⟩) (.leaf ⟨4092,2872,-3488,1753,-2353⟩) (.leaf ⟨4085,2777,-3449,1805,-2379⟩) (.leaf ⟨4087,2871,-3442,1748,-2378⟩)) (.branch (.leaf ⟨4076,2592,-3415,1913,-2407⟩) (.leaf ⟨4078,2684,-3411,1856,-2405⟩) (.leaf ⟨4071,2593,-3371,1906,-2431⟩) (.leaf ⟨4073,2683,-3367,1850,-2430⟩)) (.branch (.leaf ⟨4080,2776,-3405,1799,-2404⟩) (.leaf ⟨4082,2869,-3397,1744,-2403⟩) (.leaf ⟨4075,2774,-3360,1795,-2429⟩) (.leaf ⟨4077,2866,-3352,1740,-2428⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030101 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4094,2969,-3479,1695,-2352⟩) (.leaf ⟨4096,3066,-3469,1638,-2352⟩) (.leaf ⟨4089,2966,-3433,1691,-2378⟩) (.leaf ⟨4091,3063,-3422,1635,-2378⟩)) (.branch (.leaf ⟨4098,3164,-3456,1582,-2353⟩) (.leaf ⟨4100,3264,-3442,1525,-2355⟩) (.leaf ⟨4093,3160,-3409,1579,-2379⟩) (.leaf ⟨4094,3258,-3394,1524,-2381⟩)) (.branch (.leaf ⟨4084,2963,-3387,1688,-2403⟩) (.leaf ⟨4086,3058,-3375,1633,-2404⟩) (.leaf ⟨4079,2960,-3341,1685,-2428⟩) (.leaf ⟨4080,3054,-3329,1631,-2429⟩)) (.branch (.leaf ⟨4087,3155,-3362,1578,-2405⟩) (.leaf ⟨4089,3252,-3346,1523,-2407⟩) (.leaf ⟨4082,3149,-3315,1576,-2431⟩) (.leaf ⟨4084,3245,-3298,1522,-2433⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030102 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4066,2593,-3328,1900,-2456⟩) (.leaf ⟨4068,2682,-3323,1845,-2454⟩) (.leaf ⟨4061,2592,-3286,1895,-2480⟩) (.leaf ⟨4063,2680,-3280,1841,-2478⟩)) (.branch (.leaf ⟨4070,2772,-3316,1791,-2453⟩) (.leaf ⟨4072,2863,-3307,1736,-2453⟩) (.leaf ⟨4065,2769,-3272,1787,-2478⟩) (.leaf ⟨4067,2860,-3262,1733,-2478⟩)) (.branch (.leaf ⟨4056,2591,-3243,1890,-2503⟩) (.leaf ⟨4058,2678,-3237,1836,-2502⟩) (.leaf ⟨4051,2589,-3201,1885,-2527⟩) (.leaf ⟨4053,2675,-3194,1833,-2526⟩)) (.branch (.leaf ⟨4060,2766,-3228,1784,-2502⟩) (.leaf ⟨4062,2855,-3218,1731,-2502⟩) (.leaf ⟨4055,2763,-3185,1781,-2526⟩) (.leaf ⟨4056,2851,-3174,1729,-2527⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030103 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4073,2965,-3300,1683,-2454⟩) (.leaf ⟨4075,3049,-3283,1629,-2455⟩) (.leaf ⟨4068,2951,-3251,1680,-2478⟩) (.leaf ⟨4070,3043,-3237,1627,-2480⟩)) (.branch (.leaf ⟨4077,3143,-3268,1575,-2457⟩) (.leaf ⟨4079,3237,-3251,1521,-2459⟩) (.leaf ⟨4072,3136,-3222,1574,-2482⟩) (.leaf ⟨4074,3230,-3205,1521,-2485⟩)) (.branch (.leaf ⟨4063,2946,-3206,1679,-2503⟩) (.leaf ⟨4065,3037,-3192,1626,-2505⟩) (.leaf ⟨4058,2940,-3162,1677,-2528⟩) (.leaf ⟨4060,3030,-3147,1625,-2530⟩)) (.leaf ⟨4143,3171,-3145,1542,-2522⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030120 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4046,2587,-3159,1881,-2551⟩) (.leaf ⟨4048,2672,-3151,1830,-2550⟩) (.leaf ⟨4041,2584,-3117,1878,-2574⟩) (.leaf ⟨4043,2669,-3109,1827,-2574⟩)) (.branch (.leaf ⟨4050,2758,-3142,1778,-2550⟩) (.leaf ⟨4051,2846,-3131,1727,-2551⟩) (.leaf ⟨4045,2754,-3099,1776,-2574⟩) (.leaf ⟨4046,2840,-3088,1726,-2575⟩)) (.branch (.leaf ⟨4036,2581,-3076,1874,-2597⟩) (.leaf ⟨4038,2665,-3068,1824,-2597⟩) (.leaf ⟨4031,2578,-3035,1871,-2620⟩) (.leaf ⟨4033,2660,-3026,1822,-2620⟩)) (.branch (.leaf ⟨4040,2749,-3057,1774,-2598⟩) (.leaf ⟨4041,2835,-3045,1724,-2599⟩) (.leaf ⟨4035,2744,-3015,1773,-2621⟩) (.leaf ⟨4036,2828,-3003,1723,-2622⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030121 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4053,2934,-3118,1676,-2552⟩) (.leaf ⟨4055,3023,-3103,1625,-2554⟩) (.leaf ⟨4048,2927,-3074,1675,-2576⟩) (.leaf ⟨4050,3016,-3059,1624,-2579⟩)) (.leaf ⟨4133,3154,-3054,1544,-2571⟩) (.branch (.leaf ⟨4043,2921,-3031,1674,-2600⟩) (.leaf ⟨4045,3008,-3015,1624,-2603⟩) (.leaf ⟨4038,2914,-2988,1674,-2624⟩) (.leaf ⟨4039,3000,-2972,1625,-2627⟩)) (.leaf ⟨4122,3135,-2966,1546,-2620⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030122 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4026,2574,-2995,1869,-2643⟩) (.leaf ⟨4028,2656,-2985,1820,-2644⟩) (.leaf ⟨4021,2570,-2955,1867,-2666⟩) (.leaf ⟨4023,2651,-2945,1818,-2667⟩)) (.branch (.leaf ⟨4030,2738,-2974,1771,-2644⟩) (.leaf ⟨4031,2822,-2961,1723,-2646⟩) (.leaf ⟨4025,2733,-2933,1770,-2668⟩) (.leaf ⟨4026,2815,-2919,1722,-2669⟩)) (.branch (.leaf ⟨4016,2566,-2915,1865,-2689⟩) (.leaf ⟨4018,2646,-2904,1817,-2689⟩) (.leaf ⟨4011,2561,-2876,1863,-2711⟩) (.leaf ⟨4013,2640,-2865,1816,-2712⟩)) (.branch (.leaf ⟨4020,2727,-2892,1769,-2691⟩) (.leaf ⟨4021,2808,-2878,1722,-2692⟩) (.leaf ⟨4015,2720,-2852,1769,-2713⟩) (.leaf ⟨4016,2801,-2838,1722,-2715⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030123 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.leaf ⟨4110,2945,-2917,1646,-2662⟩) (.leaf ⟨4112,3116,-2879,1549,-2669⟩) (.leaf ⟨4100,2928,-2833,1648,-2708⟩) (.leaf ⟨4102,3095,-2794,1553,-2716⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030200 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3976,1418,-2825,2771,-2741⟩) (.leaf ⟨3978,1482,-2835,2691,-2743⟩) (.leaf ⟨3971,1424,-2794,2751,-2761⟩) (.leaf ⟨3973,1496,-2807,2676,-2763⟩)) (.branch (.leaf ⟨3980,1547,-2844,2614,-2745⟩) (.leaf ⟨3982,1614,-2852,2543,-2746⟩) (.leaf ⟨3976,1552,-2812,2600,-2765⟩) (.leaf ⟨3978,1618,-2819,2530,-2766⟩)) (.branch (.leaf ⟨3967,1430,-2764,2730,-2781⟩) (.leaf ⟨3969,1493,-2773,2659,-2783⟩) (.leaf ⟨3962,1435,-2733,2711,-2802⟩) (.leaf ⟨3964,1504,-2744,2645,-2802⟩)) (.branch (.leaf ⟨3971,1557,-2781,2588,-2784⟩) (.leaf ⟨3973,1622,-2787,2519,-2786⟩) (.leaf ⟨3967,1561,-2749,2575,-2804⟩) (.leaf ⟨3969,1626,-2755,2508,-2805⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030201 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3985,1681,-2858,2475,-2746⟩) (.leaf ⟨3986,1755,-2866,2414,-2745⟩) (.leaf ⟨3980,1685,-2826,2465,-2766⟩) (.leaf ⟨3982,1752,-2831,2404,-2765⟩)) (.branch (.leaf ⟨3989,1818,-2868,2355,-2744⟩) (.leaf ⟨3991,1888,-2871,2300,-2742⟩) (.leaf ⟨3984,1820,-2834,2347,-2764⟩) (.leaf ⟨3986,1889,-2837,2293,-2763⟩)) (.branch (.leaf ⟨3975,1688,-2793,2455,-2786⟩) (.leaf ⟨3977,1755,-2797,2395,-2786⟩) (.leaf ⟨3971,1691,-2761,2445,-2806⟩) (.leaf ⟨3973,1757,-2765,2387,-2806⟩)) (.branch (.leaf ⟨3979,1822,-2801,2339,-2785⟩) (.leaf ⟨3981,1891,-2803,2286,-2783⟩) (.leaf ⟨3975,1824,-2767,2332,-2805⟩) (.leaf ⟨3976,1892,-2769,2280,-2804⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030202 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3958,1440,-2703,2689,-2823⟩) (.leaf ⟨3960,1502,-2711,2628,-2822⟩) (.outside) (.leaf ⟨3955,1506,-2681,2614,-2842⟩)) (.branch (.leaf ⟨3962,1565,-2718,2564,-2824⟩) (.leaf ⟨3964,1629,-2724,2499,-2825⟩) (.leaf ⟨3957,1569,-2687,2553,-2843⟩) (.leaf ⟨3959,1632,-2692,2490,-2844⟩)) (.branch (.outside) (.leaf ⟨3951,1510,-2650,2597,-2863⟩) (.outside) (.leaf ⟨3946,1513,-2620,2582,-2883⟩)) (.branch (.leaf ⟨3953,1572,-2656,2541,-2863⟩) (.leaf ⟨3955,1634,-2661,2481,-2863⟩) (.leaf ⟨3948,1575,-2626,2530,-2882⟩) (.leaf ⟨3950,1637,-2630,2474,-2882⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030203 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3966,1693,-2728,2437,-2825⟩) (.leaf ⟨3968,1759,-2732,2380,-2825⟩) (.leaf ⟨3961,1696,-2696,2430,-2845⟩) (.leaf ⟨3963,1761,-2699,2373,-2845⟩)) (.branch (.leaf ⟨3970,1825,-2734,2325,-2825⟩) (.leaf ⟨3972,1892,-2735,2273,-2824⟩) (.leaf ⟨3965,1826,-2701,2319,-2845⟩) (.leaf ⟨3967,1893,-2702,2268,-2844⟩)) (.branch (.leaf ⟨3957,1698,-2665,2422,-2864⟩) (.leaf ⟨3959,1762,-2667,2366,-2865⟩) (.leaf ⟨3952,1699,-2633,2416,-2883⟩) (.leaf ⟨3954,1763,-2635,2361,-2884⟩)) (.branch (.leaf ⟨3961,1827,-2669,2313,-2864⟩) (.leaf ⟨3962,1893,-2669,2263,-2864⟩) (.leaf ⟨3956,1828,-2636,2308,-2884⟩) (.leaf ⟨3958,1893,-2636,2258,-2884⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030210 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3992,1959,-2873,2248,-2740⟩) (.leaf ⟨3994,2030,-2873,2196,-2739⟩) (.leaf ⟨3988,1959,-2838,2241,-2761⟩) (.leaf ⟨3990,2030,-2838,2190,-2760⟩)) (.branch (.leaf ⟨3996,2103,-2873,2146,-2737⟩) (.leaf ⟨3998,2176,-2870,2098,-2735⟩) (.leaf ⟨3991,2102,-2837,2142,-2758⟩) (.leaf ⟨3993,2175,-2834,2094,-2757⟩)) (.branch (.leaf ⟨3983,1960,-2803,2235,-2782⟩) (.leaf ⟨3985,2030,-2803,2185,-2780⟩) (.leaf ⟨3978,1960,-2769,2229,-2802⟩) (.leaf ⟨3980,2030,-2768,2180,-2801⟩)) (.branch (.leaf ⟨3987,2101,-2801,2137,-2779⟩) (.leaf ⟨3988,2173,-2798,2090,-2778⟩) (.leaf ⟨3982,2100,-2766,2133,-2800⟩) (.leaf ⟨3984,2172,-2762,2086,-2799⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030211 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4000,2250,-2867,2050,-2734⟩) (.leaf ⟨4001,2326,-2861,2002,-2733⟩) (.leaf ⟨3995,2248,-2830,2046,-2756⟩) (.leaf ⟨3997,2323,-2824,1999,-2755⟩)) (.branch (.leaf ⟨4003,2402,-2855,1955,-2733⟩) (.leaf ⟨4005,2478,-2846,1908,-2733⟩) (.leaf ⟨3998,2398,-2817,1953,-2755⟩) (.leaf ⟨4000,2474,-2808,1907,-2755⟩)) (.branch (.leaf ⟨3990,2246,-2793,2043,-2777⟩) (.leaf ⟨3992,2320,-2787,1997,-2776⟩) (.leaf ⟨3985,2244,-2757,2040,-2798⟩) (.leaf ⟨3987,2317,-2750,1995,-2798⟩)) (.branch (.leaf ⟨3993,2394,-2779,1951,-2776⟩) (.leaf ⟨3995,2469,-2770,1905,-2777⟩) (.leaf ⟨3989,2390,-2742,1949,-2798⟩) (.leaf ⟨3990,2465,-2733,1904,-2798⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030212 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3974,1960,-2735,2224,-2823⟩) (.leaf ⟨3975,2029,-2734,2176,-2822⟩) (.leaf ⟨3969,1960,-2701,2219,-2843⟩) (.leaf ⟨3971,2028,-2699,2172,-2842⟩)) (.branch (.leaf ⟨3977,2099,-2731,2129,-2821⟩) (.leaf ⟨3979,2170,-2727,2083,-2820⟩) (.leaf ⟨3972,2097,-2696,2126,-2841⟩) (.leaf ⟨3974,2167,-2691,2080,-2840⟩)) (.branch (.leaf ⟨3964,1960,-2668,2215,-2863⟩) (.leaf ⟨3966,2027,-2665,2168,-2862⟩) (.leaf ⟨3960,1959,-2634,2211,-2883⟩) (.leaf ⟨3961,2026,-2632,2165,-2882⟩)) (.branch (.leaf ⟨3968,2096,-2662,2122,-2861⟩) (.leaf ⟨3969,2165,-2657,2078,-2861⟩) (.leaf ⟨3963,2094,-2628,2120,-2882⟩) (.leaf ⟨3965,2162,-2622,2075,-2881⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030213 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3981,2241,-2721,2037,-2819⟩) (.leaf ⟨3982,2313,-2714,1993,-2819⟩) (.leaf ⟨3976,2238,-2686,2035,-2840⟩) (.leaf ⟨3977,2309,-2678,1991,-2840⟩)) (.branch (.leaf ⟨3984,2386,-2706,1948,-2819⟩) (.leaf ⟨3985,2460,-2696,1903,-2820⟩) (.leaf ⟨3979,2381,-2669,1946,-2840⟩) (.leaf ⟨3980,2454,-2659,1902,-2841⟩)) (.branch (.leaf ⟨3971,2235,-2650,2033,-2861⟩) (.leaf ⟨3973,2305,-2643,1989,-2861⟩) (.leaf ⟨3966,2231,-2616,2031,-2881⟩) (.leaf ⟨3968,2301,-2607,1988,-2881⟩)) (.branch (.leaf ⟨3974,2377,-2633,1945,-2861⟩) (.leaf ⟨3976,2449,-2623,1902,-2862⟩) (.leaf ⟨3969,2372,-2598,1945,-2882⟩) (.leaf ⟨3971,2443,-2587,1901,-2883⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030220 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3944,1577,-2596,2517,-2902⟩) (.leaf ⟨3946,1639,-2599,2465,-2902⟩) (.leaf ⟨3939,1580,-2566,2506,-2922⟩) (.leaf ⟨3941,1641,-2569,2457,-2921⟩)) (.outside) (.branch (.outside) (.leaf ⟨3937,1642,-2539,2447,-2941⟩) (.outside) (.leaf ⟨3932,1643,-2509,2438,-2960⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030221 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3948,1701,-2602,2409,-2902⟩) (.leaf ⟨3950,1764,-2604,2355,-2903⟩) (.leaf ⟨3943,1702,-2571,2404,-2921⟩) (.leaf ⟨3945,1765,-2572,2350,-2922⟩)) (.branch (.leaf ⟨3951,1828,-2604,2304,-2903⟩) (.leaf ⟨3953,1893,-2604,2254,-2903⟩) (.leaf ⟨3947,1828,-2572,2299,-2923⟩) (.leaf ⟨3949,1892,-2571,2250,-2923⟩)) (.branch (.leaf ⟨3939,1703,-2541,2398,-2940⟩) (.leaf ⟨3940,1765,-2541,2346,-2941⟩) (.leaf ⟨3934,1704,-2510,2392,-2959⟩) (.leaf ⟨3936,1765,-2511,2342,-2960⟩)) (.branch (.leaf ⟨3942,1828,-2541,2296,-2942⟩) (.leaf ⟨3944,1891,-2539,2247,-2942⟩) (.leaf ⟨3938,1827,-2510,2292,-2960⟩) (.leaf ⟨3939,1890,-2508,2244,-2961⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030222 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2784,2816⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030223 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3929,1705,-2480,2386,-2978⟩) (.leaf ⟨3931,1765,-2480,2338,-2978⟩) (.leaf ⟨3925,1705,-2450,2378,-2998⟩) (.leaf ⟨3927,1765,-2450,2334,-2997⟩)) (.branch (.leaf ⟨3933,1827,-2479,2289,-2979⟩) (.leaf ⟨3935,1889,-2476,2241,-2980⟩) (.leaf ⟨3928,1826,-2448,2287,-2998⟩) (.leaf ⟨3930,1887,-2445,2239,-2999⟩)) (.branch (.outside) (.leaf ⟨3922,1764,-2420,2330,-3016⟩) (.outside) (.leaf ⟨3918,1764,-2390,2324,-3035⟩)) (.branch (.leaf ⟨3924,1825,-2418,2284,-3016⟩) (.leaf ⟨3925,1886,-2415,2238,-3017⟩) (.leaf ⟨3919,1824,-2388,2282,-3034⟩) (.leaf ⟨3921,1884,-2384,2236,-3035⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030230 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3955,1958,-2602,2207,-2903⟩) (.leaf ⟨3957,2024,-2598,2162,-2902⟩) (.leaf ⟨3950,1957,-2569,2204,-2922⟩) (.leaf ⟨3952,2022,-2565,2159,-2922⟩)) (.branch (.leaf ⟨3958,2091,-2594,2117,-2902⟩) (.leaf ⟨3960,2159,-2588,2073,-2901⟩) (.leaf ⟨3954,2089,-2561,2115,-2922⟩) (.leaf ⟨3955,2156,-2554,2071,-2922⟩)) (.branch (.leaf ⟨3946,1955,-2537,2201,-2942⟩) (.leaf ⟨3947,2020,-2533,2156,-2942⟩) (.leaf ⟨3941,1954,-2505,2198,-2961⟩) (.leaf ⟨3943,2018,-2500,2154,-2961⟩)) (.branch (.leaf ⟨3949,2086,-2527,2113,-2941⟩) (.leaf ⟨3950,2152,-2521,2070,-2941⟩) (.leaf ⟨3944,2083,-2495,2111,-2961⟩) (.leaf ⟨3946,2149,-2488,2068,-2961⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030231 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3961,2227,-2581,2030,-2902⟩) (.leaf ⟨3963,2297,-2573,1987,-2902⟩) (.leaf ⟨3957,2224,-2547,2028,-2922⟩) (.leaf ⟨3958,2292,-2538,1986,-2922⟩)) (.branch (.leaf ⟨3965,2367,-2563,1944,-2903⟩) (.leaf ⟨3966,2437,-2551,1901,-2904⟩) (.leaf ⟨3960,2361,-2528,1943,-2923⟩) (.leaf ⟨3961,2431,-2516,1901,-2925⟩)) (.branch (.leaf ⟨3952,2219,-2513,2027,-2942⟩) (.leaf ⟨3953,2287,-2504,1985,-2943⟩) (.leaf ⟨3947,2215,-2480,2026,-2962⟩) (.leaf ⟨3949,2282,-2470,1984,-2963⟩)) (.branch (.leaf ⟨3955,2356,-2493,1943,-2944⟩) (.leaf ⟨3956,2425,-2481,1901,-2945⟩) (.leaf ⟨3950,2350,-2459,1943,-2964⟩) (.leaf ⟨3952,2419,-2447,1901,-2966⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030232 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3936,1952,-2473,2196,-2980⟩) (.leaf ⟨3938,2015,-2468,2152,-2980⟩) (.leaf ⟨3932,1950,-2442,2194,-2999⟩) (.leaf ⟨3933,2013,-2437,2150,-3000⟩)) (.branch (.leaf ⟨3939,2080,-2462,2109,-2981⟩) (.leaf ⟨3941,2145,-2455,2067,-2981⟩) (.leaf ⟨3935,2077,-2430,2108,-3000⟩) (.leaf ⟨3936,2141,-2423,2066,-3000⟩)) (.branch (.leaf ⟨3927,1948,-2411,2192,-3018⟩) (.leaf ⟨3929,2010,-2405,2149,-3019⟩) (.leaf ⟨3922,1945,-2380,2191,-3037⟩) (.leaf ⟨3924,2007,-2374,2148,-3037⟩)) (.branch (.leaf ⟨3930,2073,-2398,2107,-3019⟩) (.leaf ⟨3932,2137,-2390,2065,-3020⟩) (.leaf ⟨3926,2069,-2367,2106,-3038⟩) (.leaf ⟨3927,2132,-2358,2065,-3039⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030233 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3943,2211,-2446,2025,-2982⟩) (.leaf ⟨3944,2277,-2436,1984,-2983⟩) (.leaf ⟨3938,2206,-2414,2025,-3001⟩) (.leaf ⟨3939,2272,-2403,1984,-3002⟩)) (.branch (.leaf ⟨3945,2344,-2425,1943,-2984⟩) (.leaf ⟨3947,2412,-2412,1902,-2986⟩) (.leaf ⟨3941,2338,-2392,1943,-3004⟩) (.leaf ⟨3942,2405,-2379,1902,-3006⟩)) (.branch (.leaf ⟨3933,2201,-2381,2024,-3021⟩) (.leaf ⟨3935,2266,-2370,1984,-3022⟩) (.leaf ⟨3928,2196,-2349,2024,-3040⟩) (.leaf ⟨3930,2261,-2338,1984,-3042⟩)) (.branch (.leaf ⟨3936,2332,-2358,1943,-3024⟩) (.leaf ⟨3937,2398,-2345,1903,-3026⟩) (.leaf ⟨3931,2326,-2326,1943,-3043⟩) (.leaf ⟨3932,2391,-2312,1903,-3046⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032010 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3918,1942,-2349,2190,-3055⟩) (.leaf ⟨3919,2004,-2343,2147,-3056⟩) (.leaf ⟨3913,1940,-2319,2189,-3073⟩) (.leaf ⟨3915,2000,-2312,2146,-3075⟩)) (.branch (.leaf ⟨3921,2065,-2336,2105,-3057⟩) (.leaf ⟨3922,2128,-2327,2064,-3058⟩) (.leaf ⟨3916,2061,-2305,2104,-3076⟩) (.leaf ⟨3918,2123,-2296,2064,-3077⟩)) (.branch (.leaf ⟨3909,1937,-2289,2189,-3091⟩) (.leaf ⟨3910,1997,-2282,2145,-3093⟩) (.leaf ⟨3904,1934,-2259,2189,-3109⟩) (.leaf ⟨3906,1993,-2252,2145,-3111⟩)) (.branch (.leaf ⟨3912,2057,-2274,2104,-3095⟩) (.leaf ⟨3913,2118,-2265,2064,-3096⟩) (.leaf ⟨3907,2053,-2244,2104,-3113⟩) (.leaf ⟨3908,2113,-2234,2063,-3115⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032011 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3924,2191,-2317,2024,-3059⟩) (.leaf ⟨3925,2255,-2306,1984,-3061⟩) (.leaf ⟨3919,2186,-2286,2024,-3079⟩) (.leaf ⟨3920,2249,-2274,1984,-3080⟩)) (.branch (.leaf ⟨3926,2319,-2293,1944,-3063⟩) (.leaf ⟨3928,2384,-2279,1904,-3065⟩) (.leaf ⟨3922,2312,-2261,1945,-3082⟩) (.leaf ⟨3923,2377,-2247,1905,-3085⟩)) (.branch (.leaf ⟨3914,2180,-2254,2024,-3097⟩) (.leaf ⟨3916,2243,-2243,1984,-3099⟩) (.leaf ⟨3910,2175,-2223,2024,-3116⟩) (.leaf ⟨3911,2236,-2211,1985,-3118⟩)) (.branch (.leaf ⟨3917,2306,-2229,1945,-3102⟩) (.leaf ⟨3918,2369,-2215,1906,-3104⟩) (.leaf ⟨3913,2299,-2198,1946,-3121⟩) (.leaf ⟨3914,2361,-2183,1907,-3123⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032012 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3900,1930,-2230,2188,-3127⟩) (.leaf ⟨3901,1989,-2222,2146,-3129⟩) (.leaf ⟨3895,1927,-2201,2187,-3145⟩) (.leaf ⟨3897,1985,-2193,2147,-3147⟩)) (.branch (.leaf ⟨3902,2048,-2214,2104,-3131⟩) (.leaf ⟨3904,2108,-2204,2064,-3133⟩) (.leaf ⟨3898,2044,-2184,2104,-3149⟩) (.leaf ⟨3899,2103,-2174,2064,-3151⟩)) (.branch (.leaf ⟨3891,1923,-2172,2183,-3164⟩) (.leaf ⟨3892,1981,-2164,2148,-3164⟩) (.outside) (.leaf ⟨3887,1976,-2135,2147,-3182⟩)) (.branch (.leaf ⟨3893,2039,-2155,2105,-3167⟩) (.leaf ⟨3895,2098,-2144,2064,-3170⟩) (.leaf ⟨3889,2034,-2126,2107,-3184⟩) (.leaf ⟨3890,2092,-2115,2065,-3188⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032013 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3905,2169,-2193,2024,-3135⟩) (.leaf ⟨3907,2230,-2181,1986,-3137⟩) (.leaf ⟨3901,2163,-2163,2025,-3154⟩) (.leaf ⟨3902,2223,-2150,1986,-3156⟩)) (.branch (.leaf ⟨3908,2292,-2167,1947,-3140⟩) (.leaf ⟨3909,2354,-2152,1908,-3142⟩) (.leaf ⟨3903,2284,-2136,1948,-3158⟩) (.leaf ⟨3905,2346,-2121,1910,-3161⟩)) (.branch (.leaf ⟨3896,2157,-2133,2025,-3172⟩) (.leaf ⟨3897,2217,-2120,1987,-3174⟩) (.leaf ⟨3891,2151,-2103,2026,-3190⟩) (.leaf ⟨3893,2210,-2090,1988,-3193⟩)) (.branch (.leaf ⟨3899,2277,-2106,1949,-3177⟩) (.leaf ⟨3900,2338,-2090,1911,-3180⟩) (.leaf ⟨3894,2270,-2076,1950,-3196⟩) (.leaf ⟨3896,2330,-2060,1912,-3199⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2880,2912⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3883,1972,-2107,2144,-3201⟩) (.outside) (.outside)) (.branch (.leaf ⟨3884,2029,-2097,2110,-3201⟩) (.leaf ⟨3885,2086,-2086,2067,-3205⟩) (.leaf ⟨3880,2024,-2069,2110,-3219⟩) (.leaf ⟨3881,2081,-2057,2069,-3222⟩)) (.outside) (.branch (.leaf ⟨3875,2018,-2040,2106,-3238⟩) (.leaf ⟨3877,2075,-2029,2074,-3238⟩) (.outside) (.leaf ⟨3872,2069,-2001,2076,-3255⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2880,2912⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3887,2144,-2074,2027,-3208⟩) (.leaf ⟨3888,2203,-2060,1989,-3211⟩) (.leaf ⟨3882,2138,-2045,2028,-3226⟩) (.leaf ⟨3884,2196,-2031,1990,-3229⟩)) (.branch (.leaf ⟨3890,2262,-2046,1951,-3214⟩) (.leaf ⟨3891,2321,-2030,1914,-3217⟩) (.leaf ⟨3885,2254,-2016,1953,-3232⟩) (.leaf ⟨3887,2313,-2000,1915,-3236⟩)) (.branch (.leaf ⟨3878,2131,-2016,2030,-3244⟩) (.leaf ⟨3879,2189,-2002,1991,-3247⟩) (.leaf ⟨3874,2125,-1988,2032,-3261⟩) (.leaf ⟨3875,2181,-1974,1993,-3265⟩)) (.branch (.leaf ⟨3881,2246,-1987,1954,-3251⟩) (.leaf ⟨3882,2305,-1971,1917,-3254⟩) (.leaf ⟨3876,2238,-1958,1956,-3269⟩) (.leaf ⟨3878,2296,-1942,1919,-3272⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2912,2944⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨3868,2062,-1973,2069,-3276⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2912,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3869,2118,-1960,2038,-3277⟩) (.leaf ⟨3870,2174,-1946,1995,-3283⟩) (.leaf ⟨3865,2111,-1932,2039,-3294⟩) (.leaf ⟨3866,2166,-1918,1997,-3300⟩)) (.branch (.leaf ⟨3872,2230,-1930,1957,-3286⟩) (.leaf ⟨3873,2287,-1913,1921,-3290⟩) (.leaf ⟨3867,2222,-1902,1959,-3304⟩) (.leaf ⟨3869,2279,-1885,1923,-3308⟩)) (.branch (.leaf ⟨3860,2104,-1905,2034,-3314⟩) (.leaf ⟨3862,2159,-1890,2000,-3317⟩) (.outside) (.leaf ⟨3857,2151,-1863,2000,-3335⟩)) (.branch (.leaf ⟨3863,2214,-1874,1961,-3322⟩) (.leaf ⟨3864,2270,-1857,1924,-3326⟩) (.leaf ⟨3858,2206,-1846,1963,-3339⟩) (.leaf ⟨3860,2261,-1829,1927,-3344⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨4147,-2057,-19,7217,-3027⟩) (.outside) (.leaf ⟨4142,-1998,-1222,7244,-2996⟩)) (.branch (.leaf ⟨4157,-2052,-1289,7279,-3084⟩) (.leaf ⟨4168,-2067,-1367,7344,-3144⟩) (.leaf ⟨4152,-2014,-1297,7308,-3052⟩) (.leaf ⟨4162,-2028,-1374,7374,-3110⟩)) (.branch (.outside) (.leaf ⟨4136,-1961,-1230,7271,-2965⟩) (.outside) (.outside)) (.branch (.leaf ⟨4147,-1976,-1304,7336,-3019⟩) (.leaf ⟨4157,-1989,-1380,7403,-3075⟩) (.leaf ⟨4142,-1939,-1311,7363,-2986⟩) (.leaf ⟨4152,-1951,-1386,7432,-3040⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4178,-2081,-1447,7411,-3204⟩) (.leaf ⟨4188,-2093,-1528,7469,-3253⟩) (.leaf ⟨4173,-2041,-1453,7441,-3167⟩) (.leaf ⟨4182,-2052,-1533,7491,-3206⟩)) (.branch (.leaf ⟨4198,-2103,-1612,7494,-3265⟩) (.leaf ⟨4207,-2111,-1697,7479,-3233⟩) (.leaf ⟨4192,-2061,-1616,7498,-3201⟩) (.leaf ⟨4202,-2068,-1700,7467,-3157⟩)) (.branch (.leaf ⟨4167,-2001,-1458,7469,-3129⟩) (.leaf ⟨4177,-2011,-1538,7505,-3153⟩) (.leaf ⟨4162,-1962,-1463,7493,-3088⟩) (.leaf ⟨4172,-1971,-1542,7507,-3093⟩)) (.branch (.leaf ⟨4187,-2019,-1620,7492,-3131⟩) (.leaf ⟨4197,-2026,-1703,7448,-3079⟩) (.leaf ⟨4182,-1978,-1623,7477,-3057⟩) (.leaf ⟨4192,-1984,-1706,7424,-3002⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4136,-1902,-1317,7390,-2952⟩) (.leaf ⟨4147,-1913,-1392,7459,-3005⟩) (.leaf ⟨4131,-1865,-1323,7415,-2918⟩) (.leaf ⟨4141,-1876,-1397,7485,-2968⟩)) (.outside) (.branch (.leaf ⟨4126,-1829,-1329,7440,-2883⟩) (.leaf ⟨4136,-1839,-1402,7507,-2929⟩) (.outside) (.leaf ⟨4131,-1802,-1406,7487,-2872⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200103 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4157,-1923,-1468,7508,-3040⟩) (.leaf ⟨4167,-1931,-1546,7497,-3025⟩) (.leaf ⟨4152,-1885,-1472,7508,-2982⟩) (.leaf ⟨4162,-1892,-1550,7476,-2953⟩)) (.branch (.leaf ⟨4177,-1938,-1626,7454,-2982⟩) (.leaf ⟨4186,-1942,-1708,7398,-2928⟩) (.leaf ⟨4171,-1897,-1629,7429,-2909⟩) (.leaf ⟨4181,-1901,-1709,7370,-2858⟩)) (.branch (.leaf ⟨4146,-1847,-1476,7489,-2914⟩) (.leaf ⟨4156,-1853,-1553,7451,-2881⟩) (.leaf ⟨4141,-1809,-1480,7462,-2843⟩) (.leaf ⟨4151,-1815,-1555,7423,-2813⟩)) (.branch (.leaf ⟨4166,-1858,-1631,7402,-2840⟩) (.leaf ⟨4176,-1861,-1711,7343,-2792⟩) (.leaf ⟨4161,-1819,-1633,7374,-2775⟩) (.leaf ⟨4171,-1821,-1711,7315,-2730⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4217,-2117,-1784,7434,-3171⟩) (.leaf ⟨4226,-2121,-1873,7374,-3094⟩) (.leaf ⟨4211,-2073,-1786,7414,-3091⟩) (.leaf ⟨4221,-2077,-1874,7347,-3015⟩)) (.branch (.leaf ⟨4235,-2124,-1964,7303,-3010⟩) (.leaf ⟨4244,-2124,-2056,7226,-2923⟩) (.leaf ⟨4230,-2078,-1964,7273,-2935⟩) (.leaf ⟨4239,-2077,-2056,7199,-2857⟩)) (.branch (.leaf ⟨4206,-2030,-1788,7388,-3013⟩) (.leaf ⟨4216,-2033,-1875,7318,-2939⟩) (.leaf ⟨4201,-1987,-1790,7360,-2938⟩) (.leaf ⟨4211,-1989,-1876,7287,-2868⟩)) (.branch (.leaf ⟨4225,-2033,-1964,7243,-2865⟩) (.leaf ⟨4234,-2032,-2054,7186,-2805⟩) (.leaf ⟨4220,-1989,-1964,7214,-2799⟩) (.leaf ⟨4229,-1986,-2053,7155,-2743⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4253,-2122,-2151,7129,-2823⟩) (.leaf ⟨4262,-2118,-2247,7009,-2711⟩) (.leaf ⟨4248,-2075,-2149,7090,-2755⟩) (.leaf ⟨4257,-2070,-2244,6966,-2648⟩)) (.branch (.leaf ⟨4271,-2111,-2345,6884,-2603⟩) (.leaf ⟨4279,-2103,-2444,6753,-2496⟩) (.leaf ⟨4266,-2062,-2341,6839,-2547⟩) (.leaf ⟨4275,-2053,-2439,3397,-1160⟩)) (.branch (.leaf ⟨4243,-2028,-2147,7046,-2688⟩) (.leaf ⟨4252,-2022,-2241,6922,-2591⟩) (.leaf ⟨4238,-1982,-2144,7003,-2628⟩) (.leaf ⟨4247,-1975,-2237,6879,-2539⟩)) (.branch (.leaf ⟨4261,-2014,-2336,6793,-2496⟩) (.leaf ⟨4270,-2003,-2433,3358,-1207⟩) (.leaf ⟨4256,-1966,-2331,3412,-1331⟩) (.leaf ⟨4265,-1955,-2427,3319,-1255⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4196,-1945,-1791,7332,-2867⟩) (.leaf ⟨4205,-1946,-1876,7257,-2801⟩) (.leaf ⟨4191,-1903,-1792,7302,-2800⟩) (.leaf ⟨4200,-1903,-1876,7226,-2738⟩)) (.branch (.leaf ⟨4215,-1945,-1963,7184,-2738⟩) (.leaf ⟨4224,-1941,-2051,7080,-2657⟩) (.leaf ⟨4210,-1901,-1961,7143,-2674⟩) (.leaf ⟨4219,-1897,-2049,7037,-2600⟩)) (.branch (.leaf ⟨4186,-1862,-1792,7274,-2738⟩) (.leaf ⟨4195,-1861,-1875,7195,-2680⟩) (.leaf ⟨4181,-1821,-1792,7245,-2680⟩) (.leaf ⟨4190,-1819,-1874,7165,-2625⟩)) (.branch (.leaf ⟨4205,-1858,-1960,7105,-2617⟩) (.leaf ⟨4214,-1853,-2046,7000,-2549⟩) (.leaf ⟨4200,-1816,-1957,7071,-2566⟩) (.branch (.leaf ⟨4145,-1822,-2022,7061,-2540⟩) (.leaf ⟨4150,-1819,-2065,7010,-2508⟩) (.leaf ⟨4142,-1801,-2020,7044,-2515⟩) (.leaf ⟨4147,-1797,-2063,6993,-2484⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2001130 box2001131 box2001132 box2001133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200120 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4126,-1765,-1410,7433,-2867⟩) (.outside) (.leaf ⟨4121,-1730,-1413,7380,-2861⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200121 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4136,-1772,-1483,7433,-2777⟩) (.leaf ⟨4146,-1777,-1557,7396,-2748⟩) (.leaf ⟨4131,-1735,-1485,7386,-2757⟩) (.leaf ⟨4141,-1739,-1559,7369,-2688⟩)) (.branch (.leaf ⟨4156,-1780,-1634,7348,-2713⟩) (.leaf ⟨4166,-1781,-1712,7288,-2672⟩) (.leaf ⟨4151,-1741,-1635,7321,-2656⟩) (.leaf ⟨4161,-1742,-1712,7262,-2618⟩)) (.branch (.leaf ⟨4126,-1699,-1488,7333,-2755⟩) (.leaf ⟨4136,-1702,-1561,7334,-2650⟩) (.branch (.outside) (.leaf ⟨4057,-1673,-1507,7294,-2727⟩) (.outside) (.leaf ⟨4054,-1655,-1508,7268,-2727⟩)) (.branch (.leaf ⟨4062,-1674,-1543,7295,-2674⟩) (.leaf ⟨4067,-1675,-1580,7294,-2621⟩) (.leaf ⟨4059,-1656,-1544,7268,-2674⟩) (.leaf ⟨4065,-1657,-1580,7267,-2621⟩))) (.branch (.leaf ⟨4146,-1704,-1635,7296,-2602⟩) (.branch (.leaf ⟨4088,-1713,-1692,7276,-2583⟩) (.leaf ⟨4094,-1713,-1731,7247,-2564⟩) (.leaf ⟨4086,-1694,-1692,7261,-2557⟩) (.leaf ⟨4091,-1693,-1730,7233,-2538⟩)) (.branch (.leaf ⟨4073,-1675,-1617,7289,-2576⟩) (.leaf ⟨4078,-1675,-1654,7272,-2550⟩) (.leaf ⟨4070,-1657,-1617,7265,-2569⟩) (.leaf ⟨4075,-1657,-1654,7254,-2531⟩)) (.branch (.leaf ⟨4083,-1675,-1692,7247,-2531⟩) (.leaf ⟨4088,-1674,-1730,7219,-2513⟩) (.leaf ⟨4080,-1656,-1691,7233,-2508⟩) (.leaf ⟨4086,-1655,-1729,7205,-2489⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200122 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2240,2304⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200123 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2001230 box2001231 box2001232 box2001233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200130 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2001300 box2001301 box2001302 box2001303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2001310 box2001311 box2001312 box2001313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2001320 box2001321 box2001322 box2001323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2001330 box2001331 box2001332 box2001333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2304,2368⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.leaf ⟨4046,-1495,-1613,7030,-2580⟩) (.leaf ⟨4052,-1493,-1649,7025,-2529⟩) (.leaf ⟨4044,-1478,-1613,7005,-2582⟩) (.leaf ⟨4049,-1476,-1648,7000,-2531⟩)) (.branch (.leaf ⟨4057,-1491,-1684,7020,-2477⟩) (.leaf ⟨4062,-1488,-1720,7014,-2425⟩) (.leaf ⟨4054,-1473,-1683,6994,-2480⟩) (.leaf ⟨4060,-1470,-1719,6988,-2428⟩)) (.branch (.outside) (.leaf ⟨4046,-1458,-1646,6974,-2534⟩) (.outside) (.leaf ⟨4044,-1441,-1645,6949,-2537⟩)) (.branch (.leaf ⟨4052,-1456,-1681,6969,-2483⟩) (.leaf ⟨4057,-1453,-1717,6962,-2432⟩) (.leaf ⟨4049,-1438,-1680,6943,-2486⟩) (.leaf ⟨4054,-1435,-1715,6936,-2435⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨4041,-1423,-1644,6924,-2540⟩) (.outside) (.outside)) (.branch (.leaf ⟨4047,-1421,-1678,6918,-2490⟩) (.leaf ⟨4052,-1417,-1714,6911,-2439⟩) (.leaf ⟨4044,-1403,-1677,6893,-2493⟩) (.leaf ⟨4049,-1400,-1712,6886,-2443⟩)) (.outside) (.branch (.leaf ⟨4041,-1386,-1676,6868,-2496⟩) (.leaf ⟨4047,-1382,-1710,6860,-2447⟩) (.leaf ⟨4039,-1369,-1673,6843,-2500⟩) (.leaf ⟨4044,-1365,-1708,6835,-2451⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2368,2432⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨4042,-1348,-1706,6811,-2455⟩) (.outside) (.leaf ⟨4039,-1331,-1704,6786,-2459⟩)) (.outside) (.branch (.outside) (.leaf ⟨4037,-1314,-1701,6762,-2463⟩) (.outside) (.outside))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2003100 box2003101 box2003102 box2003103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2003110 box2003111 box2003112 box2003113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2003120 box2003121 box2003122 box2003123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200313 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2003130 box2003131 box2003132 box2003133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2003300 box2003301 box2003302 box2003303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200331 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2003310 box2003311 box2003312 box2003313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200332 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.leaf ⟨4035,-1042,-1852,5985,-2298⟩) (.outside) (.leaf ⟨4033,-1026,-1847,5892,-2307⟩)) (.branch (.leaf ⟨4041,-1032,-1884,5842,-2282⟩) (.leaf ⟨4047,-1023,-1917,5666,-2274⟩) (.leaf ⟨4039,-1016,-1879,5747,-2293⟩) (.leaf ⟨4044,-1006,-1912,5575,-2284⟩)) (.branch (.outside) (.leaf ⟨4031,-1010,-1843,5790,-2316⟩) (.outside) (.outside)) (.branch (.leaf ⟨4036,-1000,-1875,5652,-2303⟩) (.leaf ⟨4042,-990,-1907,5470,-2296⟩) (.leaf ⟨4034,-984,-1870,5541,-2315⟩) (.leaf ⟨4039,-974,-1901,5371,-2308⟩))) (.outside) (.branch (.outside) (.branch (.leaf ⟨4031,-968,-1865,5433,-2327⟩) (.leaf ⟨4036,410,-3053,5266,-2321⟩) (.leaf ⟨4028,374,-3001,5320,-2340⟩) (.leaf ⟨4032,451,-3049,5167,-2334⟩)) (.outside) (.branch (.outside) (.leaf ⟨4029,489,-3042,5055,-2349⟩) (.outside) (.leaf ⟨4025,524,-3033,4949,-2365⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200333 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2003330 box2003331 box2003332 box2003333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201000 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4288,-2092,-2546,3340,-1029⟩) (.leaf ⟨4296,-2061,-2646,3236,-947⟩) (.leaf ⟨4283,-2041,-2539,3299,-1079⟩) (.leaf ⟨4292,-2026,-2641,3196,-1000⟩)) (.branch (.leaf ⟨4304,-2025,-2748,3128,-865⟩) (.leaf ⟨4312,-1971,-2848,3013,-785⟩) (.leaf ⟨4300,-1970,-2740,3088,-921⟩) (.leaf ⟨4307,-1913,-2839,2974,-843⟩)) (.branch (.leaf ⟨4278,-1983,-2532,3260,-1130⟩) (.leaf ⟨4287,-1975,-2633,3157,-1052⟩) (.leaf ⟨4274,-1941,-2525,3222,-1179⟩) (.leaf ⟨4282,-1903,-2624,3120,-1105⟩)) (.branch (.leaf ⟨4295,-1914,-2731,3049,-976⟩) (.leaf ⟨4303,-1854,-2831,2936,-901⟩) (.branch (.leaf ⟨4233,-1884,-2700,6277,-2140⟩) (.leaf ⟨4238,-1857,-2750,6185,-2091⟩) (.leaf ⟨4231,-1898,-2698,6243,-2123⟩) (.leaf ⟨4235,-1828,-2746,6151,-2077⟩)) (.branch (.leaf ⟨4242,-1825,-2800,6091,-2044⟩) (.leaf ⟨4247,-1789,-2849,5992,-1995⟩) (.leaf ⟨4240,-1794,-2795,6053,-2029⟩) (.leaf ⟨4244,-1757,-2845,5953,-1982⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201001 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4319,-1901,-2946,2893,-706⟩) (.leaf ⟨4325,-1814,-3044,2768,-629⟩) (.leaf ⟨4314,-1839,-2938,2855,-767⟩) (.leaf ⟨4321,-1749,-3036,2730,-693⟩)) (.branch (.leaf ⟨4331,-1714,-3139,2636,-553⟩) (.leaf ⟨4337,-1601,-3234,2499,-480⟩) (.leaf ⟨4327,-1644,-3132,2600,-620⟩) (.leaf ⟨4332,-1526,-3227,2463,-550⟩)) (.branch (.leaf ⟨4309,-1775,-2930,2818,-828⟩) (.leaf ⟨4316,-1680,-3028,2694,-756⟩) (.branch (.leaf ⟨4251,-1748,-2899,5891,-1946⟩) (.leaf ⟨4255,-1702,-2948,5786,-1898⟩) (.leaf ⟨4249,-1714,-2895,5847,-1934⟩) (.leaf ⟨4253,-1667,-2944,5740,-1886⟩)) (.branch (.leaf ⟨4259,-1652,-2998,5678,-1849⟩) (.leaf ⟨4263,-1599,-3047,5566,-1801⟩) (.leaf ⟨4257,-1616,-2994,5629,-1838⟩) (.leaf ⟨4261,-1561,-3044,5515,-1790⟩))) (.branch (.leaf ⟨4322,-1570,-3125,2565,-687⟩) (.leaf ⟨4327,-1447,-3222,2430,-619⟩) (.branch (.leaf ⟨4267,-1542,-3096,5451,-1752⟩) (.leaf ⟨4271,-1481,-3145,5332,-1703⟩) (.leaf ⟨4265,-1502,-3093,5397,-1742⟩) (.leaf ⟨4269,-1440,-3143,5276,-1694⟩)) (.leaf ⟨4322,-1362,-3217,2397,-688⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201002 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2010020 box2010021 box2010022 box2010023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201003 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2010030 box2010031 box2010032 box2010033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201010 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4342,-1476,-3326,2355,-409⟩) (.leaf ⟨4347,-1339,-3415,2206,-341⟩) (.leaf ⟨4337,-1396,-3321,2321,-482⟩) (.leaf ⟨4342,-1253,-3411,2173,-417⟩)) (.branch (.leaf ⟨4352,-1191,-3501,2050,-276⟩) (.leaf ⟨4356,-1031,-3582,1887,-214⟩) (.leaf ⟨4347,-1098,-3499,2019,-355⟩) (.leaf ⟨4351,-932,-3582,1858,-296⟩)) (.branch (.leaf ⟨4332,-1310,-3316,2289,-554⟩) (.leaf ⟨4337,-1161,-3409,2142,-492⟩) (.leaf ⟨4327,-1218,-3314,2258,-626⟩) (.leaf ⟨4332,-1061,-3409,2112,-567⟩)) (.branch (.leaf ⟨4342,-999,-3498,1989,-433⟩) (.leaf ⟨4346,-825,-3583,1831,-378⟩) (.leaf ⟨4336,-891,-3500,1961,-511⟩) (.leaf ⟨4340,-708,-3587,1805,-458⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201011 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4360,-860,-3658,1719,-156⟩) (.leaf ⟨4363,-678,-3727,1544,-103⟩) (.leaf ⟨4355,-754,-3659,1692,-242⟩) (.leaf ⟨4358,-564,-3730,1519,-191⟩)) (.branch (.leaf ⟨4367,-485,-3789,1362,-53⟩) (.leaf ⟨4370,-283,-3841,1174,-9⟩) (.leaf ⟨4361,-364,-3792,1339,-145⟩) (.leaf ⟨4364,-154,-3846,1154,-104⟩)) (.branch (.leaf ⟨4349,-638,-3662,1666,-326⟩) (.leaf ⟨4353,-441,-3734,1495,-279⟩) (.leaf ⟨4344,-513,-3668,1642,-409⟩) (.leaf ⟨4347,-306,-3742,1473,-365⟩)) (.branch (.leaf ⟨4356,-233,-3798,1318,-236⟩) (.leaf ⟨4358,-15,-3853,1135,-198⟩) (.leaf ⟨4350,-89,-3808,1299,-325⟩) (.leaf ⟨4356,137,-3863,1118,-290⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201012 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4322,-1119,-3315,2228,-697⟩) (.leaf ⟨4326,-953,-3412,2084,-640⟩) (.branch (.leaf ⟨4272,-1079,-3292,4704,-1538⟩) (.leaf ⟨4276,-996,-3343,4563,-1493⟩) (.leaf ⟨4270,-1023,-3296,4634,-1535⟩) (.leaf ⟨4273,-937,-3347,4495,-1491⟩)) (.leaf ⟨4321,-833,-3420,2058,-713⟩)) (.branch (.leaf ⟨4331,-773,-3506,1935,-587⟩) (.leaf ⟨4334,-580,-3596,1780,-537⟩) (.leaf ⟨4325,-642,-3518,1910,-663⟩) (.leaf ⟨4328,-438,-3611,1757,-616⟩)) (.branch (.branch (.leaf ⟨4267,-964,-3301,4567,-1533⟩) (.leaf ⟨4271,-875,-3353,4421,-1489⟩) (.leaf ⟨4265,-902,-3307,4494,-1530⟩) (.leaf ⟨4268,-810,-3361,4350,-1488⟩)) (.leaf ⟨4315,-700,-3436,2032,-785⟩) (.branch (.leaf ⟨4262,-836,-3316,4424,-1530⟩) (.leaf ⟨4265,-740,-3372,4278,-1488⟩) (.leaf ⟨4259,-766,-3328,4353,-1530⟩) (.leaf ⟨4262,-667,-3385,4205,-1489⟩)) (.leaf ⟨4308,-551,-3461,2008,-856⟩)) (.branch (.leaf ⟨4318,-497,-3538,1886,-737⟩) (.leaf ⟨4321,-281,-3634,1735,-693⟩) (.leaf ⟨4311,-334,-3567,1864,-811⟩) (.leaf ⟨4314,-105,-3668,1715,-770⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201013 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4338,-375,-3680,1619,-492⟩) (.leaf ⟨4340,-158,-3756,1453,-450⟩) (.leaf ⟨4331,-222,-3697,1598,-573⟩) (.leaf ⟨4334,5,-3776,1434,-534⟩)) (.branch (.leaf ⟨4345,69,-3822,1281,-413⟩) (.leaf ⟨4355,304,-3878,1103,-382⟩) (.leaf ⟨4344,242,-3844,1264,-500⟩) (.leaf ⟨4353,487,-3900,1089,-471⟩)) (.branch (.leaf ⟨4324,-52,-3724,1579,-653⟩) (.leaf ⟨4333,186,-3804,1417,-617⟩) (.leaf ⟨4322,136,-3761,1560,-732⟩) (.leaf ⟨4332,386,-3843,1401,-699⟩)) (.branch (.leaf ⟨4343,433,-3873,1249,-586⟩) (.leaf ⟨4352,687,-3930,1077,-560⟩) (.leaf ⟨4342,643,-3912,1236,-670⟩) (.leaf ⟨4351,905,-3968,1066,-647⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201020 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010200 box2010201 box2010202 box2010203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201021 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010210 box2010211 box2010212 box2010213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201022 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010220 box2010221 box2010222 box2010223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201023 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010230 box2010231 box2010232 box2010233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201030 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010300 box2010301 box2010302 box2010303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201031 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010310 box2010311 box2010312 box2010313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201032 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010320 box2010321 box2010322 box2010323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201033 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010330 box2010331 box2010332 box2010333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4372,-72,-3883,979,30⟩) (.leaf ⟨4379,148,-3913,777,63⟩) (.leaf ⟨4368,64,-3888,961,-69⟩) (.leaf ⟨4377,291,-3918,763,-39⟩)) (.branch (.leaf ⟨4386,374,-3929,569,89⟩) (.leaf ⟨4393,606,-3930,354,109⟩) (.leaf ⟨4384,524,-3934,558,-16⟩) (.leaf ⟨4391,762,-3935,347,0⟩)) (.branch (.leaf ⟨4367,212,-3895,946,-166⟩) (.leaf ⟨4375,445,-3925,750,-139⟩) (.leaf ⟨4365,372,-3906,932,-261⟩) (.leaf ⟨4373,612,-3936,739,-238⟩)) (.branch (.leaf ⟨4382,684,-3941,549,-119⟩) (.leaf ⟨4389,928,-3941,341,-106⟩) (.leaf ⟨4381,858,-3951,541,-221⟩) (.leaf ⟨4387,1108,-3949,337,-210⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4400,843,-3916,132,121⟩) (.leaf ⟨4406,1083,-3883,0,0⟩) (.leaf ⟨4398,1004,-3919,129,9⟩) (.leaf ⟨4404,1248,-3886,0,0⟩)) (.branch (.leaf ⟨4411,1325,-3832,0,0⟩) (.leaf ⟨4416,1567,-3761,0,0⟩) (.leaf ⟨4409,1494,-3833,0,0⟩) (.branch (.leaf ⟨4385,1634,-3781,0,0⟩) (.leaf ⟨4387,1756,-3739,0,0⟩) (.leaf ⟨4383,1722,-3780,0,0⟩) (.leaf ⟨4385,1844,-3738,0,0⟩))) (.branch (.leaf ⟨4396,1175,-3924,127,-100⟩) (.leaf ⟨4402,1424,-3889,0,0⟩) (.leaf ⟨4394,1359,-3930,127,-207⟩) (.leaf ⟨4399,1611,-3892,-89,-212⟩)) (.branch (.leaf ⟨4407,1673,-3834,0,0⟩) (.branch (.leaf ⟨4381,1812,-3780,0,0⟩) (.leaf ⟨4384,1935,-3737,0,0⟩) (.leaf ⟨4379,1905,-3779,0,0⟩) (.leaf ⟨4382,2028,-3736,0,0⟩)) (.leaf ⟨4404,1862,-3835,-310,-226⟩) (.branch (.leaf ⟨4377,2001,-3778,0,0⟩) (.leaf ⟨4380,2124,-3734,0,0⟩) (.leaf ⟨4375,2099,-3778,0,0⟩) (.leaf ⟨4378,2222,-3733,0,0⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4363,546,-3922,919,-355⟩) (.leaf ⟨4371,794,-3951,730,-335⟩) (.leaf ⟨4362,737,-3943,908,-448⟩) (.leaf ⟨4370,992,-3971,722,-430⟩)) (.branch (.leaf ⟨4379,1046,-3964,535,-320⟩) (.leaf ⟨4385,1301,-3960,334,-313⟩) (.leaf ⟨4377,1250,-3982,530,-419⟩) (.leaf ⟨4383,1508,-3975,333,-414⟩)) (.branch (.leaf ⟨4360,945,-3971,899,-539⟩) (.leaf ⟨4368,1206,-3997,715,-524⟩) (.leaf ⟨4359,1171,-4008,890,-628⟩) (.leaf ⟨4366,1437,-4030,710,-616⟩)) (.branch (.leaf ⟨4375,1469,-4005,527,-515⟩) (.leaf ⟨4381,1731,-3995,333,-513⟩) (.leaf ⟨4373,1704,-4035,525,-610⟩) (.leaf ⟨4379,1968,-4020,335,-610⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4391,1556,-3939,128,-313⟩) (.leaf ⟨4397,1811,-3898,-84,-321⟩) (.leaf ⟨4389,1767,-3950,131,-416⟩) (.leaf ⟨4395,2023,-3905,-77,-427⟩)) (.branch (.leaf ⟨4402,2064,-3837,-301,-337⟩) (.branch (.leaf ⟨4373,2199,-3777,0,0⟩) (.leaf ⟨4376,2323,-3731,0,0⟩) (.leaf ⟨4371,2303,-3777,0,0⟩) (.leaf ⟨4373,2426,-3730,0,0⟩)) (.leaf ⟨4399,2276,-3840,-290,-445⟩) (.branch (.leaf ⟨4369,2409,-3777,0,0⟩) (.leaf ⟨4371,2532,-3729,0,0⟩) (.leaf ⟨4367,2518,-3777,0,0⟩) (.leaf ⟨4369,2641,-3728,0,0⟩))) (.branch (.leaf ⟨4387,1991,-3965,134,-518⟩) (.leaf ⟨4392,2248,-3916,-69,-531⟩) (.leaf ⟨4384,2229,-3985,139,-618⟩) (.leaf ⟨4389,2486,-3929,-60,-633⟩)) (.branch (.leaf ⟨4396,2501,-3845,-278,-552⟩) (.leaf ⟨4400,2748,-3753,145,-800⟩) (.leaf ⟨4393,2737,-3853,-264,-656⟩) (.leaf ⟨4397,2981,-3755,46,-861⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201110 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2011100 box2011101 box2011102 box2011103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201111 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4408,2633,-3124,0,0⟩) (.leaf ⟨4409,2742,-3026,0,0⟩) (.leaf ⟨4406,2719,-3119,0,0⟩) (.leaf ⟨4408,2828,-3021,0,0⟩)) (.branch (.leaf ⟨4411,2849,-2922,0,0⟩) (.leaf ⟨4412,2953,-2811,0,0⟩) (.leaf ⟨4409,2934,-2916,0,0⟩) (.leaf ⟨4410,3038,-2805,0,0⟩)) (.branch (.leaf ⟨4404,2807,-3114,0,0⟩) (.leaf ⟨4406,2915,-3014,0,0⟩) (.leaf ⟨4402,2895,-3107,0,0⟩) (.leaf ⟨4404,3003,-3007,0,0⟩)) (.branch (.leaf ⟨4407,3021,-2909,0,0⟩) (.leaf ⟨4408,3124,-2797,0,0⟩) (.leaf ⟨4405,3108,-2901,0,0⟩) (.leaf ⟨4406,3211,-2789,0,0⟩))) (.branch (.branch (.leaf ⟨4413,3054,-2694,0,0⟩) (.leaf ⟨4414,3153,-2571,0,0⟩) (.leaf ⟨4411,3139,-2687,0,0⟩) (.leaf ⟨4412,3237,-2564,0,0⟩)) (.leaf ⟨4435,3337,-2371,-1004,-1081⟩) (.leaf ⟨4431,3316,-2614,-936,-993⟩) (.leaf ⟨4432,3504,-2352,-1182,-1112⟩)) (.branch (.branch (.leaf ⟨4400,2985,-3100,0,0⟩) (.leaf ⟨4402,3093,-2999,0,0⟩) (.leaf ⟨4398,3077,-3092,0,0⟩) (.leaf ⟨4399,3183,-2991,0,0⟩)) (.leaf ⟨4427,3293,-2832,-851,-929⟩) (.branch (.leaf ⟨4396,3170,-3083,0,0⟩) (.leaf ⟨4397,3275,-2981,0,0⟩) (.leaf ⟨4394,3264,-3074,0,0⟩) (.leaf ⟨4395,3368,-2971,0,0⟩)) (.leaf ⟨4424,3474,-2811,-996,-975⟩)) (.branch (.leaf ⟨4428,3489,-2593,-1099,-1032⟩) (.leaf ⟨4428,3673,-2329,-1340,-1153⟩) (.leaf ⟨4425,3666,-2569,-1242,-1078⟩) (.leaf ⟨4425,3844,-2303,-1482,-1199⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201112 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4378,2445,-3680,0,0⟩) (.leaf ⟨4380,2566,-3623,0,0⟩) (.leaf ⟨4376,2548,-3678,0,0⟩) (.leaf ⟨4378,2669,-3620,0,0⟩)) (.leaf ⟨4413,2795,-3525,-122,-755⟩) (.leaf ⟨4407,2768,-3645,7,-771⟩) (.leaf ⟨4410,3003,-3514,-244,-809⟩)) (.branch (.branch (.leaf ⟨4385,2919,-3418,0,0⟩) (.leaf ⟨4387,3033,-3339,0,0⟩) (.leaf ⟨4383,3020,-3412,0,0⟩) (.leaf ⟨4385,3132,-3331,0,0⟩)) (.leaf ⟨4418,3248,-3203,-627,-864⟩) (.leaf ⟨4412,3230,-3361,-491,-860⟩) (.leaf ⟨4414,3448,-3184,-737,-923⟩)) (.branch (.leaf ⟨4404,2988,-3640,-103,-829⟩) (.leaf ⟨4406,3219,-3504,-345,-870⟩) (.leaf ⟨4400,3217,-3635,-192,-893⟩) (.leaf ⟨4403,3443,-3493,-430,-936⟩)) (.branch (.leaf ⟨4409,3442,-3345,-589,-922⟩) (.leaf ⟨4410,3653,-3164,-828,-988⟩) (.leaf ⟨4405,3660,-3329,-666,-992⟩) (.leaf ⟨4406,3865,-3143,-900,-1059⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201113 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4419,3459,-3007,-874,-939⟩) (.leaf ⟨4420,3659,-2787,-1119,-1029⟩) (.leaf ⟨4415,3654,-2984,-980,-1000⟩) (.leaf ⟨4416,3848,-2761,-1221,-1090⟩)) (.branch (.leaf ⟨4421,3845,-2543,-1362,-1133⟩) (.leaf ⟨4421,4017,-2274,-1600,-1253⟩) (.leaf ⟨4417,4028,-2513,-1461,-1195⟩) (.leaf ⟨4417,4193,-2242,-1697,-1315⟩)) (.branch (.leaf ⟨4412,3854,-2960,-1068,-1066⟩) (.leaf ⟨4412,4041,-2732,-1303,-1158⟩) (.leaf ⟨4407,4058,-2934,-1133,-1139⟩) (.leaf ⟨4408,4237,-2702,-1366,-1231⟩)) (.branch (.leaf ⟨4413,4213,-2482,-1540,-1263⟩) (.leaf ⟨4413,4371,-2208,-1772,-1383⟩) (.leaf ⟨4409,4402,-2448,-1597,-1337⟩) (.leaf ⟨4409,4550,-2171,-1825,-1457⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2011200 box2011201 box2011202 box2011203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4382,2480,-4008,146,-715⟩) (.leaf ⟨4386,2735,-3946,-50,-733⟩) (.leaf ⟨4379,2741,-4035,153,-811⟩) (.leaf ⟨4383,2994,-3965,-39,-831⟩)) (.branch (.leaf ⟨4390,2983,-3863,198,-902⟩) (.leaf ⟨4394,3223,-3758,-35,-926⟩) (.leaf ⟨4387,3238,-3875,125,-969⟩) (.leaf ⟨4390,3473,-3762,-99,-998⟩)) (.branch (.leaf ⟨4376,3010,-4064,161,-905⟩) (.leaf ⟨4380,3260,-3987,-27,-927⟩) (.leaf ⟨4373,3283,-4095,171,-998⟩) (.leaf ⟨4377,3529,-4009,234,-1091⟩)) (.branch (.leaf ⟨4383,3500,-3888,69,-1041⟩) (.leaf ⟨4386,3730,-3768,-149,-1072⟩) (.leaf ⟨4380,3765,-3902,24,-1116⟩) (.leaf ⟨4382,3990,-3774,-185,-1150⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2011220 box2011221 box2011222 box2011223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4369,3557,-4124,181,-1088⟩) (.leaf ⟨4373,3800,-4030,195,-1165⟩) (.leaf ⟨4365,3825,-4150,192,-1177⟩) (.leaf ⟨4368,4066,-4048,168,-1242⟩)) (.branch (.leaf ⟨4375,4031,-3915,-6,-1194⟩) (.leaf ⟨4378,4251,-3779,-210,-1230⟩) (.leaf ⟨4371,4294,-3925,-28,-1273⟩) (.leaf ⟨4373,4510,-3781,-223,-1312⟩)) (.branch (.leaf ⟨4361,4084,-4169,204,-1263⟩) (.leaf ⟨4363,4323,-4060,150,-1321⟩) (.leaf ⟨4356,4327,-4178,321,-1372⟩) (.leaf ⟨4358,4566,-4064,139,-1399⟩)) (.branch (.leaf ⟨4366,4549,-3931,-40,-1353⟩) (.leaf ⟨4367,4762,-3780,-229,-1395⟩) (.leaf ⟨4360,4792,-3929,-44,-1434⟩) (.leaf ⟨4362,5004,-3773,-228,-1477⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201130 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4396,3454,-3631,-265,-962⟩) (.leaf ⟨4399,3675,-3483,-497,-1008⟩) (.leaf ⟨4393,3698,-3628,-324,-1036⟩) (.leaf ⟨4395,3912,-3473,-547,-1085⟩)) (.branch (.leaf ⟨4401,3884,-3313,-726,-1066⟩) (.leaf ⟨4402,4082,-3121,-954,-1135⟩) (.leaf ⟨4396,4115,-3297,-768,-1145⟩) (.leaf ⟨4398,4304,-3098,-992,-1215⟩)) (.branch (.leaf ⟨4388,3949,-3626,-365,-1114⟩) (.leaf ⟨4390,4155,-3464,-581,-1165⟩) (.leaf ⟨4384,4203,-3624,-394,-1194⟩) (.leaf ⟨4386,4402,-3454,-604,-1248⟩)) (.branch (.leaf ⟨4392,4350,-3280,-798,-1227⟩) (.leaf ⟨4393,4530,-3076,-1014,-1299⟩) (.leaf ⟨4387,4588,-3263,-813,-1311⟩) (.leaf ⟨4388,4760,-3052,-1023,-1385⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201131 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4403,4267,-2907,-1182,-1216⟩) (.leaf ⟨4404,4438,-2671,-1409,-1310⟩) (.leaf ⟨4398,4480,-2879,-1212,-1298⟩) (.leaf ⟨4399,4641,-2638,-1434,-1393⟩)) (.branch (.leaf ⟨4404,4593,-2413,-1634,-1417⟩) (.leaf ⟨4404,4732,-2133,-1857,-1536⟩) (.leaf ⟨4399,4787,-2377,-1654,-1500⟩) (.leaf ⟨4399,4916,-2094,-1872,-1620⟩)) (.branch (.leaf ⟨4394,4697,-2851,-1229,-1383⟩) (.leaf ⟨4394,4848,-2605,-1444,-1478⟩) (.leaf ⟨4389,4917,-2821,-1233,-1470⟩) (.leaf ⟨4389,5058,-2571,-1442,-1566⟩)) (.branch (.leaf ⟨4394,4983,-2339,-1658,-1586⟩) (.leaf ⟨4394,5101,-2053,-1871,-1706⟩) (.leaf ⟨4389,5182,-2300,-1650,-1674⟩) (.leaf ⟨4388,5288,-2011,-1857,-1794⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201132 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4379,4458,-3622,-411,-1277⟩) (.leaf ⟨4381,4651,-3444,-615,-1332⟩) (.leaf ⟨4374,4712,-3617,-419,-1360⟩) (.leaf ⟨4376,4899,-3432,-616,-1417⟩)) (.branch (.leaf ⟨4382,4829,-3246,-818,-1397⟩) (.leaf ⟨4383,4992,-3029,-1021,-1472⟩) (.leaf ⟨4377,5070,-3228,-813,-1484⟩) (.leaf ⟨4378,5225,-3004,-1011,-1560⟩)) (.branch (.leaf ⟨4369,4960,-3609,-419,-1444⟩) (.leaf ⟨4370,5143,-3418,-610,-1503⟩) (.leaf ⟨4363,5200,-3596,-412,-1529⟩) (.leaf ⟨4364,5380,-3399,-597,-1589⟩)) (.branch (.leaf ⟨4371,5308,-3207,-801,-1571⟩) (.leaf ⟨4372,5456,-2977,-993,-1648⟩) (.leaf ⟨4365,5541,-3183,-783,-1657⟩) (.leaf ⟨4366,5684,-2948,-969,-1736⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201133 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4384,5139,-2792,-1225,-1558⟩) (.leaf ⟨4384,5269,-2536,-1428,-1655⟩) (.leaf ⟨4378,5362,-2761,-1208,-1647⟩) (.leaf ⟨4378,5483,-2500,-1406,-1744⟩)) (.branch (.leaf ⟨4384,5382,-2261,-1631,-1763⟩) (.leaf ⟨4383,5477,-1968,-1832,-1883⟩) (.leaf ⟨4378,5585,-2221,-1602,-1853⟩) (.leaf ⟨4377,5668,-1924,-1798,-1973⟩)) (.branch (.leaf ⟨4372,5586,-2729,-1185,-1736⟩) (.leaf ⟨4372,5697,-2463,-1376,-1833⟩) (.leaf ⟨4366,5807,-2695,-1155,-1824⟩) (.leaf ⟨4366,5910,-2424,-1341,-1922⟩)) (.branch (.leaf ⟨4372,5788,-2179,-1567,-1942⟩) (.leaf ⟨4371,5860,-1879,-1757,-2062⟩) (.leaf ⟨4366,5992,-2137,-1527,-2030⟩) (.leaf ⟨4365,6054,-1833,-1711,-2149⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012000 box2012001 box2012002 box2012003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012010 box2012011 box2012012 box2012013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012020 box2012021 box2012022 box2012023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012030 box2012031 box2012032 box2012033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201210 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012100 box2012101 box2012102 box2012103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201211 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012110 box2012111 box2012112 box2012113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201212 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012120 box2012121 box2012122 box2012123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201213 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012130 box2012131 box2012132 box2012133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012200 box2012201 box2012202 box2012203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012210 box2012211 box2012212 box2012213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2012220 box2012221 box2012222 box2012223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2012230 box2012231 box2012232 box2012233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012300 box2012301 box2012302 box2012303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012310 box2012311 box2012312 box2012313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2012320 box2012321 box2012322 box2012323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4143,3387,-3821,1489,-2138⟩) (.leaf ⟨4145,3498,-3807,1426,-2139⟩) (.leaf ⟨4138,3388,-3771,1485,-2166⟩) (.leaf ⟨4140,3498,-3757,1422,-2167⟩)) (.branch (.leaf ⟨4147,3610,-3791,1363,-2141⟩) (.leaf ⟨4149,3723,-3772,1300,-2144⟩) (.leaf ⟨4142,3609,-3740,1360,-2169⟩) (.leaf ⟨4144,3720,-3720,1298,-2173⟩)) (.branch (.leaf ⟨4133,3388,-3722,1481,-2194⟩) (.leaf ⟨4135,3496,-3706,1420,-2195⟩) (.leaf ⟨4128,3387,-3672,1478,-2221⟩) (.leaf ⟨4129,3494,-3656,1417,-2223⟩)) (.branch (.leaf ⟨4137,3606,-3689,1358,-2198⟩) (.leaf ⟨4138,3716,-3668,1297,-2201⟩) (.leaf ⟨4131,3602,-3638,1357,-2226⟩) (.leaf ⟨4133,3711,-3617,1296,-2230⟩))) (.branch (.leaf ⟨4225,3892,-3712,1195,-2164⟩) (.leaf ⟨4228,4122,-3658,1072,-2177⟩) (.leaf ⟨4215,3880,-3607,1197,-2223⟩) (.leaf ⟨4217,4105,-3550,1077,-2236⟩)) (.branch (.branch (.leaf ⟨4122,3384,-3622,1475,-2249⟩) (.leaf ⟨4124,3490,-3606,1415,-2251⟩) (.leaf ⟨4117,3380,-3573,1473,-2276⟩) (.leaf ⟨4119,3485,-3555,1414,-2279⟩)) (.leaf ⟨4201,3647,-3550,1317,-2270⟩) (.branch (.leaf ⟨4112,3376,-3523,1471,-2303⟩) (.leaf ⟨4114,3479,-3505,1413,-2306⟩) (.leaf ⟨4107,3370,-3474,1469,-2330⟩) (.leaf ⟨4108,3473,-3455,1412,-2334⟩)) (.leaf ⟨4190,3632,-3448,1319,-2326⟩)) (.branch (.leaf ⟨4204,3864,-3502,1201,-2281⟩) (.leaf ⟨4206,4083,-3443,1083,-2295⟩) (.leaf ⟨4193,3844,-3398,1205,-2337⟩) (.leaf ⟨4195,4058,-3337,1090,-2353⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201300 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2013000 box2013001 box2013002 box2013003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201301 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4350,4551,-4176,311,-1449⟩) (.leaf ⟨4352,4790,-4057,135,-1478⟩) (.leaf ⟨4343,4751,-4160,307,-1526⟩) (.leaf ⟨4346,4992,-4038,136,-1557⟩)) (.branch (.leaf ⟨4354,5017,-3917,-43,-1515⟩) (.leaf ⟨4356,5230,-3757,-221,-1560⟩) (.leaf ⟨4347,5221,-3895,-36,-1595⟩) (.leaf ⟨4349,5436,-3731,-209,-1641⟩)) (.branch (.leaf ⟨4336,4924,-4129,308,-1602⟩) (.leaf ⟨4338,5168,-4004,142,-1635⟩) (.leaf ⟨4329,5068,-4082,312,-1678⟩) (.leaf ⟨4331,5315,-3956,151,-1712⟩)) (.branch (.leaf ⟨4340,5400,-3859,-26,-1675⟩) (.leaf ⟨4342,5619,-3694,-194,-1722⟩) (.leaf ⟨4333,5551,-3810,-12,-1753⟩) (.leaf ⟨4335,5775,-3645,-176,-1802⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201302 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4241,4042,-4378,1016,-1660⟩) (.leaf ⟨4243,4176,-4354,935,-1664⟩) (.leaf ⟨4236,4093,-4349,1008,-1693⟩) (.leaf ⟨4239,4227,-4324,928,-1697⟩)) (.branch (.leaf ⟨4245,4309,-4326,855,-1668⟩) (.leaf ⟨4247,4442,-4293,774,-1675⟩) (.leaf ⟨4241,4360,-4295,849,-1703⟩) (.leaf ⟨4243,4492,-4262,770,-1709⟩)) (.branch (.leaf ⟨4232,4139,-4317,1000,-1726⟩) (.leaf ⟨4234,4271,-4291,922,-1731⟩) (.leaf ⟨4227,4178,-4281,994,-1759⟩) (.leaf ⟨4229,4309,-4254,918,-1764⟩)) (.branch (.leaf ⟨4236,4404,-4261,845,-1737⟩) (.leaf ⟨4238,4536,-4227,767,-1744⟩) (.leaf ⟨4231,4441,-4223,841,-1771⟩) (.leaf ⟨4233,4573,-4188,765,-1778⟩))) (.branch (.leaf ⟨4315,4666,-4221,631,-1702⟩) (.leaf ⟨4318,4927,-4130,476,-1724⟩) (.leaf ⟨4307,4752,-4149,633,-1773⟩) (.leaf ⟨4309,5013,-4056,482,-1797⟩)) (.branch (.branch (.leaf ⟨4222,4211,-4242,989,-1792⟩) (.leaf ⟨4224,4342,-4214,914,-1798⟩) (.leaf ⟨4217,4239,-4200,985,-1825⟩) (.leaf ⟨4219,4369,-4171,911,-1831⟩)) (.leaf ⟨4295,4553,-4144,783,-1823⟩) (.branch (.leaf ⟨4211,4262,-4155,982,-1858⟩) (.leaf ⟨4213,4392,-4126,909,-1864⟩) (.leaf ⟨4206,4281,-4109,980,-1890⟩) (.leaf ⟨4208,4409,-4079,908,-1897⟩)) (.leaf ⟨4285,4595,-4052,786,-1891⟩)) (.branch (.leaf ⟨4297,4814,-4065,637,-1843⟩) (.leaf ⟨4300,5074,-3970,490,-1868⟩) (.leaf ⟨4288,4854,-3971,644,-1912⟩) (.leaf ⟨4290,5112,-3875,500,-1939⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201303 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4320,5184,-4021,320,-1753⟩) (.leaf ⟨4323,5433,-3894,162,-1789⟩) (.leaf ⟨4312,5271,-3946,330,-1827⟩) (.leaf ⟨4314,5522,-3819,177,-1864⟩)) (.branch (.leaf ⟨4325,5673,-3748,4,-1831⟩) (.leaf ⟨4327,5903,-3582,-155,-1880⟩) (.leaf ⟨4316,5767,-3673,22,-1907⟩) (.leaf ⟨4318,6001,-3508,-133,-1957⟩)) (.branch (.leaf ⟨4302,5332,-3860,342,-1900⟩) (.leaf ⟨4305,5585,-3732,192,-1937⟩) (.leaf ⟨4293,5369,-3763,356,-1971⟩) (.leaf ⟨4295,5623,-3635,210,-2010⟩)) (.branch (.leaf ⟨4307,5832,-3586,42,-1981⟩) (.leaf ⟨4309,6070,-3423,-109,-2032⟩) (.leaf ⟨4298,5872,-3490,63,-2054⟩) (.leaf ⟨4300,6113,-3328,-84,-2106⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201310 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4357,5427,-3576,-400,-1612⟩) (.leaf ⟨4358,5606,-3375,-580,-1673⟩) (.leaf ⟨4351,5635,-3548,-383,-1695⟩) (.leaf ⟨4352,5816,-3344,-558,-1757⟩)) (.branch (.leaf ⟨4359,5766,-3155,-760,-1743⟩) (.leaf ⟨4360,5906,-2915,-941,-1822⟩) (.leaf ⟨4353,5977,-3120,-733,-1828⟩) (.leaf ⟨4353,6117,-2878,-909,-1907⟩)) (.branch (.leaf ⟨4344,5822,-3509,-363,-1777⟩) (.leaf ⟨4345,6007,-3304,-533,-1840⟩) (.leaf ⟨4336,5984,-3459,-340,-1857⟩) (.leaf ⟨4337,6174,-3253,-506,-1921⟩)) (.branch (.leaf ⟨4346,6172,-3078,-703,-1911⟩) (.leaf ⟨4346,6313,-2834,-874,-1991⟩) (.leaf ⟨4338,6345,-3028,-671,-1993⟩) (.leaf ⟨4339,6492,-2783,-837,-2073⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201311 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4360,6024,-2658,-1122,-1910⟩) (.leaf ⟨4360,6121,-2383,-1302,-2009⟩) (.leaf ⟨4353,6233,-2617,-1084,-1996⟩) (.leaf ⟨4353,6326,-2339,-1260,-2094⟩)) (.branch (.leaf ⟨4359,6195,-2092,-1482,-2117⟩) (.leaf ⟨4358,6247,-1786,-1660,-2236⟩) (.leaf ⟨4352,6395,-2045,-1434,-2202⟩) (.leaf ⟨4351,6440,-1736,-1607,-2321⟩)) (.branch (.leaf ⟨4346,6431,-2571,-1045,-2080⟩) (.leaf ⟨4346,6523,-2291,-1215,-2178⟩) (.leaf ⟨4339,6613,-2519,-1003,-2162⟩) (.leaf ⟨4338,6708,-2238,-1168,-2260⟩)) (.branch (.leaf ⟨4345,6589,-1995,-1384,-2286⟩) (.leaf ⟨4344,6629,-1685,-1552,-2403⟩) (.leaf ⟨4338,6775,-1941,-1332,-2367⟩) (.leaf ⟨4336,6813,-1629,-1495,-2484⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201312 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4328,6117,-3397,-315,-1936⟩) (.leaf ⟨4329,6315,-3192,-476,-2001⟩) (.leaf ⟨4320,6222,-3324,-289,-2014⟩) (.leaf ⟨4321,6427,-3120,-446,-2079⟩)) (.branch (.leaf ⟨4330,6493,-2967,-638,-2073⟩) (.leaf ⟨4331,6647,-2723,-799,-2153⟩) (.leaf ⟨4322,6614,-2897,-603,-2151⟩) (.leaf ⟨4322,6777,-2655,-760,-2232⟩)) (.branch (.leaf ⟨4311,6297,-3240,-261,-2090⟩) (.leaf ⟨4312,6510,-3039,-414,-2155⟩) (.leaf ⟨4302,6345,-3147,-233,-2164⟩) (.leaf ⟨4303,6565,-2948,-381,-2229⟩)) (.branch (.leaf ⟨4313,6705,-2818,-567,-2228⟩) (.leaf ⟨4314,6879,-2577,-719,-2308⟩) (.leaf ⟨4304,6768,-2729,-530,-2302⟩) (.leaf ⟨4305,6952,-2492,-679,-2383⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201313 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4331,6776,-2460,-960,-2242⟩) (.leaf ⟨4330,6877,-2179,-1120,-2340⟩) (.leaf ⟨4323,6915,-2393,-916,-2320⟩) (.leaf ⟨4322,7025,-2114,-1072,-2418⟩)) (.branch (.leaf ⟨4330,6948,-1882,-1280,-2447⟩) (.leaf ⟨4329,6987,-1570,-1438,-2563⟩) (.leaf ⟨4322,7103,-1818,-1227,-2524⟩) (.leaf ⟨4321,7148,-1506,-1380,-2639⟩)) (.branch (.leaf ⟨4314,7028,-2318,-872,-2397⟩) (.leaf ⟨4314,7149,-2041,-1023,-2494⟩) (.leaf ⟨4305,7112,-2236,-827,-2471⟩) (.leaf ⟨4305,7245,-1961,-974,-2568⟩)) (.branch (.leaf ⟨4313,7237,-1747,-1173,-2599⟩) (.leaf ⟨4312,7292,-1437,-1322,-2714⟩) (.leaf ⟨4304,7347,-1670,-1120,-2672⟩) (.leaf ⟨4303,7413,-1362,-1264,-2786⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201320 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4273,4365,-4021,928,-1941⟩) (.leaf ⟨4275,4619,-3952,790,-1958⟩) (.leaf ⟨4262,4378,-3918,931,-2006⟩) (.leaf ⟨4265,4628,-3847,797,-2024⟩)) (.branch (.leaf ⟨4278,4875,-3869,652,-1980⟩) (.leaf ⟨4280,5131,-3772,512,-2008⟩) (.leaf ⟨4267,4880,-3762,661,-2047⟩) (.leaf ⟨4270,5133,-3664,524,-2076⟩)) (.branch (.leaf ⟨4252,4379,-3811,935,-2069⟩) (.leaf ⟨4254,4625,-3738,804,-2089⟩) (.leaf ⟨4241,4371,-3702,941,-2132⟩) (.leaf ⟨4244,4612,-3627,813,-2152⟩)) (.branch (.leaf ⟨4257,4873,-3652,672,-2113⟩) (.leaf ⟨4260,5122,-3552,538,-2142⟩) (.leaf ⟨4246,4855,-3539,683,-2177⟩) (.leaf ⟨4249,5100,-3438,553,-2208⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201321 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4283,5386,-3660,371,-2041⟩) (.leaf ⟨4286,5639,-3532,228,-2081⟩) (.leaf ⟨4273,5386,-3551,387,-2110⟩) (.leaf ⟨4275,5637,-3422,248,-2150⟩)) (.branch (.leaf ⟨4288,5889,-3387,85,-2126⟩) (.leaf ⟨4290,6132,-3225,-59,-2178⟩) (.leaf ⟨4278,5886,-3278,108,-2196⟩) (.leaf ⟨4280,6130,-3117,-32,-2249⟩)) (.branch (.leaf ⟨4262,5371,-3438,404,-2177⟩) (.leaf ⟨4265,5620,-3309,268,-2218⟩) (.leaf ⟨4252,5345,-3323,421,-2244⟩) (.leaf ⟨4254,5590,-3194,289,-2285⟩)) (.branch (.leaf ⟨4267,5867,-3165,132,-2265⟩) (.leaf ⟨4269,6110,-3005,-5,-2318⟩) (.leaf ⟨4257,5835,-3051,156,-2332⟩) (.leaf ⟨4259,6076,-2891,22,-2385⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201322 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4230,4355,-3593,948,-2193⟩) (.leaf ⟨4233,4591,-3515,822,-2215⟩) (.leaf ⟨4219,4333,-3483,956,-2254⟩) (.leaf ⟨4222,4564,-3404,833,-2276⟩)) (.branch (.leaf ⟨4236,4829,-3426,696,-2241⟩) (.leaf ⟨4238,5069,-3324,568,-2272⟩) (.leaf ⟨4225,4797,-3313,709,-2303⟩) (.leaf ⟨4228,5032,-3210,584,-2335⟩)) (.branch (.leaf ⟨4209,4306,-3374,964,-2313⟩) (.leaf ⟨4211,4532,-3293,844,-2336⟩) (.leaf ⟨4198,4276,-3266,974,-2372⟩) (.leaf ⟨4200,4496,-3184,856,-2396⟩)) (.branch (.leaf ⟨4214,4760,-3201,723,-2364⟩) (.leaf ⟨4217,4989,-3097,601,-2396⟩) (.leaf ⟨4203,4719,-3090,737,-2424⟩) (.leaf ⟨4206,4943,-2985,618,-2457⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4241,5310,-3208,440,-2308⟩) (.leaf ⟨4243,5551,-3079,310,-2350⟩) (.leaf ⟨4230,5268,-3093,459,-2372⟩) (.leaf ⟨4232,5504,-2963,332,-2414⟩)) (.branch (.leaf ⟨4246,5791,-2935,180,-2398⟩) (.leaf ⟨4248,6030,-2776,49,-2451⟩) (.leaf ⟨4235,5740,-2820,205,-2462⟩) (.leaf ⟨4236,5974,-2661,77,-2515⟩)) (.branch (.leaf ⟨4219,5220,-2979,478,-2434⟩) (.leaf ⟨4221,5451,-2849,354,-2476⟩) (.leaf ⟨4208,5168,-2867,498,-2495⟩) (.leaf ⟨4210,5394,-2737,377,-2538⟩)) (.branch (.leaf ⟨4223,5682,-2705,230,-2525⟩) (.leaf ⟨4225,5912,-2547,105,-2578⟩) (.leaf ⟨4212,5620,-2593,255,-2586⟩) (.leaf ⟨4214,5845,-2435,134,-2640⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201330 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4292,6368,-3046,-203,-2237⟩) (.leaf ⟨4293,6592,-2849,-348,-2302⟩) (.leaf ⟨4282,6368,-2940,-173,-2308⟩) (.leaf ⟨4283,6596,-2744,-314,-2373⟩)) (.branch (.leaf ⟨4294,6803,-2633,-493,-2375⟩) (.leaf ⟨4295,6996,-2399,-638,-2455⟩) (.leaf ⟨4284,6812,-2531,-456,-2446⟩) (.leaf ⟨4285,7013,-2300,-596,-2526⟩)) (.branch (.leaf ⟨4271,6348,-2829,-143,-2377⟩) (.leaf ⟨4273,6579,-2636,-281,-2443⟩) (.leaf ⟨4260,6313,-2716,-112,-2445⟩) (.leaf ⟨4262,6544,-2524,-246,-2510⟩)) (.branch (.leaf ⟨4274,6799,-2425,-418,-2516⟩) (.leaf ⟨4275,7005,-2196,-555,-2595⟩) (.leaf ⟨4263,6766,-2315,-380,-2583⟩) (.leaf ⟨4264,6976,-2089,-514,-2663⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201331 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4295,7167,-2146,-782,-2543⟩) (.leaf ⟨4295,7313,-1875,-925,-2639⟩) (.leaf ⟨4285,7194,-2050,-736,-2614⟩) (.leaf ⟨4285,7352,-1782,-875,-2709⟩)) (.branch (.leaf ⟨4295,7428,-1586,-1066,-2744⟩) (.leaf ⟨4294,7510,-1282,-1206,-2856⟩) (.leaf ⟨4285,7482,-1498,-1013,-2813⟩) (.leaf ⟨4285,7578,-1197,-1148,-2924⟩)) (.branch (.leaf ⟨4275,7195,-1950,-691,-2683⟩) (.leaf ⟨4275,7363,-1686,-826,-2777⟩) (.leaf ⟨4264,7172,-1846,-646,-2749⟩) (.leaf ⟨4265,7349,-1585,-778,-2843⟩)) (.branch (.leaf ⟨4275,7506,-1404,-960,-2880⟩) (.leaf ⟨4275,7618,-1107,-1091,-2990⟩) (.leaf ⟨4265,7503,-1308,-907,-2945⟩) (.leaf ⟨4265,7629,-1014,-1035,-3054⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201332 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4249,6265,-2602,-81,-2511⟩) (.leaf ⟨4251,6494,-2411,-212,-2576⟩) (.leaf ⟨4238,6206,-2488,-50,-2575⟩) (.leaf ⟨4239,6433,-2299,-178,-2641⟩)) (.branch (.leaf ⟨4252,6716,-2205,-343,-2649⟩) (.leaf ⟨4253,6929,-1981,-473,-2728⟩) (.leaf ⟨4241,6654,-2094,-305,-2713⟩) (.leaf ⟨4241,6867,-1872,-432,-2792⟩)) (.branch (.leaf ⟨4227,6140,-2375,-19,-2638⟩) (.leaf ⟨4228,6363,-2187,-144,-2704⟩) (.leaf ⟨4215,6067,-2263,12,-2700⟩) (.leaf ⟨4216,6287,-2076,-110,-2765⟩)) (.branch (.leaf ⟨4229,6582,-1983,-268,-2776⟩) (.leaf ⟨4230,6793,-1764,-391,-2854⟩) (.leaf ⟨4217,6501,-1875,-230,-2837⟩) (.leaf ⟨4218,6710,-1658,-350,-2915⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201333 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4253,7129,-1741,-602,-2814⟩) (.leaf ⟨4254,7312,-1483,-729,-2908⟩) (.leaf ⟨4242,7069,-1635,-557,-2878⟩) (.leaf ⟨4243,7256,-1380,-681,-2970⟩)) (.branch (.leaf ⟨4254,7476,-1209,-855,-3008⟩) (.leaf ⟨4254,7614,-919,-979,-3116⟩) (.leaf ⟨4243,7426,-1110,-803,-3070⟩) (.leaf ⟨4244,7574,-823,-923,-3176⟩)) (.branch (.leaf ⟨4231,6995,-1529,-513,-2939⟩) (.leaf ⟨4232,7185,-1278,-633,-3031⟩) (.leaf ⟨4219,6910,-1425,-469,-2999⟩) (.leaf ⟨4220,7100,-1176,-586,-3090⟩)) (.branch (.leaf ⟨4232,7359,-1010,-752,-3129⟩) (.leaf ⟨4232,7514,-727,-868,-3235⟩) (.leaf ⟨4221,7277,-912,-701,-3187⟩) (.leaf ⟨4221,7437,-633,-814,-3291⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2560,2624⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2021110 box2021111 box2021112 box2021113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2624,2688⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨4000,1011,-2976,3583,-2554⟩) (.outside) (.leaf ⟨3995,1026,-2950,3523,-2576⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨4002,1077,-2998,3465,-2558⟩) (.leaf ⟨4005,1144,-3019,3334,-2565⟩) (.leaf ⟨3998,1091,-2971,3408,-2580⟩) (.leaf ⟨4001,1157,-2990,3286,-2586⟩)) (.branch (.leaf ⟨4008,1212,-3038,3203,-2571⟩) (.leaf ⟨4010,1281,-3056,3083,-2576⟩) (.leaf ⟨4003,1224,-3009,3167,-2591⟩) (.leaf ⟨4005,1321,-3041,3050,-2595⟩)) (.branch (.leaf ⟨3993,1139,-2962,3358,-2601⟩) (.leaf ⟨3996,1170,-2962,3244,-2606⟩) (.leaf ⟨3989,1117,-2915,3302,-2624⟩) (.leaf ⟨3991,1209,-2947,3203,-2627⟩)) (.branch (.leaf ⟨3998,1264,-2994,3132,-2611⟩) (.leaf ⟨4001,1303,-2996,3016,-2616⟩) (.leaf ⟨3994,1246,-2949,3094,-2632⟩) (.leaf ⟨3996,1313,-2965,2988,-2636⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3987,1192,-2904,3158,-2649⟩) (.outside) (.leaf ⟨3983,1202,-2875,3114,-2671⟩)) (.branch (.leaf ⟨3989,1257,-2920,3061,-2652⟩) (.leaf ⟨3992,1322,-2935,2957,-2657⟩) (.leaf ⟨3985,1266,-2890,3025,-2673⟩) (.leaf ⟨3987,1331,-2904,2931,-2677⟩)) (.branch (.outside) (.leaf ⟨3978,1212,-2846,3074,-2693⟩) (.outside) (.outside)) (.branch (.leaf ⟨3980,1275,-2861,2993,-2694⟩) (.leaf ⟨3983,1339,-2874,2902,-2697⟩) (.leaf ⟨3976,1283,-2831,2957,-2716⟩) (.leaf ⟨3978,1347,-2844,2877,-2718⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203000 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2030000 box2030001 box2030002 box2030003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203001 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2030010 box2030011 box2030012 box2030013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203002 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2030020 box2030021 box2030022 box2030023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203003 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2030030 box2030031 box2030032 box2030033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203010 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2030100 box2030101 box2030102 box2030103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203011 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4177,3411,-3391,1433,-2373⟩) (.leaf ⟨4180,3614,-3348,1322,-2381⟩) (.leaf ⟨4167,3395,-3294,1434,-2426⟩) (.leaf ⟨4169,3593,-3249,1326,-2435⟩)) (.branch (.leaf ⟨4182,3820,-3295,1210,-2393⟩) (.leaf ⟨4185,4030,-3233,1097,-2409⟩) (.leaf ⟨4171,3795,-3194,1216,-2448⟩) (.leaf ⟨4174,4000,-3130,1106,-2465⟩)) (.branch (.leaf ⟨4156,3377,-3198,1436,-2478⟩) (.leaf ⟨4158,3571,-3151,1330,-2488⟩) (.leaf ⟨4145,3357,-3104,1439,-2529⟩) (.leaf ⟨4148,3546,-3056,1335,-2540⟩)) (.branch (.leaf ⟨4161,3768,-3095,1223,-2502⟩) (.leaf ⟨4163,3968,-3029,1115,-2519⟩) (.leaf ⟨4150,3739,-2998,1230,-2555⟩) (.leaf ⟨4153,3934,-2931,1124,-2573⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203012 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2030120 box2030121 box2030122 box2030123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203013 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4135,3336,-3012,1443,-2580⟩) (.leaf ⟨4137,3521,-2962,1341,-2592⟩) (.leaf ⟨4125,3313,-2922,1447,-2630⟩) (.leaf ⟨4127,3494,-2870,1347,-2642⟩)) (.branch (.leaf ⟨4140,3709,-2903,1238,-2607⟩) (.leaf ⟨4142,3899,-2834,1134,-2626⟩) (.leaf ⟨4129,3677,-2810,1246,-2658⟩) (.leaf ⟨4132,3863,-2740,1144,-2677⟩)) (.branch (.leaf ⟨4114,3290,-2834,1452,-2679⟩) (.leaf ⟨4116,3466,-2781,1354,-2692⟩) (.leaf ⟨4104,3265,-2748,1457,-2727⟩) (.leaf ⟨4107,3438,-2693,1361,-2740⟩)) (.branch (.leaf ⟨4119,3645,-2719,1254,-2708⟩) (.leaf ⟨4121,3826,-2648,1154,-2728⟩) (.leaf ⟨4109,3612,-2630,1263,-2757⟩) (.leaf ⟨4111,3789,-2558,1165,-2778⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203020 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2688,2752⟩⟩ :=
  covered_branch box2030200 box2030201 box2030202 box2030203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203021 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2688,2752⟩⟩ :=
  covered_branch box2030210 box2030211 box2030212 box2030213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203022 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2752,2816⟩⟩ :=
  covered_branch box2030220 box2030221 box2030222 box2030223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203023 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2752,2816⟩⟩ :=
  covered_branch box2030230 box2030231 box2030232 box2030233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203030 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4006,2556,-2837,1862,-2733⟩) (.leaf ⟨4008,2634,-2825,1815,-2734⟩) (.leaf ⟨4002,2551,-2798,1861,-2755⟩) (.leaf ⟨4003,2628,-2786,1815,-2757⟩)) (.branch (.leaf ⟨4010,2714,-2812,1769,-2736⟩) (.leaf ⟨4011,2794,-2797,1722,-2738⟩) (.leaf ⟨4005,2707,-2773,1768,-2758⟩) (.leaf ⟨4006,2786,-2758,1722,-2761⟩)) (.branch (.leaf ⟨3997,2545,-2760,1860,-2777⟩) (.leaf ⟨3998,2622,-2748,1814,-2779⟩) (.leaf ⟨3992,2540,-2722,1859,-2799⟩) (.leaf ⟨3993,2616,-2709,1814,-2801⟩)) (.branch (.leaf ⟨4000,2700,-2734,1769,-2781⟩) (.leaf ⟨4001,2778,-2718,1723,-2783⟩) (.leaf ⟨3995,2693,-2695,1769,-2803⟩) (.leaf ⟨3996,2770,-2679,1724,-2805⟩))) (.branch (.leaf ⟨4089,2911,-2752,1650,-2754⟩) (.leaf ⟨4092,3074,-2711,1557,-2763⟩) (.leaf ⟨4079,2892,-2672,1653,-2800⟩) (.leaf ⟨4082,3052,-2630,1562,-2809⟩)) (.branch (.branch (.leaf ⟨3987,2534,-2684,1858,-2821⟩) (.leaf ⟨3988,2609,-2671,1814,-2822⟩) (.leaf ⟨3982,2528,-2647,1858,-2842⟩) (.leaf ⟨3983,2602,-2634,1814,-2844⟩)) (.leaf ⟨4067,2719,-2630,1745,-2838⟩) (.branch (.leaf ⟨3977,2522,-2611,1858,-2864⟩) (.leaf ⟨3979,2595,-2597,1814,-2866⟩) (.leaf ⟨3972,2515,-2574,1858,-2885⟩) (.leaf ⟨3974,2588,-2560,1815,-2887⟩)) (.leaf ⟨4057,2703,-2555,1747,-2881⟩)) (.branch (.leaf ⟨4069,2873,-2594,1656,-2844⟩) (.leaf ⟨4072,3029,-2551,1566,-2854⟩) (.leaf ⟨4060,2853,-2517,1660,-2888⟩) (.leaf ⟨4062,3005,-2473,1572,-2898⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203031 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4094,3240,-2663,1463,-2774⟩) (.leaf ⟨4096,3408,-2607,1368,-2788⟩) (.leaf ⟨4084,3214,-2581,1469,-2821⟩) (.leaf ⟨4086,3378,-2524,1376,-2835⟩)) (.branch (.leaf ⟨4099,3579,-2543,1273,-2806⟩) (.leaf ⟨4101,3751,-2471,1176,-2827⟩) (.leaf ⟨4089,3545,-2459,1282,-2853⟩) (.leaf ⟨4091,3713,-2385,1187,-2875⟩)) (.branch (.leaf ⟨4074,3187,-2500,1476,-2866⟩) (.leaf ⟨4077,3348,-2442,1384,-2882⟩) (.leaf ⟨4064,3160,-2421,1483,-2911⟩) (.leaf ⟨4067,3317,-2362,1393,-2927⟩)) (.branch (.leaf ⟨4079,3510,-2376,1292,-2900⟩) (.leaf ⟨4080,3674,-2302,1199,-2922⟩) (.leaf ⟨4068,3475,-2296,1302,-2946⟩) (.leaf ⟨4070,3635,-2221,1210,-2968⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203032 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3967,2509,-2538,1858,-2906⟩) (.leaf ⟨3969,2581,-2524,1815,-2908⟩) (.leaf ⟨3963,2502,-2503,1858,-2927⟩) (.leaf ⟨3964,2573,-2488,1816,-2929⟩)) (.leaf ⟨4047,2685,-2481,1750,-2923⟩) (.branch (.leaf ⟨3958,2495,-2468,1859,-2947⟩) (.leaf ⟨3959,2565,-2452,1817,-2950⟩) (.leaf ⟨3953,2488,-2433,1860,-2968⟩) (.leaf ⟨3954,2557,-2417,1818,-2970⟩)) (.leaf ⟨4038,2667,-2409,1753,-2965⟩)) (.branch (.leaf ⟨4050,2832,-2442,1664,-2932⟩) (.leaf ⟨4052,2981,-2397,1577,-2942⟩) (.leaf ⟨4040,2811,-2369,1669,-2974⟩) (.leaf ⟨4043,2957,-2323,1583,-2985⟩)) (.branch (.branch (.leaf ⟨3948,2480,-2398,1860,-2988⟩) (.leaf ⟨3950,2549,-2383,1819,-2991⟩) (.leaf ⟨3943,2473,-2364,1861,-3008⟩) (.leaf ⟨3945,2541,-2348,1820,-3011⟩)) (.leaf ⟨4028,2649,-2339,1756,-3007⟩) (.branch (.leaf ⟨3939,2465,-2330,1862,-3028⟩) (.leaf ⟨3940,2533,-2314,1821,-3032⟩) (.leaf ⟨3934,2457,-2297,1863,-3048⟩) (.leaf ⟨3935,2524,-2280,1823,-3052⟩)) (.leaf ⟨4019,2630,-2270,1760,-3048⟩)) (.branch (.leaf ⟨4031,2789,-2298,1673,-3016⟩) (.leaf ⟨4033,2932,-2250,1589,-3028⟩) (.leaf ⟨4021,2767,-2228,1678,-3057⟩) (.leaf ⟨4023,2906,-2180,1596,-3069⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203033 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4054,3132,-2344,1490,-2956⟩) (.leaf ⟨4056,3285,-2285,1401,-2972⟩) (.leaf ⟨4045,3104,-2269,1497,-2999⟩) (.leaf ⟨4046,3253,-2209,1410,-3016⟩)) (.branch (.leaf ⟨4058,3440,-2217,1312,-2991⟩) (.leaf ⟨4060,3595,-2142,1222,-3014⟩) (.leaf ⟨4048,3404,-2141,1323,-3036⟩) (.leaf ⟨4049,3555,-2065,1234,-3058⟩)) (.branch (.leaf ⟨4035,3076,-2196,1505,-3042⟩) (.leaf ⟨4037,3221,-2135,1419,-3059⟩) (.leaf ⟨4025,3047,-2125,1513,-3084⟩) (.leaf ⟨4027,3189,-2063,1429,-3102⟩)) (.branch (.leaf ⟨4038,3368,-2066,1333,-3079⟩) (.leaf ⟨4040,3516,-1990,1247,-3102⟩) (.leaf ⟨4028,3332,-1993,1344,-3122⟩) (.leaf ⟨4029,3475,-1917,1259,-3145⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4187,4243,-3160,984,-2429⟩) (.leaf ⟨4190,4458,-3076,868,-2454⟩) (.leaf ⟨4176,4207,-3056,994,-2485⟩) (.leaf ⟨4179,4417,-2971,881,-2510⟩)) (.branch (.leaf ⟨4192,4675,-2982,752,-2482⟩) (.leaf ⟨4195,4894,-2876,635,-2516⟩) (.leaf ⟨4181,4629,-2875,768,-2540⟩) (.leaf ⟨4184,4842,-2768,653,-2574⟩)) (.branch (.leaf ⟨4166,4170,-2954,1005,-2541⟩) (.leaf ⟨4168,4375,-2868,895,-2566⟩) (.leaf ⟨4155,4131,-2854,1016,-2595⟩) (.leaf ⟨4158,4331,-2767,908,-2621⟩)) (.branch (.leaf ⟨4170,4581,-2771,783,-2596⟩) (.leaf ⟨4173,4789,-2664,671,-2630⟩) (.leaf ⟨4160,4532,-2670,799,-2651⟩) (.leaf ⟨4162,4734,-2561,689,-2686⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4197,5113,-2757,518,-2554⟩) (.leaf ⟨4199,5334,-2626,399,-2597⟩) (.leaf ⟨4186,5056,-2649,538,-2612⟩) (.leaf ⟨4187,5271,-2518,422,-2656⟩)) (.branch (.leaf ⟨4200,5554,-2482,281,-2646⟩) (.leaf ⟨4202,5773,-2325,162,-2700⟩) (.leaf ⟨4189,5485,-2374,306,-2705⟩) (.leaf ⟨4191,5699,-2218,190,-2759⟩)) (.branch (.leaf ⟨4174,4997,-2544,558,-2669⟩) (.leaf ⟨4176,5206,-2413,445,-2713⟩) (.leaf ⟨4163,4937,-2442,579,-2725⟩) (.leaf ⟨4165,5140,-2310,468,-2769⟩)) (.branch (.leaf ⟨4178,5415,-2269,332,-2762⟩) (.leaf ⟨4179,5623,-2113,218,-2816⟩) (.leaf ⟨4166,5343,-2167,357,-2818⟩) (.leaf ⟨4167,5545,-2011,246,-2872⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4145,4091,-2756,1028,-2648⟩) (.leaf ⟨4147,4286,-2669,922,-2675⟩) (.leaf ⟨4134,4051,-2661,1040,-2700⟩) (.leaf ⟨4136,4240,-2572,936,-2727⟩)) (.branch (.leaf ⟨4149,4482,-2570,815,-2705⟩) (.leaf ⟨4151,4679,-2462,708,-2740⟩) (.leaf ⟨4138,4431,-2474,832,-2758⟩) (.leaf ⟨4140,4623,-2364,726,-2794⟩)) (.branch (.leaf ⟨4124,4009,-2568,1053,-2752⟩) (.leaf ⟨4126,4194,-2479,951,-2779⟩) (.leaf ⟨4113,3967,-2478,1065,-2802⟩) (.leaf ⟨4115,4147,-2388,965,-2830⟩)) (.branch (.leaf ⟨4127,4380,-2380,848,-2810⟩) (.leaf ⟨4129,4566,-2270,745,-2846⟩) (.leaf ⟨4117,4328,-2288,865,-2861⟩) (.leaf ⟨4118,4509,-2178,764,-2897⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4152,4876,-2342,600,-2780⟩) (.leaf ⟨4154,5074,-2210,491,-2824⟩) (.leaf ⟨4141,4815,-2244,620,-2833⟩) (.leaf ⟨4142,5007,-2113,514,-2877⟩)) (.branch (.leaf ⟨4155,5271,-2067,383,-2873⟩) (.leaf ⟨4156,5467,-1912,275,-2927⟩) (.leaf ⟨4143,5198,-1970,408,-2926⟩) (.leaf ⟨4144,5388,-1815,303,-2980⟩)) (.branch (.leaf ⟨4130,4753,-2150,641,-2886⟩) (.leaf ⟨4131,4939,-2019,538,-2930⟩) (.leaf ⟨4119,4690,-2058,662,-2937⟩) (.leaf ⟨4120,4871,-1927,561,-2981⟩)) (.branch (.leaf ⟨4132,5125,-1876,434,-2979⟩) (.leaf ⟨4133,5309,-1722,331,-3032⟩) (.leaf ⟨4121,5052,-1785,459,-3030⟩) (.leaf ⟨4121,5230,-1632,358,-3083⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203110 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4203,5990,-2154,43,-2760⟩) (.leaf ⟨4205,6205,-1968,-75,-2825⟩) (.leaf ⟨4192,5911,-2047,74,-2818⟩) (.leaf ⟨4193,6120,-1863,-41,-2883⟩)) (.branch (.leaf ⟨4206,6415,-1768,-193,-2896⟩) (.leaf ⟨4206,6620,-1553,-310,-2973⟩) (.leaf ⟨4194,6325,-1664,-156,-2954⟩) (.leaf ⟨4194,6525,-1451,-270,-3031⟩)) (.branch (.leaf ⟨4180,5829,-1943,105,-2875⟩) (.leaf ⟨4181,6032,-1760,-8,-2940⟩) (.leaf ⟨4168,5745,-1842,136,-2931⟩) (.leaf ⟨4169,5943,-1660,26,-2995⟩)) (.branch (.leaf ⟨4182,6232,-1563,-120,-3010⟩) (.leaf ⟨4182,6427,-1351,-230,-3087⟩) (.leaf ⟨4170,6137,-1464,-83,-3065⟩) (.leaf ⟨4170,6327,-1255,-191,-3141⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203111 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4207,6818,-1323,-426,-3057⟩) (.leaf ⟨4208,7006,-1077,-539,-3147⟩) (.leaf ⟨4195,6719,-1223,-382,-3114⟩) (.leaf ⟨4196,6905,-980,-493,-3203⟩)) (.branch (.leaf ⟨4209,7183,-816,-651,-3243⟩) (.leaf ⟨4209,7345,-540,-761,-3346⟩) (.leaf ⟨4197,7080,-722,-602,-3298⟩) (.leaf ⟨4198,7243,-449,-708,-3399⟩)) (.branch (.leaf ⟨4183,6617,-1126,-340,-3169⟩) (.leaf ⟨4184,6799,-885,-447,-3257⟩) (.leaf ⟨4171,6511,-1032,-298,-3222⟩) (.leaf ⟨4172,6689,-794,-402,-3309⟩)) (.branch (.leaf ⟨4185,6971,-630,-553,-3351⟩) (.leaf ⟨4186,7133,-361,-656,-3451⟩) (.leaf ⟨4173,6858,-542,-505,-3402⟩) (.leaf ⟨4173,7016,-276,-605,-3501⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203112 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4157,5661,-1744,167,-2985⟩) (.leaf ⟨4157,5853,-1563,59,-3050⟩) (.leaf ⟨4145,5576,-1648,197,-3039⟩) (.leaf ⟨4146,5762,-1469,93,-3102⟩)) (.branch (.leaf ⟨4158,6041,-1369,-47,-3119⟩) (.leaf ⟨4158,6225,-1161,-152,-3194⟩) (.leaf ⟨4146,5945,-1277,-11,-3171⟩) (.leaf ⟨4146,6123,-1071,-113,-3245⟩)) (.branch (.leaf ⟨4133,5492,-1556,228,-3090⟩) (.leaf ⟨4134,5671,-1378,126,-3154⟩) (.leaf ⟨4122,5407,-1467,258,-3141⟩) (.leaf ⟨4122,5581,-1290,158,-3204⟩)) (.branch (.leaf ⟨4134,5848,-1187,25,-3222⟩) (.leaf ⟨4134,6020,-984,-75,-3296⟩) (.leaf ⟨4122,5752,-1101,60,-3272⟩) (.leaf ⟨4122,5918,-900,-37,-3344⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203113 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4159,6404,-940,-256,-3274⟩) (.leaf ⟨4160,6576,-706,-357,-3360⟩) (.leaf ⟨4147,6296,-853,-214,-3325⟩) (.leaf ⟨4148,6463,-621,-313,-3410⟩)) (.branch (.leaf ⟨4161,6741,-457,-457,-3452⟩) (.leaf ⟨4161,6896,-194,-554,-3550⟩) (.leaf ⟨4148,6623,-375,-410,-3501⟩) (.leaf ⟨4149,6773,-116,-504,-3597⟩)) (.branch (.leaf ⟨4135,6188,-768,-173,-3374⟩) (.leaf ⟨4135,6349,-539,-270,-3458⟩) (.leaf ⟨4123,6080,-686,-133,-3422⟩) (.leaf ⟨4123,6235,-460,-227,-3505⟩)) (.leaf ⟨4226,6517,-133,-386,-3617⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4103,3925,-2389,1078,-2851⟩) (.leaf ⟨4104,4100,-2299,980,-2879⟩) (.leaf ⟨4092,3882,-2303,1092,-2900⟩) (.leaf ⟨4094,4052,-2212,995,-2928⟩)) (.branch (.leaf ⟨4106,4276,-2199,882,-2911⟩) (.leaf ⟨4107,4452,-2089,783,-2947⟩) (.leaf ⟨4095,4223,-2112,899,-2960⟩) (.leaf ⟨4096,4395,-2002,801,-2996⟩)) (.branch (.leaf ⟨4082,3839,-2220,1105,-2947⟩) (.leaf ⟨4083,4005,-2128,1010,-2976⟩) (.leaf ⟨4071,3795,-2138,1118,-2994⟩) (.leaf ⟨4073,3957,-2046,1026,-3023⟩)) (.branch (.leaf ⟨4084,4171,-2028,916,-3008⟩) (.leaf ⟨4085,4337,-1917,820,-3044⟩) (.leaf ⟨4074,4118,-1945,933,-3055⟩) (.leaf ⟨4074,4280,-1836,840,-3091⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4108,4628,-1969,683,-2987⟩) (.leaf ⟨4109,4804,-1838,584,-3031⟩) (.leaf ⟨4097,4566,-1882,704,-3036⟩) (.leaf ⟨4097,4736,-1752,607,-3080⟩)) (.branch (.leaf ⟨4109,4978,-1697,485,-3080⟩) (.leaf ⟨4110,5152,-1544,386,-3133⟩) (.leaf ⟨4098,4906,-1611,510,-3129⟩) (.leaf ⟨4098,5073,-1460,414,-3182⟩)) (.branch (.leaf ⟨4086,4504,-1798,725,-3084⟩) (.leaf ⟨4086,4669,-1668,630,-3128⟩) (.leaf ⟨4075,4441,-1716,746,-3131⟩) (.leaf ⟨4075,4602,-1587,653,-3175⟩)) (.branch (.leaf ⟨4087,4833,-1528,535,-3177⟩) (.leaf ⟨4087,4995,-1378,441,-3229⟩) (.leaf ⟨4075,4761,-1448,561,-3223⟩) (.leaf ⟨4075,4918,-1298,468,-3276⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4061,3752,-2058,1132,-3039⟩) (.leaf ⟨4062,3909,-1966,1041,-3069⟩) (.leaf ⟨4051,3708,-1981,1146,-3084⟩) (.leaf ⟨4052,3861,-1889,1056,-3114⟩)) (.branch (.leaf ⟨4063,4066,-1866,950,-3101⟩) (.leaf ⟨4064,4223,-1756,859,-3137⟩) (.leaf ⟨4052,4013,-1788,967,-3146⟩) (.leaf ⟨4053,4166,-1679,878,-3183⟩)) (.branch (.leaf ⟨4040,3664,-1906,1159,-3128⟩) (.leaf ⟨4041,3812,-1814,1072,-3158⟩) (.leaf ⟨4030,3620,-1833,1173,-3172⟩) (.leaf ⟨4031,3764,-1740,1088,-3201⟩)) (.branch (.leaf ⟨4042,3961,-1713,984,-3191⟩) (.leaf ⟨4042,4109,-1604,897,-3227⟩) (.leaf ⟨4031,3909,-1640,1002,-3234⟩) (.leaf ⟨4031,4052,-1531,916,-3270⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4064,4380,-1637,767,-3177⟩) (.leaf ⟨4064,4535,-1508,676,-3221⟩) (.leaf ⟨4053,4318,-1560,788,-3223⟩) (.leaf ⟨4053,4469,-1432,699,-3266⟩)) (.branch (.leaf ⟨4064,4689,-1370,586,-3269⟩) (.leaf ⟨4064,4841,-1222,495,-3321⟩) (.leaf ⟨4053,4618,-1295,610,-3314⟩) (.leaf ⟨4053,4765,-1147,522,-3365⟩)) (.branch (.leaf ⟨4042,4256,-1486,809,-3267⟩) (.leaf ⟨4042,4402,-1358,722,-3310⟩) (.leaf ⟨4031,4195,-1413,830,-3310⟩) (.leaf ⟨4031,4337,-1287,744,-3353⟩)) (.branch (.leaf ⟨4042,4547,-1222,635,-3358⟩) (.leaf ⟨4041,4689,-1076,549,-3409⟩) (.leaf ⟨4030,4476,-1151,660,-3400⟩) (.leaf ⟨4030,4614,-1007,575,-3451⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203130 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4110,5323,-1381,288,-3191⟩) (.leaf ⟨4110,5491,-1205,191,-3253⟩) (.leaf ⟨4098,5239,-1297,318,-3239⟩) (.leaf ⟨4098,5401,-1123,223,-3301⟩)) (.branch (.leaf ⟨4110,5656,-1018,95,-3320⟩) (.leaf ⟨4110,5816,-819,0,-3392⟩) (.leaf ⟨4098,5560,-938,129,-3367⟩) (.leaf ⟨4098,5715,-741,37,-3438⟩)) (.branch (.leaf ⟨4087,5155,-1216,348,-3286⟩) (.leaf ⟨4087,5312,-1044,255,-3347⟩) (.leaf ⟨4075,5073,-1138,377,-3332⟩) (.leaf ⟨4075,5224,-968,287,-3393⟩)) (.branch (.leaf ⟨4086,5466,-861,164,-3413⟩) (.leaf ⟨4086,5615,-666,74,-3483⟩) (.leaf ⟨4075,5372,-786,197,-3458⟩) (.leaf ⟨4074,5516,-594,110,-3527⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203131 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4110,5972,-608,-93,-3469⟩) (.leaf ⟨4111,6122,-384,-184,-3551⟩) (.leaf ⟨4098,5865,-532,-54,-3514⟩) (.leaf ⟨4099,6009,-312,-142,-3595⟩)) (.leaf ⟨4200,6274,8,-293,-3705⟩) (.leaf ⟨4182,5776,-318,-38,-3619⟩) (.leaf ⟨4182,6034,137,-203,-3787⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203132 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4064,4990,-1063,406,-3377⟩) (.leaf ⟨4063,5137,-894,318,-3437⟩) (.leaf ⟨4052,4909,-990,435,-3421⟩) (.leaf ⟨4052,5050,-823,349,-3480⟩)) (.branch (.leaf ⟨4063,5279,-715,231,-3502⟩) (.leaf ⟨4062,5418,-524,145,-3570⟩) (.leaf ⟨4051,5188,-646,264,-3544⟩) (.leaf ⟨4050,5321,-458,181,-3612⟩)) (.branch (.leaf ⟨4041,4828,-920,464,-3464⟩) (.leaf ⟨4040,4965,-755,380,-3523⟩) (.leaf ⟨4029,4749,-852,492,-3506⟩) (.leaf ⟨4028,4880,-689,410,-3564⟩)) (.branch (.leaf ⟨4039,5097,-579,297,-3586⟩) (.leaf ⟨4038,5225,-394,216,-3653⟩) (.leaf ⟨4027,5007,-515,329,-3626⟩) (.leaf ⟨4026,5130,-332,250,-3692⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203133 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨4156,5563,-187,40,-3702⟩) (.leaf ⟨4163,5800,255,-116,-3865⟩) (.leaf ⟨4130,5356,-67,116,-3780⟩) (.leaf ⟨4145,5573,362,-32,-3938⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3915,1822,-2358,2279,-3053⟩) (.leaf ⟨3916,1882,-2354,2235,-3054⟩) (.leaf ⟨3910,1820,-2328,2275,-3072⟩) (.leaf ⟨3912,1880,-2324,2233,-3072⟩)) (.outside) (.branch (.outside) (.leaf ⟨3907,1877,-2295,2232,-3090⟩) (.outside) (.leaf ⟨3903,1875,-2265,2229,-3108⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2816,2880⟩⟩ :=
  covered_branch box2032010 box2032011 box2032012 box2032013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2880,2944⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2880,2944⟩⟩ :=
  covered_branch box2032030 box2032031 box2032032 box2032033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203210 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4007,2478,-2239,1844,-3080⟩) (.leaf ⟨4009,2610,-2203,1764,-3088⟩) (.leaf ⟨3998,2461,-2174,1847,-3119⟩) (.leaf ⟨4000,2590,-2137,1769,-3127⟩)) (.branch (.leaf ⟨4012,2744,-2160,1684,-3098⟩) (.leaf ⟨4014,2880,-2111,1603,-3110⟩) (.leaf ⟨4002,2721,-2093,1689,-3138⟩) (.leaf ⟨4004,2854,-2043,1610,-3151⟩)) (.branch (.leaf ⟨3988,2443,-2111,1850,-3158⟩) (.leaf ⟨3991,2570,-2072,1773,-3166⟩) (.leaf ⟨3979,2425,-2049,1854,-3195⟩) (.leaf ⟨3982,2549,-2010,1778,-3205⟩)) (.branch (.leaf ⟨3993,2698,-2028,1695,-3177⟩) (.leaf ⟨3994,2827,-1977,1617,-3191⟩) (.leaf ⟨3983,2674,-1964,1701,-3216⟩) (.leaf ⟨3985,2800,-1913,1624,-3230⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203211 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4015,3017,-2055,1521,-3126⟩) (.leaf ⟨4017,3156,-1992,1438,-3143⟩) (.leaf ⟨4006,2988,-1987,1529,-3166⟩) (.leaf ⟨4007,3123,-1924,1448,-3184⟩)) (.branch (.leaf ⟨4018,3295,-1923,1355,-3164⟩) (.leaf ⟨4019,3435,-1846,1271,-3187⟩) (.leaf ⟨4008,3258,-1854,1366,-3205⟩) (.leaf ⟨4009,3395,-1777,1284,-3229⟩)) (.branch (.leaf ⟨3996,2958,-1920,1537,-3206⟩) (.leaf ⟨3997,3089,-1857,1458,-3225⟩) (.leaf ⟨3986,2927,-1856,1546,-3246⟩) (.leaf ⟨3987,3056,-1792,1467,-3264⟩)) (.branch (.leaf ⟨3998,3222,-1787,1377,-3246⟩) (.leaf ⟨3999,3354,-1709,1297,-3270⟩) (.leaf ⟨3988,3185,-1721,1389,-3286⟩) (.leaf ⟨3989,3314,-1644,1309,-3310⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203212 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3970,2407,-1988,1858,-3233⟩) (.leaf ⟨3972,2527,-1948,1783,-3242⟩) (.leaf ⟨3961,2388,-1929,1862,-3270⟩) (.leaf ⟨3963,2506,-1888,1788,-3280⟩)) (.branch (.leaf ⟨3974,2649,-1902,1708,-3254⟩) (.leaf ⟨3976,2773,-1850,1631,-3268⟩) (.leaf ⟨3965,2625,-1842,1714,-3292⟩) (.leaf ⟨3966,2745,-1789,1639,-3306⟩)) (.branch (.leaf ⟨3952,2368,-1871,1867,-3306⟩) (.leaf ⟨3954,2484,-1829,1794,-3316⟩) (.leaf ⟨3943,2349,-1815,1871,-3342⟩) (.leaf ⟨3945,2461,-1772,1800,-3353⟩)) (.branch (.leaf ⟨3955,2600,-1782,1721,-3329⟩) (.leaf ⟨3956,2717,-1730,1647,-3343⟩) (.leaf ⟨3946,2575,-1725,1727,-3365⟩) (.leaf ⟨3947,2689,-1671,1655,-3380⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203213 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3977,2897,-1792,1555,-3285⟩) (.leaf ⟨3977,3022,-1728,1477,-3304⟩) (.leaf ⟨3967,2866,-1731,1564,-3323⟩) (.leaf ⟨3968,2988,-1666,1488,-3342⟩)) (.branch (.leaf ⟨3978,3148,-1657,1400,-3325⟩) (.leaf ⟨3978,3273,-1580,1322,-3349⟩) (.leaf ⟨3968,3111,-1595,1411,-3364⟩) (.leaf ⟨3969,3233,-1518,1335,-3388⟩)) (.branch (.leaf ⟨3957,2836,-1671,1573,-3360⟩) (.leaf ⟨3958,2954,-1606,1498,-3380⟩) (.leaf ⟨3948,2805,-1612,1582,-3397⟩) (.leaf ⟨3948,2920,-1547,1508,-3417⟩)) (.branch (.leaf ⟨3958,3073,-1535,1423,-3401⟩) (.leaf ⟨3958,3192,-1457,1348,-3426⟩) (.leaf ⟨3948,3036,-1476,1434,-3439⟩) (.leaf ⟨3948,3152,-1399,1360,-3463⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3934,2329,-1759,1876,-3377⟩) (.leaf ⟨3936,2439,-1716,1805,-3388⟩) (.leaf ⟨3925,2309,-1705,1881,-3412⟩) (.leaf ⟨3926,2416,-1662,1811,-3423⟩)) (.branch (.leaf ⟨3937,2550,-1668,1734,-3401⟩) (.leaf ⟨3937,2661,-1615,1663,-3416⟩) (.leaf ⟨3927,2524,-1613,1741,-3437⟩) (.leaf ⟨3928,2633,-1559,1671,-3452⟩)) (.branch (.leaf ⟨3916,2288,-1652,1887,-3446⟩) (.leaf ⟨3917,2393,-1609,1818,-3458⟩) (.leaf ⟨3907,2267,-1601,1892,-3480⟩) (.leaf ⟨3908,2370,-1557,1824,-3492⟩)) (.branch (.leaf ⟨3918,2498,-1560,1749,-3471⟩) (.leaf ⟨3919,2605,-1505,1679,-3487⟩) (.leaf ⟨3909,2473,-1507,1756,-3506⟩) (.leaf ⟨3909,2576,-1453,1688,-3521⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3938,2774,-1555,1591,-3434⟩) (.leaf ⟨3938,2886,-1490,1519,-3453⟩) (.leaf ⟨3929,2743,-1500,1600,-3469⟩) (.leaf ⟨3929,2852,-1435,1529,-3489⟩)) (.branch (.leaf ⟨3939,2999,-1419,1446,-3475⟩) (.leaf ⟨3939,3112,-1342,1373,-3500⟩) (.leaf ⟨3929,2962,-1363,1458,-3511⟩) (.leaf ⟨3929,3072,-1286,1386,-3536⟩)) (.branch (.leaf ⟨3919,2711,-1446,1609,-3505⟩) (.leaf ⟨3919,2818,-1380,1539,-3525⟩) (.leaf ⟨3910,2680,-1393,1619,-3539⟩) (.leaf ⟨3910,2784,-1328,1550,-3559⟩)) (.branch (.leaf ⟨3919,2925,-1309,1469,-3547⟩) (.leaf ⟨3919,3032,-1232,1399,-3571⟩) (.leaf ⟨3909,2888,-1257,1481,-3582⟩) (.leaf ⟨3909,2992,-1180,1412,-3606⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3899,2346,-1506,1830,-3525⟩) (.outside) (.leaf ⟨3890,2322,-1456,1837,-3559⟩)) (.branch (.leaf ⟨3900,2447,-1456,1763,-3539⟩) (.leaf ⟨3900,2548,-1402,1696,-3555⟩) (.leaf ⟨3890,2420,-1406,1771,-3573⟩) (.leaf ⟨3891,2519,-1352,1704,-3589⟩)) (.outside) (.branch (.leaf ⟨3881,2394,-1358,1778,-3606⟩) (.leaf ⟨3882,2490,-1303,1713,-3622⟩) (.leaf ⟨3872,2368,-1311,1786,-3638⟩) (.leaf ⟨3873,2462,-1256,1722,-3654⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3900,2649,-1342,1628,-3573⟩) (.leaf ⟨3900,2750,-1276,1561,-3593⟩) (.leaf ⟨3891,2618,-1292,1638,-3607⟩) (.leaf ⟨3891,2716,-1226,1571,-3627⟩)) (.branch (.leaf ⟨3900,2851,-1206,1493,-3616⟩) (.leaf ⟨3899,2952,-1129,1425,-3640⟩) (.leaf ⟨3890,2814,-1156,1504,-3649⟩) (.leaf ⟨3889,2912,-1080,1438,-3674⟩)) (.branch (.leaf ⟨3881,2586,-1243,1647,-3640⟩) (.leaf ⟨3881,2682,-1178,1582,-3660⟩) (.leaf ⟨3872,2555,-1196,1657,-3673⟩) (.leaf ⟨3872,2648,-1131,1592,-3693⟩)) (.branch (.leaf ⟨3881,2778,-1107,1516,-3683⟩) (.leaf ⟨3880,2873,-1032,1450,-3707⟩) (.leaf ⟨3871,2741,-1060,1528,-3715⟩) (.leaf ⟨3870,2834,-985,1463,-3740⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203300 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4020,3576,-1761,1187,-3214⟩) (.leaf ⟨4020,3716,-1669,1103,-3244⟩) (.leaf ⟨4009,3531,-1692,1201,-3256⟩) (.leaf ⟨4010,3668,-1600,1119,-3285⟩)) (.branch (.leaf ⟨4020,3856,-1569,1019,-3277⟩) (.leaf ⟨4020,3996,-1460,935,-3313⟩) (.leaf ⟨4010,3804,-1500,1036,-3318⟩) (.leaf ⟨4010,3940,-1392,954,-3354⟩)) (.branch (.leaf ⟨3999,3487,-1625,1216,-3297⟩) (.leaf ⟨3999,3620,-1533,1134,-3326⟩) (.leaf ⟨3989,3443,-1559,1230,-3337⟩) (.leaf ⟨3989,3572,-1467,1150,-3367⟩)) (.branch (.leaf ⟨3999,3752,-1433,1053,-3359⟩) (.leaf ⟨3999,3884,-1325,972,-3395⟩) (.leaf ⟨3989,3701,-1368,1071,-3399⟩) (.leaf ⟨3988,3828,-1261,991,-3435⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203301 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4020,4134,-1343,851,-3352⟩) (.leaf ⟨4020,4272,-1218,767,-3395⟩) (.leaf ⟨4009,4074,-1275,871,-3394⟩) (.leaf ⟨4009,4207,-1151,789,-3437⟩)) (.branch (.leaf ⟨4019,4407,-1083,684,-3442⟩) (.leaf ⟨4019,4540,-940,602,-3492⟩) (.leaf ⟨4008,4338,-1017,708,-3483⟩) (.leaf ⟨4007,4466,-875,627,-3533⟩)) (.branch (.leaf ⟨3999,4014,-1210,892,-3435⟩) (.leaf ⟨3998,4143,-1086,811,-3477⟩) (.leaf ⟨3988,3954,-1146,912,-3474⟩) (.leaf ⟨3987,4079,-1023,834,-3517⟩)) (.branch (.leaf ⟨3997,4269,-953,732,-3523⟩) (.leaf ⟨3996,4393,-813,653,-3572⟩) (.leaf ⟨3986,4201,-892,756,-3562⟩) (.leaf ⟨3985,4321,-752,679,-3611⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203302 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3979,3399,-1495,1244,-3376⟩) (.leaf ⟨3978,3524,-1404,1166,-3406⟩) (.leaf ⟨3968,3355,-1433,1258,-3415⟩) (.leaf ⟨3968,3477,-1342,1181,-3445⟩)) (.branch (.leaf ⟨3978,3649,-1305,1088,-3439⟩) (.leaf ⟨3978,3773,-1198,1010,-3475⟩) (.leaf ⟨3968,3598,-1244,1105,-3477⟩) (.leaf ⟨3967,3718,-1138,1028,-3513⟩)) (.branch (.leaf ⟨3958,3311,-1373,1272,-3453⟩) (.leaf ⟨3958,3430,-1282,1197,-3483⟩) (.leaf ⟨3948,3268,-1315,1286,-3490⟩) (.leaf ⟨3948,3382,-1224,1213,-3520⟩)) (.branch (.leaf ⟨3957,3547,-1184,1122,-3515⟩) (.leaf ⟨3956,3663,-1079,1047,-3551⟩) (.leaf ⟨3947,3496,-1127,1139,-3552⟩) (.leaf ⟨3946,3609,-1022,1065,-3588⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203303 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3977,3895,-1084,932,-3513⟩) (.leaf ⟨3976,4016,-962,855,-3555⟩) (.leaf ⟨3966,3836,-1024,953,-3552⟩) (.leaf ⟨3965,3953,-904,877,-3593⟩)) (.branch (.leaf ⟨3975,4134,-832,779,-3601⟩) (.leaf ⟨3974,4249,-694,704,-3649⟩) (.leaf ⟨3964,4067,-775,802,-3638⟩) (.leaf ⟨3963,4179,-638,729,-3686⟩)) (.branch (.leaf ⟨3956,3778,-967,973,-3589⟩) (.leaf ⟨3954,3891,-847,899,-3630⟩) (.leaf ⟨3945,3720,-911,992,-3626⟩) (.leaf ⟨3944,3829,-792,920,-3667⟩)) (.branch (.leaf ⟨3953,4001,-719,826,-3675⟩) (.leaf ⟨3952,4109,-584,753,-3722⟩) (.leaf ⟨3942,3936,-666,848,-3711⟩) (.leaf ⟨3941,4040,-532,778,-3758⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203320 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3938,3224,-1258,1301,-3527⟩) (.leaf ⟨3938,3336,-1168,1228,-3557⟩) (.leaf ⟨3928,3181,-1203,1315,-3563⟩) (.leaf ⟨3927,3289,-1113,1243,-3592⟩)) (.branch (.leaf ⟨3937,3446,-1071,1156,-3589⟩) (.leaf ⟨3935,3555,-967,1084,-3624⟩) (.leaf ⟨3926,3396,-1017,1172,-3625⟩) (.leaf ⟨3925,3502,-914,1102,-3659⟩)) (.branch (.leaf ⟨3918,3137,-1149,1329,-3598⟩) (.leaf ⟨3917,3243,-1060,1259,-3628⟩) (.leaf ⟨3908,3094,-1097,1343,-3633⟩) (.leaf ⟨3907,3196,-1008,1274,-3662⟩)) (.branch (.leaf ⟨3916,3347,-964,1189,-3660⟩) (.leaf ⟨3915,3449,-862,1120,-3694⟩) (.leaf ⟨3906,3297,-913,1206,-3694⟩) (.leaf ⟨3904,3397,-812,1138,-3729⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203321 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3934,3663,-857,1012,-3662⟩) (.leaf ⟨3933,3768,-739,941,-3702⟩) (.leaf ⟨3924,3606,-804,1032,-3697⟩) (.leaf ⟨3922,3708,-688,962,-3737⟩)) (.branch (.leaf ⟨3931,3871,-614,871,-3746⟩) (.leaf ⟨3929,3971,-482,802,-3792⟩) (.leaf ⟨3920,3807,-564,893,-3780⟩) (.leaf ⟨3919,3904,-433,826,-3826⟩)) (.branch (.leaf ⟨3913,3550,-753,1051,-3732⟩) (.leaf ⟨3911,3648,-638,983,-3772⟩) (.leaf ⟨3903,3494,-704,1070,-3766⟩) (.leaf ⟨3901,3589,-590,1003,-3805⟩)) (.branch (.leaf ⟨3909,3744,-516,916,-3814⟩) (.leaf ⟨3907,3837,-387,849,-3860⟩) (.leaf ⟨3899,3682,-469,937,-3847⟩) (.leaf ⟨3897,3772,-342,873,-3892⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203322 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3898,3052,-1047,1357,-3667⟩) (.leaf ⟨3897,3151,-959,1289,-3696⟩) (.leaf ⟨3888,3009,-998,1371,-3701⟩) (.leaf ⟨3887,3105,-910,1305,-3730⟩)) (.branch (.leaf ⟨3896,3248,-864,1222,-3728⟩) (.leaf ⟨3894,3344,-764,1155,-3762⟩) (.leaf ⟨3885,3200,-817,1239,-3761⟩) (.leaf ⟨3884,3293,-717,1173,-3795⟩)) (.branch (.leaf ⟨3878,2967,-950,1385,-3734⟩) (.leaf ⟨3877,3060,-863,1320,-3763⟩) (.leaf ⟨3869,2925,-904,1399,-3766⟩) (.leaf ⟨3867,3015,-818,1335,-3795⟩)) (.branch (.leaf ⟨3875,3152,-770,1255,-3794⟩) (.leaf ⟨3873,3242,-672,1190,-3827⟩) (.leaf ⟨3865,3104,-726,1271,-3826⟩) (.leaf ⟨3863,3191,-628,1208,-3859⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3892,3439,-657,1089,-3799⟩) (.leaf ⟨3890,3531,-544,1024,-3838⟩) (.leaf ⟨3882,3384,-611,1108,-3831⟩) (.leaf ⟨3880,3473,-499,1044,-3870⟩)) (.branch (.leaf ⟨3888,3620,-425,959,-3880⟩) (.leaf ⟨3886,3707,-299,896,-3924⟩) (.leaf ⟨3877,3559,-381,981,-3911⟩) (.leaf ⟨3875,3642,-257,918,-3955⟩)) (.branch (.leaf ⟨3871,3330,-567,1127,-3863⟩) (.leaf ⟨3869,3416,-456,1064,-3902⟩) (.leaf ⟨3861,3276,-524,1145,-3895⟩) (.leaf ⟨3859,3359,-415,1083,-3933⟩)) (.branch (.leaf ⟨3867,3499,-340,1002,-3943⟩) (.leaf ⟨3864,3579,-217,941,-3986⟩) (.leaf ⟨3856,3439,-300,1023,-3973⟩) (.leaf ⟨3853,3516,-178,963,-4016⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210000 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4435,3516,-2087,-1241,-1220⟩) (.leaf ⟨4434,3681,-1779,-1469,-1379⟩) (.leaf ⟨4432,3678,-2066,-1420,-1251⟩) (.leaf ⟨4431,3838,-1755,-1649,-1408⟩)) (.branch (.leaf ⟨4434,3831,-1446,-1697,-1555⟩) (.leaf ⟨4433,3967,-1090,-1913,-1753⟩) (.leaf ⟨4430,3982,-1420,-1872,-1584⟩) (.leaf ⟨4429,4110,-1061,-2089,-1780⟩)) (.branch (.leaf ⟨4428,3842,-2041,-1577,-1290⟩) (.leaf ⟨4428,3996,-1728,-1810,-1445⟩) (.leaf ⟨4425,4007,-2012,-1719,-1335⟩) (.leaf ⟨4424,4154,-1697,-1948,-1490⟩)) (.branch (.leaf ⟨4427,4133,-1391,-2034,-1619⟩) (.leaf ⟨4426,4253,-1030,-2252,-1811⟩) (.leaf ⟨4423,4284,-1359,-2172,-1662⟩) (.leaf ⟨4422,4396,-996,-2390,-1852⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210001 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4431,4087,-711,-2117,-1972⟩) (.leaf ⟨4429,4191,-310,-2313,-2213⟩) (.leaf ⟨4428,4222,-680,-2300,-1994⟩) (.leaf ⟨4426,4317,-277,-2497,-2231⟩)) (.branch (.leaf ⟨4428,4280,111,-2505,-2472⟩) (.leaf ⟨4430,4354,552,-2704,-2746⟩) (.leaf ⟨4425,4395,146,-2690,-2486⟩) (.leaf ⟨4427,4456,590,-2890,-2756⟩)) (.branch (.leaf ⟨4424,4356,-647,-2459,-2025⟩) (.leaf ⟨4422,4441,-242,-2658,-2258⟩) (.leaf ⟨4421,4489,-612,-2602,-2061⟩) (.leaf ⟨4418,4563,-206,-2798,-2291⟩)) (.branch (.leaf ⟨4422,4507,183,-2857,-2507⟩) (.leaf ⟨4424,4556,628,-3057,-2773⟩) (.leaf ⟨4418,4618,220,-2998,-2537⟩) (.leaf ⟨4420,4654,666,-3198,-2799⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210002 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4421,4174,-1981,-1835,-1389⟩) (.leaf ⟨4420,4313,-1664,-2063,-1542⟩) (.leaf ⟨4417,4342,-1947,-1930,-1450⟩) (.leaf ⟨4416,4473,-1628,-2156,-1602⟩)) (.branch (.leaf ⟨4419,4435,-1324,-2287,-1713⟩) (.leaf ⟨4418,4538,-961,-2505,-1900⟩) (.leaf ⟨4415,4586,-1287,-2379,-1770⟩) (.leaf ⟨4414,4679,-923,-2596,-1956⟩)) (.branch (.leaf ⟨4412,4511,-1911,-1999,-1518⟩) (.leaf ⟨4412,4633,-1590,-2226,-1668⟩) (.leaf ⟨4408,4682,-1872,-2049,-1592⟩) (.leaf ⟨4407,4794,-1550,-2271,-1741⟩)) (.branch (.leaf ⟨4411,4736,-1248,-2446,-1835⟩) (.leaf ⟨4410,4819,-883,-2662,-2018⟩) (.leaf ⟨4406,4887,-1207,-2488,-1906⟩) (.leaf ⟨4405,4959,-842,-2702,-2087⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210003 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4417,4621,-575,-2717,-2106⟩) (.leaf ⟨4414,4684,-168,-2914,-2332⟩) (.leaf ⟨4412,4751,-537,-2804,-2159⟩) (.leaf ⟨4410,4803,-130,-3006,-2381⟩)) (.branch (.leaf ⟨4415,4726,258,-3119,-2573⟩) (.leaf ⟨4417,4749,704,-3318,-2830⟩) (.leaf ⟨4411,4833,297,-3209,-2617⟩) (.leaf ⟨4413,4843,742,-3408,-2870⟩)) (.branch (.leaf ⟨4408,4881,-497,-2870,-2218⟩) (.leaf ⟨4405,4920,-90,-3068,-2437⟩) (.leaf ⟨4403,5009,-456,-2908,-2284⟩) (.leaf ⟨4401,5037,-50,-3108,-2499⟩)) (.branch (.leaf ⟨4407,4938,335,-3273,-2668⟩) (.leaf ⟨4409,4934,779,-3470,-2918⟩) (.leaf ⟨4403,5042,374,-3310,-2727⟩) (.leaf ⟨4405,5024,816,-3505,-2972⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210010 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4431,4412,1011,-2888,-3044⟩) (.leaf ⟨4432,4456,1489,-3062,-3363⟩) (.leaf ⟨4428,4501,1051,-3075,-3050⟩) (.leaf ⟨4429,4531,1531,-3249,-3364⟩)) (.branch (.leaf ⟨4432,4486,1983,-3219,-3706⟩) (.leaf ⟨4432,4502,2494,-3364,-4070⟩) (.leaf ⟨4429,4545,2026,-3406,-3701⟩) (.leaf ⟨4429,4544,2537,-3552,-4058⟩)) (.branch (.leaf ⟨4425,4587,1091,-3243,-3062⟩) (.leaf ⟨4426,4602,1571,-3417,-3370⟩) (.leaf ⟨4422,4671,1129,-3388,-3081⟩) (.leaf ⟨4422,4670,1610,-3559,-3386⟩)) (.branch (.leaf ⟨4426,4600,2067,-3576,-3701⟩) (.leaf ⟨4425,4582,2578,-3716,-4054⟩) (.leaf ⟨4422,4652,2105,-3718,-3710⟩) (.leaf ⟨4422,4617,2615,-3865,-4055⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210011 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4431,4504,3017,-3492,-4457⟩) (.leaf ⟨4429,4492,3545,-3601,-4866⟩) (.leaf ⟨4427,4528,3060,-3674,-4441⟩) (.leaf ⟨4425,4498,3586,-3783,-4843⟩)) (.branch (.leaf ⟨4426,4465,4050,-3692,-5297⟩) (.leaf ⟨4422,4426,4478,0,0⟩) (.leaf ⟨4423,4455,4085,-3879,-5264⟩) (.leaf ⟨4419,4401,4496,0,0⟩)) (.branch (.leaf ⟨4424,4549,3099,-3844,-4428⟩) (.leaf ⟨4422,4501,3622,-3954,-4822⟩) (.leaf ⟨4420,4566,3134,-3989,-4422⟩) (.leaf ⟨4418,4500,3653,-4099,-4809⟩)) (.branch (.leaf ⟨4419,4441,4114,-4045,-5237⟩) (.leaf ⟨4415,4374,4509,0,0⟩) (.leaf ⟨4415,4423,4137,-4191,-5216⟩) (.leaf ⟨4411,4344,4515,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210012 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4418,4752,1167,-3504,-3109⟩) (.leaf ⟨4419,4736,1647,-3680,-3406⟩) (.leaf ⟨4414,4831,1204,-3594,-3144⟩) (.leaf ⟨4415,4800,1682,-3770,-3436⟩)) (.branch (.leaf ⟨4419,4702,2141,-3840,-3725⟩) (.leaf ⟨4418,4649,2649,-3984,-4064⟩) (.leaf ⟨4415,4749,2174,-3930,-3748⟩) (.leaf ⟨4414,4679,2679,-4075,-4080⟩)) (.branch (.leaf ⟨4410,4908,1239,-3655,-3186⟩) (.leaf ⟨4411,4861,1715,-3830,-3473⟩) (.leaf ⟨4406,4983,1274,-3688,-3235⟩) (.leaf ⟨4407,4920,1747,-3862,-3516⟩)) (.branch (.leaf ⟨4411,4793,2205,-3991,-3778⟩) (.leaf ⟨4410,4706,2706,-4136,-4103⟩) (.leaf ⟨4407,4836,2233,-4022,-3815⟩) (.leaf ⟨4406,4732,2730,-4167,-4133⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210013 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4416,4581,3165,-4109,-4424⟩) (.leaf ⟨4414,4497,3680,-4221,-4802⟩) (.leaf ⟨4413,4592,3192,-4206,-4431⟩) (.leaf ⟨4410,4490,3701,-4315,-4802⟩)) (.branch (.leaf ⟨4411,4403,4154,-4314,-5200⟩) (.leaf ⟨4406,4313,4517,0,0⟩) (.leaf ⟨4407,4381,4167,-4409,-5191⟩) (.leaf ⟨4402,4281,4513,0,0⟩)) (.branch (.leaf ⟨4408,4601,3215,-4265,-4447⟩) (.leaf ⟨4406,4482,3718,-4379,-4809⟩) (.leaf ⟨4404,4609,3233,-4297,-4469⟩) (.leaf ⟨4402,4472,3730,-4412,-4822⟩)) (.branch (.leaf ⟨4402,4357,4174,-4471,-5190⟩) (.leaf ⟨4398,4219,4638,-4548,-5587⟩) (.leaf ⟨4398,4332,4177,-4506,-5194⟩) (.leaf ⟨4393,4214,4494,-4580,-5583⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210020 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4403,4853,-1832,-2077,-1671⟩) (.leaf ⟨4402,4956,-1508,-2295,-1819⟩) (.leaf ⟨4398,5026,-1790,-2088,-1754⟩) (.leaf ⟨4397,5118,-1465,-2301,-1901⟩)) (.branch (.leaf ⟨4401,5038,-1164,-2509,-1983⟩) (.leaf ⟨4400,5098,-799,-2720,-2161⟩) (.leaf ⟨4396,5188,-1120,-2511,-2063⟩) (.leaf ⟨4395,5238,-755,-2717,-2239⟩)) (.branch (.leaf ⟨4393,5200,-1746,-2082,-1839⟩) (.leaf ⟨4392,5280,-1420,-2290,-1986⟩) (.leaf ⟨4387,5376,-1702,-2062,-1927⟩) (.leaf ⟨4386,5444,-1374,-2265,-2073⟩)) (.branch (.leaf ⟨4391,5340,-1075,-2496,-2146⟩) (.leaf ⟨4390,5377,-710,-2697,-2321⟩) (.leaf ⟨4386,5491,-1028,-2466,-2232⟩) (.leaf ⟨4384,5516,-664,-2662,-2405⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210021 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4398,5137,-414,-2923,-2356⟩) (.leaf ⟨4396,5152,-9,-3121,-2567⟩) (.leaf ⟨4393,5264,-371,-2918,-2431⟩) (.leaf ⟨4391,5267,32,-3112,-2639⟩)) (.branch (.leaf ⟨4398,5144,413,-3320,-2791⟩) (.leaf ⟨4400,5112,852,-3511,-3032⟩) (.leaf ⟨4394,5246,452,-3308,-2860⟩) (.leaf ⟨4396,5200,888,-3496,-3097⟩)) (.branch (.leaf ⟨4388,5391,-327,-2894,-2510⟩) (.leaf ⟨4386,5381,73,-3084,-2715⟩) (.leaf ⟨4382,5517,-283,-2853,-2592⟩) (.leaf ⟨4381,5494,116,-3041,-2793⟩)) (.branch (.leaf ⟨4389,5346,491,-3275,-2932⟩) (.leaf ⟨4391,5286,924,-3458,-3166⟩) (.leaf ⟨4384,5446,530,-3225,-3007⟩) (.leaf ⟨4386,5373,958,-3403,-3237⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210022 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4382,5553,-1657,-2031,-2016⟩) (.leaf ⟨4381,5609,-1328,-2229,-2160⟩) (.leaf ⟨4376,5732,-1610,-1992,-2104⟩) (.leaf ⟨4375,5775,-1280,-2183,-2248⟩)) (.branch (.leaf ⟨4380,5643,-981,-2424,-2318⟩) (.leaf ⟨4379,5656,-618,-2615,-2489⟩) (.leaf ⟨4374,5797,-933,-2373,-2404⟩) (.leaf ⟨4373,5796,-570,-2558,-2574⟩)) (.branch (.leaf ⟨4370,5912,-1563,-1945,-2193⟩) (.leaf ⟨4369,5943,-1231,-2131,-2335⟩) (.leaf ⟨4363,6094,-1515,-1893,-2280⟩) (.leaf ⟨4362,6113,-1181,-2073,-2422⟩)) (.branch (.leaf ⟨4368,5952,-884,-2314,-2490⟩) (.leaf ⟨4366,5938,-522,-2494,-2658⟩) (.leaf ⟨4361,6109,-834,-2251,-2575⟩) (.leaf ⟨4360,6082,-473,-2425,-2741⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210023 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4376,5644,-238,-2801,-2674⟩) (.leaf ⟨4376,5608,158,-2983,-2872⟩) (.leaf ⟨4370,5772,-192,-2739,-2756⟩) (.leaf ⟨4371,5722,201,-2916,-2952⟩)) (.branch (.leaf ⟨4379,5547,569,-3162,-3084⟩) (.leaf ⟨4381,5459,993,-3333,-3310⟩) (.leaf ⟨4374,5647,608,-3088,-3160⟩) (.leaf ⟨4376,5546,1027,-3254,-3383⟩)) (.branch (.leaf ⟨4364,5900,-146,-2669,-2838⟩) (.leaf ⟨4365,5838,244,-2840,-3031⟩) (.leaf ⟨4358,6031,-98,-2594,-2918⟩) (.leaf ⟨4360,5954,288,-2759,-3108⟩)) (.branch (.leaf ⟨4368,5749,647,-3006,-3236⟩) (.leaf ⟨4370,5633,1061,-3165,-3455⟩) (.leaf ⟨4362,5852,686,-2919,-3311⟩) (.leaf ⟨4364,5722,1095,-3072,-3527⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210030 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4402,5057,1307,-3694,-3290⟩) (.leaf ⟨4402,4978,1776,-3863,-3566⟩) (.leaf ⟨4397,5130,1339,-3673,-3351⟩) (.leaf ⟨4398,5035,1804,-3841,-3621⟩)) (.branch (.leaf ⟨4402,4878,2258,-4022,-3860⟩) (.leaf ⟨4401,4756,2750,-4166,-4170⟩) (.leaf ⟨4398,4918,2281,-3997,-3908⟩) (.leaf ⟨4397,4779,2767,-4140,-4212⟩)) (.branch (.leaf ⟨4392,5201,1371,-3631,-3415⟩) (.leaf ⟨4393,5092,1830,-3795,-3681⟩) (.leaf ⟨4387,5273,1401,-3571,-3482⟩) (.leaf ⟨4388,5148,1855,-3730,-3743⟩)) (.branch (.leaf ⟨4393,4958,2301,-3947,-3962⟩) (.leaf ⟨4392,4803,2781,-4087,-4259⟩) (.leaf ⟨4388,4999,2320,-3878,-4018⟩) (.leaf ⟨4387,4826,2793,-4014,-4309⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210031 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4400,4615,3248,-4298,-4498⟩) (.leaf ⟨4397,4461,3738,-4410,-4844⟩) (.leaf ⟨4395,4621,3259,-4268,-4533⟩) (.leaf ⟨4392,4449,3742,-4379,-4870⟩)) (.branch (.leaf ⟨4393,4306,4176,-4505,-5206⟩) (.leaf ⟨4388,4180,4479,-4581,-5585⟩) (.leaf ⟨4388,4279,4170,-4474,-5223⟩) (.leaf ⟨4383,4146,4461,-4550,-5592⟩)) (.branch (.leaf ⟨4390,4626,3266,-4213,-4572⟩) (.leaf ⟨4387,4437,3741,-4323,-4901⟩) (.leaf ⟨4385,4632,3270,-4136,-4615⟩) (.leaf ⟨4382,4425,3737,-4244,-4936⟩)) (.branch (.leaf ⟨4383,4253,4160,-4416,-5246⟩) (.leaf ⟨4378,4112,4441,-4492,-5605⟩) (.leaf ⟨4378,4227,4147,-4335,-5272⟩) (.leaf ⟨4373,4078,4418,-4409,-5622⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210032 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4382,5345,1430,-3496,-3551⟩) (.leaf ⟨4383,5205,1878,-3650,-3806⟩) (.leaf ⟨4377,5417,1458,-3411,-3619⟩) (.leaf ⟨4378,5262,1900,-3559,-3870⟩)) (.branch (.leaf ⟨4383,5039,2336,-3793,-4076⟩) (.leaf ⟨4382,4849,2801,-3925,-4361⟩) (.leaf ⟨4377,5080,2350,-3696,-4135⟩) (.leaf ⟨4376,4874,2807,-3822,-4413⟩)) (.branch (.leaf ⟨4372,5490,1486,-3317,-3688⟩) (.leaf ⟨4372,5320,1921,-3459,-3934⟩) (.leaf ⟨4366,5565,1514,-3217,-3755⟩) (.leaf ⟨4366,5381,1941,-3353,-3996⟩)) (.branch (.leaf ⟨4372,5123,2363,-3591,-4193⟩) (.leaf ⟨4371,4901,2811,-3711,-4466⟩) (.leaf ⟨4366,5168,2374,-3479,-4250⟩) (.leaf ⟨4365,4930,2813,-3594,-4517⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210033 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4380,4639,3270,-4043,-4660⟩) (.leaf ⟨4377,4414,3729,-4147,-4973⟩) (.leaf ⟨4374,4646,3267,-3936,-4706⟩) (.leaf ⟨4372,4405,3717,-4036,-5012⟩)) (.leaf ⟨4423,4098,4272,-4255,-5472⟩) (.branch (.leaf ⟨4369,4656,3262,-3820,-4752⟩) (.leaf ⟨4366,4397,3702,-3915,-5051⟩) (.leaf ⟨4363,4668,3254,-3698,-4797⟩) (.leaf ⟨4360,4392,3684,-3787,-5089⟩)) (.leaf ⟨4413,4041,4221,-3982,-5530⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210200 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4357,6277,-1465,-1837,-2365⟩) (.leaf ⟨4356,6284,-1130,-2012,-2506⟩) (.leaf ⟨4350,6460,-1414,-1778,-2449⟩) (.leaf ⟨4349,6456,-1078,-1947,-2589⟩)) (.branch (.leaf ⟨4355,6267,-783,-2183,-2658⟩) (.leaf ⟨4353,6227,-422,-2351,-2822⟩) (.leaf ⟨4348,6428,-730,-2114,-2739⟩) (.leaf ⟨4346,6376,-371,-2276,-2901⟩)) (.branch (.leaf ⟨4343,6642,-1360,-1718,-2531⟩) (.leaf ⟨4342,6630,-1024,-1881,-2669⟩) (.leaf ⟨4335,6822,-1304,-1656,-2611⟩) (.leaf ⟨4334,6802,-968,-1814,-2748⟩)) (.branch (.leaf ⟨4341,6591,-676,-2042,-2818⟩) (.leaf ⟨4339,6526,-318,-2199,-2978⟩) (.leaf ⟨4333,6755,-620,-1970,-2895⟩) (.leaf ⟨4332,6680,-263,-2121,-3053⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210201 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4351,6163,-50,-2515,-2997⟩) (.leaf ⟨4354,6073,333,-2675,-3185⟩) (.leaf ⟨4344,6298,-1,-2434,-3074⟩) (.leaf ⟨4348,6195,379,-2588,-3259⟩)) (.branch (.leaf ⟨4356,5957,727,-2828,-3384⟩) (.leaf ⟨4359,5814,1130,-2975,-3596⟩) (.leaf ⟨4350,6065,767,-2735,-3455⟩) (.leaf ⟨4353,5908,1165,-2876,-3664⟩)) (.branch (.leaf ⟨4338,6436,49,-2351,-3149⟩) (.leaf ⟨4341,6320,426,-2499,-3331⟩) (.leaf ⟨4331,6577,102,-2268,-3222⟩) (.leaf ⟨4335,6448,474,-2410,-3401⟩)) (.branch (.leaf ⟨4344,6176,810,-2641,-3524⟩) (.leaf ⟨4346,6006,1201,-2776,-3729⟩) (.leaf ⟨4338,6292,853,-2546,-3591⟩) (.leaf ⟨4340,6107,1238,-2676,-3792⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210202 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4327,6995,-1245,-1593,-2689⟩) (.leaf ⟨4327,6972,-908,-1747,-2824⟩) (.leaf ⟨4319,7159,-1182,-1531,-2764⟩) (.leaf ⟨4319,7136,-846,-1679,-2898⟩)) (.branch (.leaf ⟨4326,6918,-562,-1897,-2970⟩) (.leaf ⟨4324,6835,-206,-2043,-3126⟩) (.leaf ⟨4318,7079,-500,-1824,-3042⟩) (.leaf ⟨4316,6990,-147,-1965,-3196⟩)) (.branch (.leaf ⟨4311,7310,-1114,-1468,-2837⟩) (.leaf ⟨4310,7291,-779,-1611,-2970⟩) (.leaf ⟨4302,7442,-1041,-1405,-2908⟩) (.leaf ⟨4302,7432,-709,-1544,-3039⟩)) (.branch (.leaf ⟨4309,7235,-435,-1751,-3112⟩) (.leaf ⟨4308,7143,-84,-1888,-3264⟩) (.leaf ⟨4301,7382,-366,-1679,-3180⟩) (.leaf ⟨4300,7292,-17,-1811,-3329⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210203 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4325,6722,156,-2185,-3292⟩) (.leaf ⟨4328,6581,525,-2321,-3468⟩) (.leaf ⟨4318,6869,213,-2102,-3360⟩) (.leaf ⟨4322,6718,578,-2233,-3533⟩)) (.branch (.leaf ⟨4331,6412,899,-2452,-3655⟩) (.leaf ⟨4334,6214,1277,-2576,-3853⟩) (.leaf ⟨4325,6536,947,-2359,-3717⟩) (.leaf ⟨4327,6326,1319,-2477,-3911⟩)) (.branch (.leaf ⟨4311,7017,273,-2019,-3425⟩) (.leaf ⟨4315,6857,635,-2146,-3596⟩) (.leaf ⟨4305,7164,337,-1938,-3488⟩) (.leaf ⟨4308,6999,695,-2059,-3656⟩)) (.branch (.leaf ⟨4318,6666,998,-2266,-3777⟩) (.leaf ⟨4321,6444,1363,-2380,-3967⟩) (.leaf ⟨4312,6800,1053,-2175,-3834⟩) (.leaf ⟨4314,6568,1412,-2284,-4021⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210220 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4293,7553,-964,-1343,-2977⟩) (.leaf ⟨4293,7555,-633,-1477,-3107⟩) (.leaf ⟨4284,7637,-881,-1281,-3044⟩) (.leaf ⟨4284,7655,-554,-1411,-3172⟩)) (.branch (.leaf ⟨4293,7515,-293,-1608,-3245⟩) (.leaf ⟨4293,7432,54,-1735,-3392⟩) (.leaf ⟨4284,7630,-216,-1538,-3308⟩) (.leaf ⟨4285,7558,128,-1660,-3454⟩)) (.branch (.leaf ⟨4275,7694,-795,-1220,-3108⟩) (.leaf ⟨4275,7730,-470,-1346,-3235⟩) (.leaf ⟨4265,7722,-706,-1159,-3171⟩) (.leaf ⟨4265,7776,-384,-1281,-3296⟩)) (.branch (.leaf ⟨4275,7722,-136,-1468,-3369⟩) (.leaf ⟨4278,7666,206,-1586,-3512⟩) (.leaf ⟨4265,7787,-52,-1399,-3428⟩) (.leaf ⟨4270,7751,288,-1513,-3569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210221 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,7306,405,-1857,-3549⟩) (.leaf ⟨4302,7141,759,-1974,-3714⟩) (.leaf ⟨4291,7441,477,-1778,-3607⟩) (.leaf ⟨4295,7279,827,-1890,-3770⟩)) (.branch (.leaf ⟨4305,6937,1113,-2085,-3889⟩) (.leaf ⟨4308,6697,1465,-2189,-4072⟩) (.leaf ⟨4298,7074,1177,-1997,-3941⟩) (.leaf ⟨4301,6830,1523,-2097,-4122⟩)) (.branch (.leaf ⟨4283,7561,553,-1700,-3664⟩) (.leaf ⟨4288,7408,900,-1808,-3824⟩) (.leaf ⟨4276,7664,631,-1623,-3718⟩) (.leaf ⟨4280,7525,976,-1727,-3875⟩)) (.branch (.leaf ⟨4291,7208,1245,-1910,-3992⟩) (.leaf ⟨4294,6964,1586,-2006,-4169⟩) (.leaf ⟨4284,7336,1319,-1825,-4040⟩) (.leaf ⟨4287,7097,1655,-1916,-4214⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210222 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4254,7722,-614,-1100,-3232⟩) (.leaf ⟨4255,7794,-296,-1217,-3355⟩) (.leaf ⟨4244,7696,-522,-1040,-3290⟩) (.leaf ⟨4244,7784,-207,-1154,-3412⟩)) (.branch (.leaf ⟨4256,7825,33,-1332,-3486⟩) (.leaf ⟨4262,7810,371,-1442,-3624⟩) (.leaf ⟨4247,7834,120,-1265,-3541⟩) (.leaf ⟨4254,7841,455,-1371,-3677⟩)) (.branch (.leaf ⟨4233,7646,-429,-982,-3347⟩) (.leaf ⟨4233,7748,-118,-1092,-3467⟩) (.leaf ⟨4222,7576,-338,-924,-3402⟩) (.leaf ⟨4222,7689,-30,-1031,-3520⟩)) (.branch (.leaf ⟨4238,7816,206,-1199,-3594⟩) (.leaf ⟨4245,7843,538,-1302,-3728⟩) (.leaf ⟨4229,7772,290,-1134,-3645⟩) (.leaf ⟨4236,7817,621,-1233,-3777⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210223 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4268,7744,713,-1547,-3771⟩) (.leaf ⟨4273,7624,1055,-1647,-3925⟩) (.leaf ⟨4260,7797,795,-1473,-3821⟩) (.leaf ⟨4265,7700,1136,-1569,-3973⟩)) (.branch (.leaf ⟨4277,7450,1395,-1741,-4087⟩) (.leaf ⟨4280,7223,1729,-1829,-4257⟩) (.leaf ⟨4269,7547,1475,-1659,-4131⟩) (.leaf ⟨4273,7336,1807,-1743,-4298⟩)) (.branch (.leaf ⟨4251,7823,877,-1399,-3870⟩) (.leaf ⟨4257,7750,1217,-1492,-4018⟩) (.leaf ⟨4243,7819,958,-1327,-3916⟩) (.leaf ⟨4248,7772,1297,-1417,-4062⟩)) (.branch (.leaf ⟨4262,7621,1556,-1579,-4174⟩) (.leaf ⟨4265,7433,1887,-1659,-4337⟩) (.leaf ⟨4253,7669,1636,-1500,-4215⟩) (.leaf ⟨4258,7507,1968,-1577,-4375⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3859,2883,-859,1413,-3798⟩) (.leaf ⟨3857,2971,-774,1350,-3827⟩) (.leaf ⟨3849,2842,-816,1426,-3829⟩) (.leaf ⟨3847,2927,-731,1364,-3858⟩)) (.branch (.leaf ⟨3855,3057,-682,1287,-3857⟩) (.leaf ⟨3853,3141,-585,1225,-3890⟩) (.leaf ⟨3845,3010,-640,1303,-3888⟩) (.leaf ⟨3843,3092,-544,1242,-3921⟩)) (.branch (.leaf ⟨3839,2801,-774,1440,-3860⟩) (.leaf ⟨3837,2883,-689,1379,-3888⟩) (.leaf ⟨3830,2760,-733,1453,-3890⟩) (.leaf ⟨3828,2840,-649,1394,-3918⟩)) (.branch (.leaf ⟨3835,2964,-600,1319,-3919⟩) (.leaf ⟨3833,3043,-505,1259,-3951⟩) (.leaf ⟨3825,2918,-561,1334,-3948⟩) (.leaf ⟨3823,2994,-467,1275,-3981⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3851,3223,-483,1164,-3926⟩) (.leaf ⟨3848,3303,-375,1103,-3963⟩) (.leaf ⟨3841,3171,-443,1182,-3956⟩) (.leaf ⟨3838,3248,-336,1122,-3993⟩)) (.branch (.leaf ⟨3846,3381,-261,1043,-4003⟩) (.leaf ⟨3843,3455,-141,984,-4045⟩) (.leaf ⟨3835,3323,-224,1064,-4032⟩) (.leaf ⟨3832,3394,-106,1006,-4074⟩)) (.branch (.leaf ⟨3830,3119,-405,1199,-3986⟩) (.leaf ⟨3828,3194,-299,1141,-4022⟩) (.leaf ⟨3820,3068,-368,1217,-4015⟩) (.leaf ⟨3817,3140,-263,1160,-4051⟩)) (.branch (.leaf ⟨3825,3265,-188,1084,-4061⟩) (.leaf ⟨3822,3334,-72,1027,-4102⟩) (.leaf ⟨3814,3209,-154,1103,-4089⟩) (.leaf ⟨3811,3275,-39,1048,-4130⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3136,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3820,2720,-693,1467,-3920⟩) (.leaf ⟨3818,2797,-610,1408,-3948⟩) (.leaf ⟨3811,2680,-655,1480,-3950⟩) (.leaf ⟨3808,2754,-573,1422,-3977⟩)) (.branch (.leaf ⟨3815,2872,-523,1350,-3978⟩) (.leaf ⟨3813,2946,-430,1292,-4010⟩) (.leaf ⟨3805,2827,-486,1365,-4007⟩) (.leaf ⟨3803,2899,-394,1308,-4038⟩)) (.branch (.leaf ⟨3801,2640,-618,1494,-3978⟩) (.leaf ⟨3799,2712,-536,1437,-4006⟩) (.leaf ⟨3792,2601,-582,1507,-4007⟩) (.leaf ⟨3789,2671,-501,1451,-4034⟩)) (.branch (.leaf ⟨3796,2783,-450,1380,-4035⟩) (.leaf ⟨3793,2852,-359,1324,-4066⟩) (.leaf ⟨3786,2739,-416,1395,-4063⟩) (.leaf ⟨3783,2805,-326,1340,-4094⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3136,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3810,3018,-332,1235,-4043⟩) (.leaf ⟨3807,3087,-229,1178,-4079⟩) (.leaf ⟨3800,2968,-297,1252,-4071⟩) (.leaf ⟨3797,3034,-195,1197,-4107⟩)) (.branch (.leaf ⟨3804,3153,-120,1123,-4117⟩) (.leaf ⟨3801,3217,-7,1069,-4157⟩) (.leaf ⟨3794,3098,-89,1142,-4144⟩) (.leaf ⟨3792,3159,23,1089,-4183⟩)) (.branch (.leaf ⟨3790,2918,-264,1269,-4099⟩) (.leaf ⟨3787,2983,-163,1215,-4134⟩) (.leaf ⟨3780,2870,-232,1286,-4126⟩) (.leaf ⟨3777,2931,-133,1233,-4161⟩)) (.branch (.leaf ⟨3783,3044,-58,1161,-4171⟩) (.leaf ⟨3783,3102,52,1109,-4210⟩) (.leaf ⟨3773,2991,-29,1180,-4197⟩) (.leaf ⟨3775,3047,80,1129,-4235⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3200,3264⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3782,2562,-547,1520,-4035⟩) (.leaf ⟨3779,2629,-467,1465,-4062⟩) (.leaf ⟨3773,2523,-513,1533,-4062⟩) (.leaf ⟨3770,2588,-434,1478,-4089⟩)) (.branch (.leaf ⟨3776,2695,-383,1410,-4090⟩) (.leaf ⟨3774,2760,-294,1356,-4121⟩) (.leaf ⟨3767,2652,-351,1425,-4117⟩) (.leaf ⟨3764,2714,-263,1371,-4147⟩)) (.branch (.outside) (.leaf ⟨3760,2548,-402,1492,-4116⟩) (.outside) (.outside)) (.branch (.leaf ⟨3757,2610,-320,1439,-4144⟩) (.leaf ⟨3754,2670,-233,1387,-4173⟩) (.leaf ⟨3748,2568,-290,1453,-4170⟩) (.leaf ⟨3744,2625,-204,1402,-4199⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3200,3264⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3770,2822,-201,1303,-4153⟩) (.leaf ⟨3767,2881,-103,1250,-4187⟩) (.leaf ⟨3760,2774,-171,1319,-4179⟩) (.leaf ⟨3757,2831,-74,1268,-4213⟩)) (.branch (.leaf ⟨3763,2938,0,1199,-4223⟩) (.leaf ⟨3767,2992,106,1148,-4260⟩) (.leaf ⟨3755,2886,27,1217,-4248⟩) (.leaf ⟨3759,2937,132,1167,-4285⟩)) (.branch (.leaf ⟨3751,2727,-142,1335,-4205⟩) (.leaf ⟨3747,2782,-47,1285,-4238⟩) (.leaf ⟨3741,2681,-115,1351,-4230⟩) (.leaf ⟨3737,2734,-21,1302,-4263⟩)) (.branch (.leaf ⟨3747,2835,53,1235,-4273⟩) (.leaf ⟨3751,2884,156,1186,-4309⟩) (.leaf ⟨3739,2784,78,1253,-4297⟩) (.leaf ⟨3743,2831,180,1205,-4333⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3264,3328⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3738,2526,-261,1468,-4195⟩) (.leaf ⟨3735,2582,-177,1417,-4224⟩) (.outside) (.leaf ⟨3725,2539,-150,1432,-4249⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3264,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3731,2635,-88,1367,-4255⟩) (.leaf ⟨3728,2686,5,1318,-4287⟩) (.leaf ⟨3722,2590,-62,1383,-4280⟩) (.leaf ⟨3720,2639,29,1335,-4311⟩)) (.branch (.leaf ⟨3731,2734,101,1270,-4321⟩) (.leaf ⟨3735,2780,202,1223,-4357⟩) (.leaf ⟨3723,2685,124,1287,-4345⟩) (.leaf ⟨3727,2729,224,1241,-4380⟩)) (.branch (.leaf ⟨3712,2546,-38,1398,-4304⟩) (.leaf ⟨3712,2593,52,1351,-4335⟩) (.leaf ⟨3703,2502,-14,1413,-4328⟩) (.leaf ⟨3705,2547,75,1367,-4358⟩)) (.branch (.leaf ⟨3716,2637,146,1304,-4368⟩) (.leaf ⟨3719,2679,244,1259,-4402⟩) (.leaf ⟨3708,2590,167,1321,-4391⟩) (.leaf ⟨3711,2629,263,1276,-4425⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200100 box200101 box200102 box200103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200110 box200111 box200112 box200113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2176,2304⟩⟩ :=
  covered_branch box200120 box200121 box200122 box200123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2176,2304⟩⟩ :=
  covered_branch box200130 box200131 box200132 box200133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2304,2432⟩⟩ :=
  covered_branch box200300 box200301 box200302 box200303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2304,2432⟩⟩ :=
  covered_branch box200310 box200311 box200312 box200313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2432,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2432,2560⟩⟩ :=
  covered_branch box200330 box200331 box200332 box200333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201000 box201001 box201002 box201003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201010 box201011 box201012 box201013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201020 box201021 box201022 box201023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201030 box201031 box201032 box201033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201100 box201101 box201102 box201103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201110 box201111 box201112 box201113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201120 box201121 box201122 box201123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201130 box201131 box201132 box201133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201200 box201201 box201202 box201203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20121 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201210 box201211 box201212 box201213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201220 box201221 box201222 box201223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20123 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201230 box201231 box201232 box201233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20130 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201300 box201301 box201302 box201303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201310 box201311 box201312 box201313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20132 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201320 box201321 box201322 box201323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20133 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201330 box201331 box201332 box201333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20210 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2560,2688⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20211 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2560,2688⟩⟩ :=
  covered_branch box202110 box202111 box202112 box202113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20212 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2688,2816⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20213 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3971,1291,-2801,2925,-2737⟩) (.leaf ⟨3974,1354,-2814,2849,-2739⟩) (.outside) (.leaf ⟨3969,1361,-2784,2824,-2759⟩)) (.outside) (.branch (.outside) (.leaf ⟨3965,1367,-2754,2797,-2781⟩) (.outside) (.outside))) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20300 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203000 box203001 box203002 box203003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20301 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203010 box203011 box203012 box203013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20302 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203020 box203021 box203022 box203023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20303 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203030 box203031 box203032 box203033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20310 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203100 box203101 box203102 box203103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20311 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203110 box203111 box203112 box203113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20312 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203120 box203121 box203122 box203123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20313 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203130 box203131 box203132 box203133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2816,2944⟩⟩ :=
  covered_branch box203200 box203201 box203202 box203203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2816,2944⟩⟩ :=
  covered_branch box203210 box203211 box203212 box203213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3854,2197,-1819,1965,-3356⟩) (.leaf ⟨3855,2252,-1802,1929,-3361⟩) (.leaf ⟨3850,2189,-1792,1966,-3374⟩) (.leaf ⟨3851,2243,-1774,1931,-3378⟩)) (.outside) (.branch (.outside) (.leaf ⟨3846,2233,-1748,1933,-3396⟩) (.outside) (.leaf ⟨3842,2224,-1721,1935,-3413⟩))) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2944,3072⟩⟩ :=
  covered_branch box203230 box203231 box203232 box203233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20330 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2816,2944⟩⟩ :=
  covered_branch box203300 box203301 box203302 box203303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20331 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4018,4670,-787,520,-3546⟩) (.leaf ⟨4017,4796,-625,440,-3604⟩) (.leaf ⟨4006,4591,-724,548,-3586⟩) (.leaf ⟨4005,4713,-564,470,-3643⟩)) (.branch (.leaf ⟨4016,4919,-454,361,-3666⟩) (.leaf ⟨4015,5037,-273,284,-3731⟩) (.leaf ⟨4004,4831,-395,393,-3704⟩) (.leaf ⟨4003,4945,-216,317,-3769⟩)) (.branch (.leaf ⟨3995,4514,-663,575,-3625⟩) (.leaf ⟨3994,4632,-505,499,-3682⟩) (.leaf ⟨3984,4438,-605,603,-3664⟩) (.leaf ⟨3982,4551,-448,528,-3719⟩)) (.leaf ⟨4089,4756,-224,403,-3792⟩)) (.branch (.leaf ⟨4108,5155,43,190,-3855⟩) (.leaf ⟨4127,5352,458,50,-4008⟩) (.leaf ⟨4090,4960,143,261,-3925⟩) (.leaf ⟨4108,5139,546,129,-4073⟩)) (.branch (.branch (.leaf ⟨3972,4362,-548,629,-3701⟩) (.leaf ⟨3971,4471,-394,556,-3756⟩) (.leaf ⟨3961,4287,-494,656,-3737⟩) (.leaf ⟨3960,4392,-341,585,-3792⟩)) (.leaf ⟨4064,4584,-121,465,-3862⟩) (.branch (.leaf ⟨3950,4213,-441,682,-3773⟩) (.leaf ⟨3948,4314,-291,612,-3827⟩) (.leaf ⟨3939,4140,-391,708,-3808⟩) (.leaf ⟨3937,4238,-242,640,-3861⟩)) (.leaf ⟨4039,4416,-27,526,-3930⟩)) (.branch (.leaf ⟨4072,4770,235,330,-3992⟩) (.leaf ⟨4090,4933,625,205,-4135⟩) (.leaf ⟨4055,4587,319,398,-4056⟩) (.leaf ⟨4072,4733,695,278,-4194⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20332 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2944,3072⟩⟩ :=
  covered_branch box203320 box203321 box203322 box203323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20333 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3928,4068,-342,734,-3842⟩) (.leaf ⟨3926,4162,-196,667,-3894⟩) (.leaf ⟨3916,3997,-296,759,-3875⟩) (.leaf ⟨3914,4087,-151,694,-3927⟩)) (.leaf ⟨4020,4254,59,584,-3994⟩) (.branch (.leaf ⟨3905,3927,-251,784,-3908⟩) (.leaf ⟨3903,4013,-108,720,-3959⟩) (.leaf ⟨3894,3858,-208,809,-3940⟩) (.leaf ⟨3892,3941,-67,746,-3990⟩)) (.leaf ⟨4004,4096,139,641,-4056⟩)) (.branch (.leaf ⟨4038,4409,395,462,-4116⟩) (.leaf ⟨4053,4541,758,349,-4250⟩) (.leaf ⟨4020,4237,463,525,-4174⟩) (.leaf ⟨4035,4355,815,418,-4302⟩)) (.branch (.leaf ⟨3980,3795,-78,815,-4011⟩) (.leaf ⟨3987,3942,211,697,-4114⟩) (.leaf ⟨3957,3659,-3,863,-4070⟩) (.leaf ⟨3970,3794,277,750,-4170⟩)) (.branch (.leaf ⟨4003,4071,525,586,-4228⟩) (.leaf ⟨4017,4176,864,483,-4353⟩) (.leaf ⟨3985,3910,581,644,-4281⟩) (.leaf ⟨4000,4004,908,547,-4400⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21000 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2048,2176⟩⟩ :=
  covered_branch box210000 box210001 box210002 box210003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21001 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2048,2176⟩⟩ :=
  covered_branch box210010 box210011 box210012 box210013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21002 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2176,2304⟩⟩ :=
  covered_branch box210020 box210021 box210022 box210023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21003 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2176,2304⟩⟩ :=
  covered_branch box210030 box210031 box210032 box210033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21010 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4417,4377,4766,0,0⟩) (.leaf ⟨4412,4323,4928,0,0⟩) (.leaf ⟨4413,4344,4763,0,0⟩) (.leaf ⟨4408,4287,4908,0,0⟩)) (.leaf ⟨4446,4220,5055,-4260,-7354⟩) (.branch (.leaf ⟨4409,4309,4754,0,0⟩) (.leaf ⟨4404,4249,4899,0,0⟩) (.leaf ⟨4405,4269,4797,0,0⟩) (.leaf ⟨4400,4212,4870,0,0⟩)) (.leaf ⟨4439,4143,4998,-4563,-7227⟩)) (.branch (.leaf ⟨4435,4101,5215,-4280,-8411⟩) (.leaf ⟨4427,3976,5377,-4284,-9508⟩) (.leaf ⟨4428,4022,5154,-4565,-8243⟩) (.leaf ⟨4420,3895,5313,-4540,-9296⟩)) (.branch (.branch (.leaf ⟨4401,4233,4768,0,0⟩) (.leaf ⟨4395,4175,4841,0,0⟩) (.leaf ⟨4396,4203,4705,0,0⟩) (.leaf ⟨4391,4138,4812,0,0⟩)) (.leaf ⟨4431,4067,4938,-4776,-7119⟩) (.leaf ⟨4436,4113,4731,-4823,-6156⟩) (.leaf ⟨4423,3992,4877,-4869,-7033⟩)) (.branch (.leaf ⟨4420,3944,5091,-4767,-8089⟩) (.leaf ⟨4412,3815,5248,-4718,-9095⟩) (.leaf ⟨4413,3867,5028,-4858,-7955⟩) (.leaf ⟨4405,3737,5182,-4786,-8911⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21011 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4420,3845,5543,-4264,-10638⟩) (.leaf ⟨4416,3707,5712,-4231,-11791⟩) (.leaf ⟨4413,3763,5476,-4481,-10377⟩) (.leaf ⟨4409,3623,5641,-4395,-11476⟩)) (.branch (.leaf ⟨4414,3562,5882,0,0⟩) (.leaf ⟨4413,3407,6054,0,0⟩) (.leaf ⟨4407,3477,5808,0,0⟩) (.leaf ⟨4407,3323,5975,0,0⟩)) (.branch (.leaf ⟨4406,3681,5407,-4625,-10125⟩) (.leaf ⟨4402,3541,5569,-4478,-11169⟩) (.leaf ⟨4399,3602,5339,-4650,-9890⟩) (.leaf ⟨4395,3461,5497,-4435,-10880⟩)) (.branch (.leaf ⟨4401,3394,5732,-4253,-12217⟩) (.leaf ⟨4401,3240,5896,0,0⟩) (.leaf ⟨4394,3313,5657,-4108,-11868⟩) (.leaf ⟨4395,3159,5817,-3602,-12839⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21012 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4428,4041,4671,-4777,-6143⟩) (.leaf ⟨4415,3918,4816,-4826,-6973⟩) (.leaf ⟨4419,3970,4609,-4610,-6150⟩) (.leaf ⟨4406,3845,4753,-4654,-6935⟩)) (.branch (.leaf ⟨4404,3791,4964,-4802,-7847⟩) (.leaf ⟨4396,3660,5116,-4707,-8752⟩) (.leaf ⟨4396,3717,4899,-4621,-7760⟩) (.leaf ⟨4388,3584,5048,-4501,-8614⟩)) (.branch (.leaf ⟨4409,3899,4547,-4362,-6169⟩) (.leaf ⟨4397,3773,4689,-4395,-6911⟩) (.leaf ⟨4400,3829,4484,-4073,-6191⟩) (.leaf ⟨4387,3702,4625,-4090,-6891⟩)) (.branch (.leaf ⟨4387,3643,4834,-4347,-7688⟩) (.leaf ⟨4380,3510,4981,-4208,-8491⟩) (.leaf ⟨4378,3571,4768,-4027,-7623⟩) (.leaf ⟨4371,3436,4913,-3872,-8377⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21013 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4391,3524,5269,-4531,-9678⟩) (.leaf ⟨4388,3382,5425,-4252,-10611⟩) (.leaf ⟨4383,3447,5200,-4287,-9486⟩) (.leaf ⟨4380,3305,5352,-3959,-10362⟩)) (.leaf ⟨4449,3119,5621,-3415,-11816⟩) (.branch (.leaf ⟨4375,3372,5130,-3967,-9309⟩) (.leaf ⟨4372,3229,5280,-3611,-10127⟩) (.leaf ⟨4366,3298,5059,-3616,-9141⟩) (.leaf ⟨4364,3154,5207,-3249,-9902⟩)) (.leaf ⟨4438,2966,5467,-2652,-11158⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2304,2432⟩⟩ :=
  covered_branch box210200 box210201 box210202 box210203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4360,5643,1541,-3114,-3821⟩) (.leaf ⟨4361,5443,1960,-3244,-4057⟩) (.leaf ⟨4354,5723,1569,-3009,-3884⟩) (.leaf ⟨4355,5509,1980,-3133,-4116⟩)) (.branch (.leaf ⟨4360,5216,2385,-3364,-4306⟩) (.leaf ⟨4359,4962,2814,-3474,-4568⟩) (.leaf ⟨4354,5267,2395,-3248,-4360⟩) (.leaf ⟨4353,4997,2813,-3352,-4616⟩)) (.branch (.leaf ⟨4348,5806,1598,-2903,-3946⟩) (.leaf ⟨4349,5579,1999,-3022,-4173⟩) (.leaf ⟨4342,5894,1627,-2797,-4005⟩) (.leaf ⟨4342,5653,2020,-2910,-4228⟩)) (.branch (.leaf ⟨4348,5322,2405,-3131,-4412⟩) (.leaf ⟨4347,5037,2812,-3229,-4662⟩) (.leaf ⟨4342,5381,2415,-3014,-4462⟩) (.leaf ⟨4341,5081,2811,-3108,-4706⟩))) (.branch (.leaf ⟨4411,4542,3448,-3559,-4999⟩) (.leaf ⟨4403,3991,4161,-3695,-5584⟩) (.leaf ⟨4401,4573,3410,-3294,-5075⟩) (.leaf ⟨4392,3950,4095,-3411,-5631⟩)) (.branch (.branch (.leaf ⟨4335,5988,1658,-2692,-4061⟩) (.leaf ⟨4336,5732,2042,-2800,-4280⟩) (.leaf ⟨4329,6086,1692,-2589,-4116⟩) (.leaf ⟨4329,5817,2066,-2691,-4330⟩)) (.leaf ⟨4395,5324,2622,-2887,-4649⟩) (.branch (.leaf ⟨4322,6192,1729,-2486,-4168⟩) (.leaf ⟨4323,5909,2093,-2584,-4378⟩) (.leaf ⟨4316,6304,1769,-2385,-4217⟩) (.leaf ⟨4317,6009,2124,-2479,-4423⟩)) (.leaf ⟨4386,5467,2642,-2658,-4729⟩)) (.branch (.leaf ⟨4390,4626,3371,-3036,-5141⟩) (.leaf ⟨4381,3926,4022,-3135,-5670⟩) (.leaf ⟨4380,4710,3334,-2789,-5199⟩) (.leaf ⟨4370,3927,3945,-2871,-5701⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2432,2560⟩⟩ :=
  covered_branch box210220 box210221 box210222 box210223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4309,6423,1814,-2286,-4265⟩) (.leaf ⟨4310,6117,2159,-2375,-4466⟩) (.leaf ⟨4303,6549,1865,-2189,-4310⟩) (.leaf ⟨4304,6232,2200,-2274,-4507⟩)) (.leaf ⟨4377,5645,2677,-2437,-4801⟩) (.leaf ⟨4371,6588,2114,-2087,-4469⟩) (.leaf ⟨4368,5862,2738,-2227,-4866⟩)) (.branch (.leaf ⟨4370,4831,3310,-2552,-5249⟩) (.leaf ⟨4358,3619,4026,-2620,-5725⟩) (.leaf ⟨4361,4998,3309,-2327,-5292⟩) (.leaf ⟨4345,3552,3961,-2382,-5744⟩)) (.branch (.leaf ⟨4363,6853,2246,-1901,-4543⟩) (.leaf ⟨4360,6116,2832,-2026,-4922⟩) (.leaf ⟨4355,7095,2400,-1722,-4611⟩) (.leaf ⟨4353,3682,3564,-1834,-4973⟩)) (.branch (.leaf ⟨4348,3617,3762,-2113,-5328⟩) (.leaf ⟨4332,3485,3895,-2157,-5756⟩) (.leaf ⟨4334,3550,3697,-1909,-5358⟩) (.leaf ⟨4319,3419,3829,-1943,-5764⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21030 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4389,3762,4419,-3769,-6210⟩) (.leaf ⟨4377,3631,4560,-3771,-6870⟩) (.leaf ⟨4379,3691,4356,-3467,-6223⟩) (.leaf ⟨4367,3561,4494,-3455,-6846⟩)) (.branch (.leaf ⟨4368,3499,4701,-3694,-7559⟩) (.leaf ⟨4361,3364,4844,-3528,-8265⟩) (.leaf ⟨4358,3428,4634,-3367,-7493⟩) (.leaf ⟨4352,3292,4776,-3193,-8154⟩)) (.branch (.leaf ⟨4368,3623,4291,-3176,-6230⟩) (.leaf ⟨4356,3492,4428,-3151,-6818⟩) (.leaf ⟨4356,3555,4226,-2898,-6232⟩) (.leaf ⟨4345,3423,4362,-2863,-6785⟩)) (.branch (.leaf ⟨4348,3358,4567,-3054,-7425⟩) (.leaf ⟨4342,3222,4707,-2876,-8043⟩) (.leaf ⟨4337,3289,4499,-2758,-7355⟩) (.leaf ⟨4332,3152,4638,-2578,-7933⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21031 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4357,3225,4989,-3265,-8978⟩) (.leaf ⟨4356,3081,5134,-2898,-9684⟩) (.leaf ⟨4348,3153,4918,-2929,-8818⟩) (.leaf ⟨4347,3009,5061,-2566,-9473⟩)) (.leaf ⟨4427,2820,5313,-1980,-10551⟩) (.branch (.leaf ⟨4339,3082,4847,-2612,-8662⟩) (.leaf ⟨4338,2938,4988,-2257,-9269⟩) (.leaf ⟨4329,3012,4776,-2317,-8508⟩) (.leaf ⟨4329,2868,4915,-1971,-9070⟩)) (.leaf ⟨4414,2675,5163,-1414,-9992⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21032 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4344,3488,4160,-2635,-6227⟩) (.leaf ⟨4334,3355,4296,-2591,-6749⟩) (.leaf ⟨4332,3420,4094,-2387,-6218⟩) (.leaf ⟨4322,3288,4229,-2334,-6709⟩)) (.branch (.leaf ⟨4326,3221,4432,-2480,-7283⟩) (.leaf ⟨4321,3083,4568,-2299,-7823⟩) (.leaf ⟨4314,3153,4364,-2220,-7210⟩) (.leaf ⟨4310,3015,4499,-2039,-7714⟩)) (.branch (.leaf ⟨4319,3353,4028,-2152,-6204⟩) (.leaf ⟨4310,3220,4162,-2093,-6666⟩) (.leaf ⟨4306,3287,3962,-1931,-6187⟩) (.leaf ⟨4297,3154,4095,-1867,-6622⟩)) (.branch (.leaf ⟨4303,3086,4296,-1976,-7136⟩) (.leaf ⟨4299,2948,4430,-1796,-7607⟩) (.leaf ⟨4291,3019,4228,-1748,-7062⟩) (.leaf ⟨4288,2882,4360,-1570,-7502⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21033 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.leaf ⟨4401,2838,4738,-1756,-8538⟩) (.leaf ⟨4402,2502,5051,-938,-9482⟩) (.leaf ⟨4386,2702,4606,-1292,-8217⟩) (.leaf ⟨4388,2192,5147,-540,-9017⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4210,7489,-249,-868,-3456⟩) (.leaf ⟨4212,7611,56,-971,-3572⟩) (.leaf ⟨4198,7390,-162,-811,-3507⟩) (.leaf ⟨4202,7517,140,-912,-3622⟩)) (.branch (.leaf ⟨4220,7705,373,-1071,-3695⟩) (.leaf ⟨4227,7766,701,-1166,-3825⟩) (.leaf ⟨4210,7620,453,-1008,-3743⟩) (.leaf ⟨4218,7693,778,-1100,-3871⟩)) (.branch (.leaf ⟨4186,7280,-77,-756,-3558⟩) (.leaf ⟨4193,7410,220,-853,-3670⟩) (.leaf ⟨4174,7162,4,-702,-3606⟩) (.leaf ⟨4182,7293,297,-796,-3717⟩)) (.branch (.leaf ⟨4200,7519,530,-946,-3789⟩) (.leaf ⟨4208,7602,852,-1035,-3915⟩) (.leaf ⟨4190,7405,604,-886,-3834⟩) (.leaf ⟨4198,7495,921,-972,-3957⟩))) (.branch (.branch (.leaf ⟨4234,7788,1036,-1257,-3961⟩) (.leaf ⟨4240,7765,1375,-1343,-4105⟩) (.leaf ⟨4224,7732,1111,-1188,-4005⟩) (.leaf ⟨4231,7730,1449,-1270,-4145⟩)) (.leaf ⟨4342,7635,1919,-1421,-4350⟩) (.branch (.leaf ⟨4215,7654,1182,-1120,-4046⟩) (.leaf ⟨4221,7670,1519,-1199,-4184⟩) (.leaf ⟨4205,7558,1249,-1053,-4087⟩) (.leaf ⟨4212,7588,1584,-1129,-4222⟩)) (.leaf ⟨4329,7587,2060,-1270,-4419⟩)) (.branch (.leaf ⟨4259,7043,262,-667,-3730⟩) (.leaf ⟨4281,7270,862,-838,-3958⟩) (.leaf ⟨4240,6784,400,-560,-3816⟩) (.leaf ⟨4262,7003,983,-720,-4037⟩)) (.branch (.leaf ⟨4299,7413,1506,-992,-4209⟩) (.leaf ⟨4315,7438,2177,-1125,-4482⟩) (.leaf ⟨4281,7156,1610,-863,-4278⟩) (.leaf ⟨4298,7217,2271,-986,-4540⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4347,7271,2564,-1552,-4672⟩) (.leaf ⟨4338,3616,3498,-1651,-5017⟩) (.leaf ⟨4338,7342,2718,-1388,-4727⟩) (.leaf ⟨4322,3549,3432,-1478,-5056⟩)) (.branch (.leaf ⟨4320,3484,3631,-1716,-5383⟩) (.leaf ⟨4305,3353,3764,-1741,-5768⟩) (.leaf ⟨4305,3418,3565,-1533,-5404⟩) (.leaf ⟨4290,3286,3698,-1550,-5768⟩)) (.branch (.leaf ⟨4325,7296,2846,-1233,-4776⟩) (.leaf ⟨4306,3482,3366,-1312,-5090⟩) (.leaf ⟨4310,3546,3165,-1084,-4821⟩) (.leaf ⟨4290,3415,3301,-1155,-5120⟩)) (.branch (.leaf ⟨4289,3351,3500,-1359,-5421⟩) (.leaf ⟨4275,3220,3632,-1370,-5765⟩) (.leaf ⟨4273,3285,3434,-1194,-5434⟩) (.leaf ⟨4260,3154,3567,-1199,-5760⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4221,6522,525,-457,-3897⟩) (.leaf ⟨4242,6727,1090,-607,-4110⟩) (.leaf ⟨4202,6261,638,-358,-3974⟩) (.leaf ⟨4223,6449,1184,-498,-4179⟩)) (.branch (.leaf ⟨4262,6876,1698,-740,-4342⟩) (.leaf ⟨4279,6951,2342,-853,-4593⟩) (.leaf ⟨4242,6588,1771,-622,-4402⟩) (.leaf ⟨4259,6663,2395,-726,-4642⟩)) (.branch (.leaf ⟨4184,6007,740,-261,-4045⟩) (.leaf ⟨4203,6176,1266,-393,-4243⟩) (.leaf ⟨4164,5760,830,-169,-4112⟩) (.leaf ⟨4183,5911,1338,-292,-4302⟩)) (.branch (.leaf ⟨4222,6300,1833,-508,-4457⟩) (.leaf ⟨4239,6368,2434,-604,-4687⟩) (.leaf ⟨4202,6019,1883,-399,-4508⟩) (.leaf ⟨4218,6076,2461,-488,-4728⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4292,3478,3100,-942,-4862⟩) (.leaf ⟨4273,3348,3235,-1005,-5146⟩) (.leaf ⟨4274,3409,3034,-807,-4898⟩) (.leaf ⟨4255,3280,3171,-863,-5169⟩)) (.branch (.leaf ⟨4257,3218,3369,-1039,-5444⟩) (.leaf ⟨4245,3089,3502,-1039,-5752⟩) (.leaf ⟨4240,3152,3305,-891,-5451⟩) (.leaf ⟨4229,3023,3437,-887,-5742⟩)) (.branch (.leaf ⟨4253,6368,3063,-679,-4931⟩) (.leaf ⟨4238,3213,3107,-729,-5188⟩) (.leaf ⟨4232,6072,3067,-556,-4961⟩) (.leaf ⟨4219,3145,3043,-600,-5205⟩)) (.branch (.leaf ⟨4223,3085,3241,-751,-5456⟩) (.leaf ⟨4213,2957,3373,-743,-5731⟩) (.leaf ⟨4206,3019,3177,-619,-5459⟩) (.leaf ⟨4196,2892,3309,-608,-5719⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21220 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4145,5521,911,-79,-4176⟩) (.leaf ⟨4164,5654,1400,-195,-4358⟩) (.leaf ⟨4126,5290,983,7,-4235⟩) (.leaf ⟨4145,5406,1454,-102,-4411⟩)) (.branch (.leaf ⟨4182,5746,1924,-295,-4555⟩) (.leaf ⟨4197,5790,2478,-378,-4766⟩) (.leaf ⟨4161,5483,1956,-195,-4600⟩) (.leaf ⟨4176,5514,2487,-272,-4801⟩)) (.branch (.leaf ⟨4107,5067,1046,90,-4291⟩) (.leaf ⟨4125,5168,1499,-12,-4460⟩) (.leaf ⟨4088,4852,1102,170,-4344⟩) (.leaf ⟨4106,4939,1537,73,-4506⟩)) (.branch (.leaf ⟨4141,5230,1981,-100,-4641⟩) (.leaf ⟨4155,5249,2489,-171,-4833⟩) (.leaf ⟨4121,4988,1999,-9,-4679⟩) (.leaf ⟨4135,4996,2485,-75,-4863⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21221 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4210,5779,3059,-440,-4988⟩) (.leaf ⟨4201,3077,2980,-479,-5220⟩) (.leaf ⟨4189,5494,3043,-329,-5012⟩) (.leaf ⟨4182,3010,2919,-364,-5233⟩)) (.branch (.leaf ⟨4189,2953,3114,-493,-5460⟩) (.leaf ⟨4180,2827,3246,-481,-5706⟩) (.leaf ⟨4171,2886,3052,-375,-5460⟩) (.leaf ⟨4163,2762,3183,-361,-5692⟩)) (.branch (.leaf ⟨4167,5219,3020,-223,-5034⟩) (.leaf ⟨4163,2942,2857,-255,-5244⟩) (.leaf ⟨4146,4956,2991,-123,-5054⟩) (.leaf ⟨4144,2875,2797,-151,-5253⟩)) (.branch (.leaf ⟨4153,2820,2991,-263,-5459⟩) (.leaf ⟨4146,2698,3121,-247,-5678⟩) (.leaf ⟨4134,2755,2930,-157,-5457⟩) (.leaf ⟨4129,2634,3060,-140,-5664⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21222 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4070,4646,1150,246,-4394⟩) (.leaf ⟨4086,4719,1568,155,-4550⟩) (.leaf ⟨4051,4447,1192,320,-4442⟩) (.leaf ⟨4067,4508,1593,234,-4591⟩)) (.branch (.leaf ⟨4101,4756,2011,78,-4715⟩) (.leaf ⟨4114,4753,2475,17,-4890⟩) (.leaf ⟨4081,4534,2017,161,-4749⟩) (.leaf ⟨4093,4522,2461,104,-4916⟩)) (.branch (.leaf ⟨4032,4256,1227,391,-4486⟩) (.leaf ⟨4048,4306,1613,309,-4629⟩) (.leaf ⟨4014,4073,1257,458,-4529⟩) (.leaf ⟨4028,4112,1627,381,-4666⟩)) (.branch (.leaf ⟨4061,4322,2018,241,-4781⟩) (.leaf ⟨4072,4301,2442,187,-4940⟩) (.leaf ⟨4041,4119,2015,317,-4811⟩) (.leaf ⟨4051,4090,2420,266,-4962⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21223 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4124,4705,2958,-28,-5073⟩) (.leaf ⟨4124,2808,2738,-53,-5261⟩) (.leaf ⟨4103,4466,2921,63,-5089⟩) (.leaf ⟨4105,2741,2680,40,-5268⟩)) (.branch (.leaf ⟨4116,2689,2870,-57,-5454⟩) (.leaf ⟨4111,2570,2999,-40,-5649⟩) (.leaf ⟨4098,2624,2811,37,-5451⟩) (.leaf ⟨4094,2506,2939,55,-5635⟩)) (.branch (.leaf ⟨4082,4239,2880,149,-5105⟩) (.leaf ⟨4085,2674,2622,128,-5274⟩) (.leaf ⟨4060,4022,2837,231,-5119⟩) (.leaf ⟨4065,2608,2566,212,-5280⟩)) (.branch (.leaf ⟨4079,2559,2753,126,-5447⟩) (.leaf ⟨4076,2443,2880,144,-5620⟩) (.leaf ⟨4060,2495,2696,211,-5443⟩) (.leaf ⟨4058,2381,2822,228,-5607⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3072,3200⟩⟩ :=
  covered_branch box221100 box221101 box221102 box221103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3941,3527,65,910,-4127⟩) (.leaf ⟨3954,3650,337,802,-4224⟩) (.leaf ⟨3925,3399,128,956,-4181⟩) (.leaf ⟨3938,3511,392,852,-4275⟩)) (.branch (.leaf ⟨3968,3755,631,701,-4331⟩) (.leaf ⟨3982,3838,946,608,-4446⟩) (.leaf ⟨3951,3605,676,755,-4378⟩) (.leaf ⟨3964,3678,979,666,-4489⟩)) (.branch (.leaf ⟨3910,3274,186,1000,-4233⟩) (.leaf ⟨3922,3377,441,901,-4325⟩) (.leaf ⟨3895,3154,239,1043,-4284⟩) (.leaf ⟨3906,3247,485,948,-4372⟩)) (.branch (.leaf ⟨3934,3461,715,808,-4424⟩) (.leaf ⟨3947,3524,1008,722,-4531⟩) (.leaf ⟨3917,3322,750,858,-4468⟩) (.leaf ⟨3929,3377,1032,776,-4570⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3200,3328⟩⟩ :=
  covered_branch box221120 box221121 box221122 box221123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3771,3042,218,1099,-4300⟩) (.leaf ⟨3774,3089,334,1051,-4341⟩) (.leaf ⟨3763,2986,242,1119,-4324⟩) (.leaf ⟨3766,3030,356,1072,-4365⟩)) (.leaf ⟨3890,3121,525,993,-4418⟩) (.branch (.leaf ⟨3754,2930,264,1139,-4348⟩) (.leaf ⟨3758,2973,377,1092,-4388⟩) (.leaf ⟨3746,2876,286,1158,-4371⟩) (.leaf ⟨3749,2916,396,1113,-4410⟩)) (.leaf ⟨3874,2999,561,1036,-4461⟩)) (.branch (.leaf ⟨3900,3187,781,907,-4510⟩) (.leaf ⟨3911,3234,1052,828,-4608⟩) (.leaf ⟨3884,3058,807,954,-4550⟩) (.leaf ⟨3894,3098,1068,878,-4645⟩)) (.branch (.branch (.leaf ⟨3738,2822,307,1177,-4394⟩) (.leaf ⟨3741,2860,415,1132,-4432⟩) (.leaf ⟨3730,2769,326,1196,-4416⟩) (.leaf ⟨3733,2806,433,1152,-4454⟩)) (.leaf ⟨3859,2882,593,1079,-4504⟩) (.branch (.leaf ⟨3722,2717,345,1214,-4438⟩) (.leaf ⟨3724,2752,450,1171,-4476⟩) (.leaf ⟨3714,2666,363,1232,-4460⟩) (.leaf ⟨3716,2699,466,1190,-4497⟩)) (.leaf ⟨3844,2769,621,1119,-4544⟩)) (.branch (.leaf ⟨3867,2934,830,999,-4589⟩) (.leaf ⟨3877,2966,1081,926,-4680⟩) (.leaf ⟨3850,2814,850,1042,-4627⟩) (.leaf ⟨3859,2840,1091,972,-4714⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22130 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.leaf ⟨3697,2502,96,1382,-4381⟩) (.outside) (.outside)) (.branch (.leaf ⟨3700,2543,187,1337,-4413⟩) (.leaf ⟨3703,2581,282,1293,-4447⟩) (.leaf ⟨3693,2497,207,1353,-4435⟩) (.leaf ⟨3696,2533,300,1310,-4468⟩)) (.outside) (.branch (.leaf ⟨3685,2451,225,1369,-4457⟩) (.leaf ⟨3688,2486,317,1327,-4489⟩) (.outside) (.leaf ⟨3681,2440,333,1343,-4510⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3706,2615,380,1250,-4481⟩) (.leaf ⟨3708,2647,482,1209,-4517⟩) (.leaf ⟨3698,2566,396,1268,-4502⟩) (.leaf ⟨3700,2596,496,1227,-4538⟩)) (.leaf ⟨3829,2660,646,1158,-4584⟩) (.branch (.leaf ⟨3690,2517,411,1285,-4523⟩) (.leaf ⟨3692,2545,510,1245,-4558⟩) (.leaf ⟨3683,2469,426,1302,-4543⟩) (.leaf ⟨3684,2496,522,1262,-4577⟩)) (.leaf ⟨3814,2555,668,1196,-4622⟩)) (.branch (.leaf ⟨3834,2698,866,1084,-4663⟩) (.leaf ⟨3842,2719,1098,1016,-4747⟩) (.leaf ⟨3819,2588,880,1124,-4698⟩) (.leaf ⟨3825,2603,1102,1058,-4778⟩)) (.branch (.branch (.leaf ⟨3675,2422,440,1319,-4563⟩) (.leaf ⟨3677,2448,534,1279,-4597⟩) (.leaf ⟨3668,2376,453,1335,-4583⟩) (.leaf ⟨3669,2400,546,1296,-4616⟩)) (.leaf ⟨3800,2454,686,1232,-4659⟩) (.branch (.outside) (.leaf ⟨3661,2353,556,1313,-4635⟩) (.outside) (.outside)) (.leaf ⟨3785,2356,702,1267,-4694⟩)) (.branch (.leaf ⟨3804,2481,891,1162,-4732⟩) (.leaf ⟨3808,2491,1105,1098,-4809⟩) (.leaf ⟨3788,2378,899,1199,-4765⟩) (.leaf ⟨3791,2384,1104,1137,-4839⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22132 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3456,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22133 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3771,2262,716,1300,-4729⟩) (.outside) (.outside)) (.branch (.leaf ⟨3774,2280,905,1234,-4797⟩) (.leaf ⟨3774,2282,1102,1174,-4868⟩) (.leaf ⟨3759,2185,909,1268,-4828⟩) (.leaf ⟨3758,2183,1098,1210,-4896⟩)) (.outside) (.branch (.outside) (.leaf ⟨3744,2089,1093,1244,-4924⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23000 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3995,3896,1282,524,-4569⟩) (.leaf ⟨4009,3926,1637,450,-4701⟩) (.leaf ⟨3977,3727,1302,586,-4608⟩) (.leaf ⟨3990,3749,1642,516,-4733⟩)) (.branch (.leaf ⟨4021,3925,2008,389,-4839⟩) (.leaf ⟨4031,3889,2394,341,-4983⟩) (.leaf ⟨4001,3740,1997,458,-4865⟩) (.leaf ⟨4011,3698,2366,413,-5003⟩)) (.branch (.leaf ⟨3959,3565,1318,646,-4644⟩) (.leaf ⟨3971,3578,1644,579,-4765⟩) (.leaf ⟨3941,3409,1330,703,-4679⟩) (.leaf ⟨3952,3415,1642,640,-4795⟩)) (.branch (.leaf ⟨3982,3563,1984,524,-4891⟩) (.leaf ⟨3991,3516,2335,481,-5022⟩) (.leaf ⟨3962,3394,1967,587,-4915⟩) (.leaf ⟨3971,3342,2302,546,-5039⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23001 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4039,3816,2791,308,-5132⟩) (.leaf ⟨4045,2542,2511,291,-5285⟩) (.leaf ⟨4019,3620,2744,382,-5144⟩) (.leaf ⟨4025,2477,2456,365,-5289⟩)) (.branch (.leaf ⟨4041,2431,2640,290,-5439⟩) (.leaf ⟨4040,2319,2765,307,-5593⟩) (.leaf ⟨4022,2368,2584,365,-5435⟩) (.leaf ⟨4025,2257,2709,382,-5580⟩)) (.branch (.leaf ⟨3999,3434,2695,451,-5156⟩) (.leaf ⟨4005,2412,2403,436,-5293⟩) (.leaf ⟨3978,3257,2644,518,-5167⟩) (.leaf ⟨3984,3136,2990,503,-5297⟩)) (.branch (.leaf ⟨4003,2305,2530,436,-5431⟩) (.leaf ⟨4011,2196,2653,452,-5568⟩) (.leaf ⟨3986,2243,2477,503,-5427⟩) (.leaf ⟨3993,2783,3681,518,-5556⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23002 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3922,3259,1338,758,-4713⟩) (.leaf ⟨3933,3259,1637,697,-4823⟩) (.leaf ⟨3904,3116,1343,811,-4745⟩) (.leaf ⟨3915,3110,1629,752,-4850⟩)) (.branch (.leaf ⟨3943,3233,1947,647,-4938⟩) (.leaf ⟨3951,3176,2267,608,-5056⟩) (.leaf ⟨3924,3079,1926,704,-4960⟩) (.leaf ⟨3932,3019,2230,666,-5073⟩)) (.branch (.leaf ⟨3886,2978,1345,861,-4776⟩) (.leaf ⟨3896,2967,1619,805,-4877⟩) (.leaf ⟨3869,2847,1344,909,-4806⟩) (.leaf ⟨3878,2831,1606,855,-4902⟩)) (.branch (.leaf ⟨3905,2932,1902,758,-4981⟩) (.leaf ⟨3912,2869,2192,722,-5088⟩) (.leaf ⟨3886,2791,1877,810,-5002⟩) (.leaf ⟨3893,2726,2153,775,-5104⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23003 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3958,3089,2592,580,-5178⟩) (.leaf ⟨3963,2967,2921,566,-5300⟩) (.leaf ⟨3938,2929,2540,640,-5188⟩) (.leaf ⟨3943,2807,2852,626,-5304⟩)) (.branch (.leaf ⟨3969,2810,3250,566,-5423⟩) (.leaf ⟨3972,2617,3574,580,-5545⟩) (.leaf ⟨3949,2651,3163,626,-5420⟩) (.leaf ⟨3952,2461,3469,638,-5535⟩)) (.branch (.leaf ⟨3919,2777,2487,696,-5198⟩) (.leaf ⟨3925,2655,2783,683,-5308⟩) (.leaf ⟨3899,2633,2433,750,-5207⟩) (.leaf ⟨3906,2511,2714,736,-5312⟩)) (.branch (.leaf ⟨3929,2501,3077,682,-5417⟩) (.leaf ⟨3932,2314,3367,693,-5525⟩) (.leaf ⟨3910,2359,2993,735,-5415⟩) (.leaf ⟨3913,2175,3266,745,-5517⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3851,2721,1340,955,-4835⟩) (.leaf ⟨3860,2701,1591,903,-4927⟩) (.leaf ⟨3833,2600,1335,999,-4863⟩) (.leaf ⟨3842,2576,1575,948,-4950⟩)) (.branch (.leaf ⟨3868,2658,1850,859,-5021⟩) (.leaf ⟨3874,2590,2113,825,-5119⟩) (.leaf ⟨3849,2530,1822,906,-5041⟩) (.leaf ⟨3856,2461,2073,872,-5133⟩)) (.branch (.leaf ⟨3815,2484,1327,1041,-4890⟩) (.leaf ⟨3824,2457,1557,992,-4973⟩) (.leaf ⟨3798,2373,1318,1082,-4916⟩) (.leaf ⟨3806,2343,1538,1033,-4996⟩)) (.branch (.leaf ⟨3831,2408,1792,951,-5060⟩) (.leaf ⟨3839,2337,2031,918,-5147⟩) (.leaf ⟨3814,2292,1762,993,-5078⟩) (.leaf ⟨3823,2220,1990,961,-5161⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3881,2496,2379,801,-5217⟩) (.leaf ⟨3888,2374,2646,787,-5315⟩) (.leaf ⟨3864,2366,2326,849,-5226⟩) (.leaf ⟨3869,2245,2578,835,-5320⟩)) (.branch (.leaf ⟨3892,2224,2910,785,-5413⟩) (.leaf ⟨3893,2045,3167,794,-5509⟩) (.leaf ⟨3873,2097,2828,832,-5412⟩) (.leaf ⟨3874,1921,3071,839,-5502⟩)) (.branch (.leaf ⟨3847,2243,2272,894,-5236⟩) (.leaf ⟨3852,2123,2512,880,-5324⟩) (.leaf ⟨3829,2125,2218,937,-5245⟩) (.leaf ⟨3834,2007,2446,923,-5329⟩)) (.branch (.leaf ⟨3855,1977,2748,876,-5411⟩) (.leaf ⟨3855,1805,2978,882,-5496⟩) (.leaf ⟨3836,1864,2669,918,-5411⟩) (.leaf ⟨3837,1695,2886,922,-5491⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3781,2267,1307,1120,-4942⟩) (.leaf ⟨3788,2234,1517,1073,-5018⟩) (.leaf ⟨3764,2166,1294,1157,-4967⟩) (.leaf ⟨3773,2130,1495,1111,-5039⟩)) (.branch (.leaf ⟨3798,2182,1731,1033,-5096⟩) (.leaf ⟨3807,2109,1948,1002,-5175⟩) (.leaf ⟨3783,2076,1700,1072,-5114⟩) (.leaf ⟨3791,2003,1906,1040,-5189⟩)) (.branch (.leaf ⟨3748,2043,1256,1192,-4991⟩) (.leaf ⟨3759,2031,1473,1147,-5061⟩) (.leaf ⟨3735,1975,1266,1226,-5015⟩) (.leaf ⟨3745,1936,1449,1181,-5081⟩)) (.branch (.leaf ⟨3768,1976,1668,1108,-5131⟩) (.leaf ⟨3775,1902,1864,1077,-5203⟩) (.leaf ⟨3753,1880,1635,1143,-5149⟩) (.leaf ⟨3760,1806,1822,1112,-5217⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3813,2014,2165,978,-5255⟩) (.leaf ⟨3817,1897,2381,963,-5334⟩) (.leaf ⟨3797,1908,2113,1017,-5264⟩) (.leaf ⟨3800,1793,2317,1001,-5339⟩)) (.branch (.leaf ⟨3819,1756,2592,957,-5411⟩) (.leaf ⟨3818,1592,2797,960,-5486⟩) (.leaf ⟨3801,1655,2517,994,-5412⟩) (.leaf ⟨3800,1495,2710,996,-5483⟩)) (.branch (.leaf ⟨3780,1808,2060,1053,-5274⟩) (.leaf ⟨3783,1694,2254,1037,-5345⟩) (.leaf ⟨3765,1713,2009,1088,-5284⟩) (.leaf ⟨3766,1601,2192,1071,-5351⟩)) (.branch (.leaf ⟨3784,1559,2443,1029,-5414⟩) (.leaf ⟨3783,1403,2626,1029,-5480⟩) (.leaf ⟨3767,1469,2371,1062,-5416⟩) (.leaf ⟨3765,1317,2544,1061,-5479⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3731,1846,1425,1214,-5102⟩) (.outside) (.leaf ⟨3718,1760,1401,1245,-5122⟩)) (.branch (.leaf ⟨3739,1789,1603,1176,-5166⟩) (.leaf ⟨3745,1715,1781,1145,-5231⟩) (.leaf ⟨3725,1702,1570,1207,-5183⟩) (.leaf ⟨3730,1628,1739,1176,-5244⟩)) (.outside) (.branch (.leaf ⟨3711,1619,1537,1237,-5200⟩) (.leaf ⟨3715,1546,1698,1206,-5258⟩) (.outside) (.leaf ⟨3701,1467,1658,1234,-5273⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3749,1623,1958,1121,-5295⟩) (.leaf ⟨3751,1512,2132,1103,-5358⟩) (.leaf ⟨3734,1537,1908,1152,-5305⟩) (.leaf ⟨3735,1429,2073,1134,-5365⟩)) (.branch (.leaf ⟨3750,1383,2301,1093,-5419⟩) (.leaf ⟨3748,1235,2464,1090,-5478⟩) (.leaf ⟨3734,1302,2233,1122,-5423⟩) (.leaf ⟨3731,1158,2386,1118,-5478⟩)) (.branch (.leaf ⟨3718,1456,1858,1181,-5316⟩) (.leaf ⟨3719,1349,2015,1162,-5372⟩) (.leaf ⟨3704,1379,1810,1209,-5327⟩) (.leaf ⟨3704,1274,1958,1189,-5380⟩)) (.branch (.leaf ⟨3718,1226,2166,1150,-5427⟩) (.leaf ⟨3715,1086,2311,1144,-5479⟩) (.leaf ⟨3702,1154,2101,1176,-5432⟩) (.leaf ⟨3699,1018,2238,1168,-5481⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3712,3840⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3689,1305,1762,1235,-5339⟩) (.leaf ⟨3688,1203,1902,1215,-5389⟩) (.outside) (.outside)) (.branch (.leaf ⟨3686,1086,2038,1200,-5437⟩) (.leaf ⟨3683,953,2167,1191,-5483⟩) (.leaf ⟨3671,1021,1976,1223,-5444⟩) (.leaf ⟨3667,893,2098,1213,-5487⟩)) (.outside) (.branch (.outside) (.leaf ⟨3652,836,2031,1233,-5491⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2000 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2048,2304⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20010 box20011 box20012 box20013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2002 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2304,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20030 box20031 box20032 box20033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20100 box20101 box20102 box20103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20110 box20111 box20112 box20113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20120 box20121 box20122 box20123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20130 box20131 box20132 box20133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2020 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2560,2816⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20210 box20211 box20212 box20213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2022 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2816,3072⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2023 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2816,3072⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20300 box20301 box20302 box20303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20310 box20311 box20312 box20313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20320 box20321 box20322 box20323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20330 box20331 box20332 box20333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2100 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2048,2304⟩⟩ :=
  covered_branch box21000 box21001 box21002 box21003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2101 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2048,2304⟩⟩ :=
  covered_branch box21010 box21011 box21012 box21013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2102 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2304,2560⟩⟩ :=
  covered_branch box21020 box21021 box21022 box21023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2103 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2304,2560⟩⟩ :=
  covered_branch box21030 box21031 box21032 box21033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2110 : BoxCovered ⟨⟨-1024,-512⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,-3401,-15604⟩) (.leaf ⟨4459,1925,6335,-778,-17522⟩) (.leaf ⟨4458,2926,6097,-2583,-14471⟩) (.leaf ⟨4451,1754,6230,-85,-16001⟩)) (.branch (.leaf ⟨4440,-640,5329,2815,-18639⟩) (.leaf ⟨4435,-4099,88,0,0⟩) (.leaf ⟨4435,-720,5430,3055,-16818⟩) (.leaf ⟨4432,-4094,104,0,0⟩)) (.branch (.leaf ⟨4449,2760,5932,-1797,-13438⟩) (.leaf ⟨4441,1488,6115,452,-14658⟩) (.leaf ⟨4440,2577,5776,-1139,-12504⟩) (.leaf ⟨4428,1130,6017,864,-13474⟩)) (.branch (.leaf ⟨4430,-893,5478,3194,-15242⟩) (.leaf ⟨4429,-4088,122,6229,-14987⟩) (.leaf ⟨4425,-1137,5505,3258,-13878⟩) (.leaf ⟨4424,-4079,142,5866,-13558⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2111 : BoxCovered ⟨⟨-512,0⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.leaf ⟨4439,-4055,73,0,0⟩) (.leaf ⟨4415,-4024,27,0,0⟩) (.branch (.leaf ⟨4407,-4053,104,0,0⟩) (.leaf ⟨4392,-4026,79,0,0⟩) (.leaf ⟨4401,-4041,120,0,0⟩) (.leaf ⟨4384,-4011,90,0,0⟩)) (.leaf ⟨4403,-3994,35,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2112 : BoxCovered ⟨⟨-1024,-512⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4428,2336,5649,-602,-11665⟩) (.leaf ⟨4413,701,5963,1177,-12431⟩) (.leaf ⟨4413,1970,5604,-166,-10913⟩) (.leaf ⟨4395,236,5974,1410,-11515⟩)) (.branch (.leaf ⟨4419,-1429,5540,3265,-12697⟩) (.leaf ⟨4420,-4069,165,5509,-12336⟩) (.leaf ⟨4414,-1751,5605,3232,-11674⟩) (.leaf ⟨4414,-4057,190,5164,-11291⟩)) (.branch (.leaf ⟨4396,1480,5694,186,-10241⟩) (.leaf ⟨4383,-233,6063,1581,-10710⟩) (.leaf ⟨4378,961,5929,470,-9642⟩) (.leaf ⟨4379,-687,6244,1703,-10003⟩)) (.branch (.leaf ⟨4408,-2091,5717,3170,-10787⟩) (.leaf ⟨4407,-4041,218,4835,-10396⟩) (.leaf ⟨4403,-2443,5893,3087,-10019⟩) (.leaf ⟨4400,-4022,249,4523,-9629⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113 : BoxCovered ⟨⟨-512,0⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4394,-4026,138,0,0⟩) (.leaf ⟨4375,-3994,103,0,0⟩) (.leaf ⟨4386,-4009,158,0,0⟩) (.leaf ⟨4365,-3974,118,0,0⟩)) (.leaf ⟨4387,-3976,51,0,0⟩) (.branch (.leaf ⟨4376,-3989,179,6427,-9500⟩) (.leaf ⟨4354,-3951,133,0,0⟩) (.leaf ⟨4366,-3966,203,5882,-8807⟩) (.leaf ⟨4341,-3924,150,0,0⟩)) (.leaf ⟨4366,-3903,58,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2120 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2560,2816⟩⟩ :=
  covered_branch box21200 box21201 box21202 box21203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2121 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4293,3221,3896,-1722,-6167⟩) (.leaf ⟨4284,3088,4028,-1655,-6576⟩) (.leaf ⟨4279,3155,3830,-1526,-6145⟩) (.leaf ⟨4271,3022,3961,-1455,-6529⟩)) (.branch (.leaf ⟨4279,2953,4160,-1535,-6989⟩) (.leaf ⟨4276,2816,4291,-1360,-7399⟩) (.leaf ⟨4266,2887,4092,-1335,-6916⟩) (.leaf ⟨4264,2751,4222,-1164,-7298⟩)) (.branch (.leaf ⟨4265,3089,3764,-1341,-6120⟩) (.leaf ⟨4258,2956,3894,-1268,-6482⟩) (.leaf ⟨4250,3023,3698,-1166,-6095⟩) (.leaf ⟨4244,2891,3828,-1092,-6434⟩)) (.branch (.leaf ⟨4254,2822,4024,-1149,-6843⟩) (.leaf ⟨4252,2686,4153,-981,-7200⟩) (.leaf ⟨4240,2758,3957,-975,-6773⟩) (.leaf ⟨4240,2622,4085,-811,-7105⟩))) (.branch (.leaf ⟨4370,2573,4451,-895,-7920⟩) (.leaf ⟨4375,2282,4707,-207,-8596⟩) (.leaf ⟨4353,2445,4310,-555,-7645⟩) (.leaf ⟨4360,2157,4559,70,-8217⟩)) (.branch (.branch (.leaf ⟨4235,2958,3632,-1003,-6068⟩) (.leaf ⟨4230,2827,3762,-928,-6386⟩) (.leaf ⟨4221,2893,3567,-848,-6040⟩) (.leaf ⟨4216,2763,3696,-774,-6339⟩)) (.branch (.leaf ⟨4227,2694,3890,-812,-6703⟩) (.leaf ⟨4228,2559,4017,-653,-7014⟩) (.leaf ⟨4213,2630,3823,-660,-6636⟩) (.leaf ⟨4217,2496,3949,-506,-6925⟩)) (.branch (.leaf ⟨4205,2829,3502,-703,-6011⟩) (.leaf ⟨4201,2699,3630,-629,-6292⟩) (.leaf ⟨4190,2765,3438,-567,-5983⟩) (.leaf ⟨4186,2636,3565,-493,-6247⟩)) (.branch (.leaf ⟨4199,2567,3757,-518,-6570⟩) (.leaf ⟨4205,2434,3881,-369,-6839⟩) (.leaf ⟨4186,2505,3691,-385,-6506⟩) (.leaf ⟨4192,2372,3814,-242,-6757⟩))) (.branch (.leaf ⟨4337,2321,4169,-265,-7392⟩) (.leaf ⟨4345,2036,4412,301,-7875⟩) (.leaf ⟨4319,2199,4030,-17,-7162⟩) (.leaf ⟨4330,1917,4268,493,-7569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2122 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2816,3072⟩⟩ :=
  covered_branch box21220 box21221 box21222 box21223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2123 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4174,2701,3374,-439,-5954⟩) (.leaf ⟨4171,2573,3501,-366,-6202⟩) (.leaf ⟨4158,2637,3311,-318,-5926⟩) (.leaf ⟨4156,2510,3437,-247,-6158⟩)) (.leaf ⟨4295,2347,3654,-139,-6529⟩) (.branch (.leaf ⟨4142,2574,3248,-205,-5898⟩) (.leaf ⟨4141,2448,3373,-136,-6116⟩) (.leaf ⟨4125,2511,3186,-99,-5870⟩) (.leaf ⟨4127,2387,3310,-32,-6075⟩)) (.leaf ⟨4275,2226,3523,71,-6400⟩)) (.branch (.leaf ⟨4302,2080,3893,194,-6953⟩) (.leaf ⟨4314,1802,4125,652,-7295⟩) (.leaf ⟨4284,1963,3758,374,-6764⟩) (.leaf ⟨4299,1690,3984,784,-7052⟩)) (.branch (.branch (.leaf ⟨4109,2449,3125,1,-5844⟩) (.leaf ⟨4113,2326,3248,66,-6035⟩) (.leaf ⟨4092,2387,3064,95,-5818⟩) (.leaf ⟨4100,2265,3186,158,-5997⟩)) (.branch (.leaf ⟨4122,2201,3368,156,-6221⟩) (.leaf ⟨4131,2073,3486,271,-6397⟩) (.leaf ⟨4109,2141,3305,244,-6170⟩) (.leaf ⟨4119,2015,3422,353,-6334⟩)) (.branch (.leaf ⟨4078,2325,3004,183,-5793⟩) (.leaf ⟨4086,2205,3125,243,-5961⟩) (.leaf ⟨4063,2264,2945,266,-5768⟩) (.leaf ⟨4072,2146,3065,323,-5926⟩)) (.branch (.leaf ⟨4096,2083,3243,325,-6123⟩) (.leaf ⟨4105,2405,5962,430,-6275⟩) (.leaf ⟨4083,2025,3182,401,-6077⟩) (.leaf ⟨4082,2220,5742,500,-6219⟩))) (.branch (.leaf ⟨4266,1849,3625,527,-6595⟩) (.leaf ⟨4281,676,7527,892,-6835⟩) (.leaf ⟨4248,1738,3495,657,-6443⟩) (.leaf ⟨4229,444,6905,980,-6644⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2130 : BoxCovered ⟨⟨-1024,-512⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4360,483,6317,698,-9109⟩) (.leaf ⟨4378,-1118,6539,1785,-9383⟩) (.leaf ⟨4348,79,6891,879,-8636⟩) (.leaf ⟨4379,-1521,6980,1837,-8840⟩)) (.branch (.leaf ⟨4398,-2805,6154,2992,-9353⟩) (.leaf ⟨4391,-4000,282,4230,-8970⟩) (.leaf ⟨4395,-3174,6526,2888,-8775⟩) (.leaf ⟨4382,-3973,317,3956,-8405⟩)) (.branch (.leaf ⟨4352,-221,7675,1022,-8216⟩) (.leaf ⟨4382,-1879,7596,1865,-8364⟩) (.leaf ⟨4348,1624,4497,1134,-7845⟩) (.leaf ⟨4373,1318,4719,1874,-7948⟩)) (.branch (.leaf ⟨4395,-3544,7037,2780,-8275⟩) (.leaf ⟨4371,-3942,355,3700,-7921⟩) (.leaf ⟨4397,-3877,7648,2670,-7842⟩) (.leaf ⟨4359,-3906,396,3464,-7505⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131 : BoxCovered ⟨⟨-512,0⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4354,-3939,228,5391,-8219⟩) (.leaf ⟨4327,-3895,168,0,0⟩) (.leaf ⟨4341,-3909,255,4947,-7718⟩) (.leaf ⟨4312,-3861,187,0,0⟩)) (.leaf ⟨4340,-3839,72,0,0⟩) (.branch (.leaf ⟨4327,-3873,284,4547,-7293⟩) (.leaf ⟨4295,-3823,207,0,0⟩) (.leaf ⟨4311,-3834,314,4186,-6932⟩) (.leaf ⟨4277,-3781,228,0,0⟩)) (.leaf ⟨4309,-3759,88,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2132 : BoxCovered ⟨⟨-1024,-512⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4335,1513,4349,1220,-7518⟩) (.leaf ⟨4362,1211,4564,1870,-7585⟩) (.leaf ⟨4321,1404,4202,1285,-7230⟩) (.leaf ⟨4350,1107,4411,1854,-7268⟩)) (.branch (.leaf ⟨4394,-4085,8108,2561,-7467⟩) (.leaf ⟨4346,-3864,438,3244,-7148⟩) (.leaf ⟨4373,-4092,8073,2454,-7143⟩) (.leaf ⟨4331,-3817,482,3041,-6843⟩)) (.branch (.leaf ⟨4283,-763,7891,1334,-6976⟩) (.leaf ⟨4317,-2333,7926,1831,-6992⟩) (.leaf ⟨4243,-862,7207,1369,-6754⟩) (.leaf ⟨4275,-2278,7223,1801,-6753⟩)) (.branch (.leaf ⟨4336,-3944,7578,2350,-6864⟩) (.leaf ⟨4315,-3763,528,2854,-6582⟩) (.leaf ⟨4290,-3733,6911,2250,-6623⟩) (.leaf ⟨4289,-5137,6250,2681,-6359⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2133 : BoxCovered ⟨⟨-512,0⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4294,-3789,346,3861,-6626⟩) (.leaf ⟨4257,-3735,250,4352,-5918⟩) (.leaf ⟨4276,-3739,379,3566,-6366⟩) (.leaf ⟨4235,-3683,272,3979,-5730⟩)) (.leaf ⟨4272,-3663,105,4513,-4571⟩) (.branch (.leaf ⟨4256,-3683,412,3299,-6147⟩) (.leaf ⟨4212,-3627,295,3645,-5575⟩) (.leaf ⟨4235,-3622,446,3058,-5962⟩) (.leaf ⟨4188,-3566,318,3345,-5447⟩)) (.leaf ⟨4229,-3549,123,3712,-4515⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2210 : BoxCovered ⟨⟨-3072,-2560⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨3863,2433,-1209,1730,-3686⟩) (.outside) (.leaf ⟨3854,2404,-1165,1739,-3718⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3863,2524,-1150,1667,-3705⟩) (.leaf ⟨3862,2615,-1085,1603,-3725⟩) (.leaf ⟨3854,2493,-1105,1676,-3736⟩) (.leaf ⟨3853,2581,-1040,1614,-3757⟩)) (.branch (.leaf ⟨3861,2705,-1015,1539,-3747⟩) (.leaf ⟨3860,2795,-940,1476,-3772⟩) (.leaf ⟨3852,2669,-970,1551,-3779⟩) (.leaf ⟨3851,2756,-896,1489,-3803⟩)) (.branch (.leaf ⟨3845,2462,-1061,1686,-3767⟩) (.leaf ⟨3844,2548,-997,1624,-3788⟩) (.outside) (.leaf ⟨3834,2514,-954,1635,-3818⟩)) (.branch (.leaf ⟨3842,2633,-927,1563,-3810⟩) (.leaf ⟨3841,2717,-853,1501,-3834⟩) (.leaf ⟨3833,2597,-885,1574,-3840⟩) (.leaf ⟨3831,2679,-812,1514,-3864⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3825,2481,-913,1646,-3848⟩) (.outside) (.outside)) (.branch (.leaf ⟨3824,2562,-845,1586,-3870⟩) (.leaf ⟨3822,2641,-772,1526,-3894⟩) (.leaf ⟨3814,2526,-805,1597,-3900⟩) (.leaf ⟨3812,2603,-733,1539,-3924⟩)) (.outside) (.branch (.leaf ⟨3805,2491,-767,1609,-3929⟩) (.leaf ⟨3803,2566,-695,1551,-3953⟩) (.outside) (.leaf ⟨3794,2529,-658,1563,-3981⟩)))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2211 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3072,3328⟩⟩ :=
  covered_branch box22110 box22111 box22112 box22113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2212 : BoxCovered ⟨⟨-3072,-2560⟩,⟨3328,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2213 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3328,3584⟩⟩ :=
  covered_branch box22130 box22131 box22132 box22133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2300 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3072,3328⟩⟩ :=
  covered_branch box23000 box23001 box23002 box23003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2301 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4049,2204,2887,343,-5745⟩) (.leaf ⟨4059,2087,3005,398,-5893⟩) (.leaf ⟨4035,2144,2829,416,-5723⟩) (.leaf ⟨4039,2606,4647,468,-5862⟩)) (.branch (.leaf ⟨4061,2444,5179,472,-6034⟩) (.leaf ⟨4058,2046,5528,566,-6166⟩) (.leaf ⟨4038,2269,4996,538,-5993⟩) (.leaf ⟨4035,1885,5321,627,-6116⟩)) (.branch (.leaf ⟨4017,2717,4147,484,-5702⟩) (.leaf ⟨4017,2433,4492,534,-5832⟩) (.leaf ⟨3995,2546,4017,549,-5682⟩) (.leaf ⟨3995,2270,4341,595,-5804⟩)) (.branch (.leaf ⟨4015,2105,4819,600,-5955⟩) (.leaf ⟨4012,1735,5122,683,-6069⟩) (.leaf ⟨3993,1952,4647,657,-5919⟩) (.leaf ⟨3989,1595,4930,736,-6025⟩))) (.branch (.leaf ⟨4222,1292,5871,767,-6308⟩) (.leaf ⟨4177,249,6322,1052,-6476⟩) (.leaf ⟨4171,1043,5409,860,-6190⟩) (.leaf ⟨4126,88,5789,1110,-6328⟩)) (.branch (.branch (.leaf ⟨3974,2386,3891,609,-5664⟩) (.leaf ⟨3974,2117,4195,652,-5777⟩) (.leaf ⟨3953,2235,3767,665,-5646⟩) (.leaf ⟨3952,1974,4053,706,-5753⟩)) (.branch (.leaf ⟨3971,1809,4481,711,-5885⟩) (.leaf ⟨3967,1465,4745,784,-5983⟩) (.leaf ⟨3949,1676,4321,761,-5853⟩) (.leaf ⟨3945,1343,4567,829,-5944⟩)) (.branch (.leaf ⟨3933,2094,3647,718,-5630⟩) (.leaf ⟨3931,1839,3915,756,-5730⟩) (.leaf ⟨3913,1960,3530,768,-5615⟩) (.leaf ⟨3910,1713,3781,803,-5708⟩)) (.branch (.leaf ⟨3928,1551,4166,807,-5823⟩) (.leaf ⟨3923,1231,4395,871,-5908⟩) (.leaf ⟨3907,1435,4016,850,-5795⟩) (.leaf ⟨3902,1126,4230,909,-5874⟩))) (.branch (.leaf ⟨4122,830,4985,939,-6085⟩) (.leaf ⟨4080,-43,5302,1157,-6200⟩) (.leaf ⟨4075,649,4595,1005,-5994⟩) (.leaf ⟨4045,-149,4859,1194,-6088⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2302 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23020 box23021 box23022 box23023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2303 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3893,1835,3416,814,-5601⟩) (.leaf ⟨3890,1596,3652,846,-5688⟩) (.leaf ⟨3873,1717,3306,858,-5588⟩) (.leaf ⟨3870,1485,3527,887,-5670⟩)) (.branch (.leaf ⟨3887,1326,3872,890,-5769⟩) (.leaf ⟨3881,1029,4071,945,-5843⟩) (.leaf ⟨3866,1225,3732,927,-5746⟩) (.leaf ⟨3861,938,3918,978,-5814⟩)) (.branch (.leaf ⟨3854,1606,3198,899,-5577⟩) (.leaf ⟨3851,1381,3406,925,-5654⟩) (.leaf ⟨3835,1502,3094,937,-5567⟩) (.leaf ⟨3831,1284,3289,961,-5638⟩)) (.branch (.leaf ⟨3846,1130,3598,962,-5724⟩) (.leaf ⟨3840,854,3771,1009,-5787⟩) (.leaf ⟨3826,1042,3468,994,-5704⟩) (.leaf ⟨3821,776,3630,1037,-5762⟩))) (.branch (.leaf ⟨4029,495,4237,1060,-5916⟩) (.leaf ⟨4010,-235,4456,1222,-5992⟩) (.leaf ⟨3984,365,3908,1107,-5849⟩) (.leaf ⟨3977,-303,4089,1244,-5910⟩)) (.branch (.branch (.leaf ⟨3816,1404,2992,973,-5558⟩) (.leaf ⟨3812,1193,3175,994,-5625⟩) (.leaf ⟨3798,1312,2894,1006,-5550⟩) (.leaf ⟨3794,1108,3066,1025,-5612⟩)) (.branch (.leaf ⟨3807,959,3344,1024,-5686⟩) (.leaf ⟨3801,703,3494,1063,-5740⟩) (.leaf ⟨3788,882,3223,1052,-5669⟩) (.leaf ⟨3782,635,3363,1087,-5719⟩)) (.branch (.leaf ⟨3780,1226,2799,1038,-5543⟩) (.leaf ⟨3775,1028,2960,1054,-5602⟩) (.leaf ⟨3762,1145,2706,1067,-5538⟩) (.leaf ⟨3757,953,2858,1081,-5592⟩)) (.branch (.leaf ⟨3770,810,3107,1078,-5655⟩) (.leaf ⟨3763,573,3237,1109,-5701⟩) (.leaf ⟨3752,743,2995,1102,-5641⟩) (.leaf ⟨3744,515,3116,1130,-5684⟩))) (.branch (.leaf ⟨3941,255,3605,1145,-5792⟩) (.leaf ⟨3944,-356,3755,1261,-5841⟩) (.leaf ⟨3899,162,3328,1177,-5745⟩) (.leaf ⟨3913,-397,3450,1272,-5784⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2310 : BoxCovered ⟨⟨-1024,-512⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4202,-934,6563,1392,-6561⟩) (.leaf ⟨4232,-2208,6549,1768,-6545⟩) (.leaf ⟨4161,-984,5976,1406,-6392⟩) (.leaf ⟨4188,-2129,5936,1731,-6366⟩)) (.branch (.leaf ⟨4245,-3510,6248,2154,-6417⟩) (.leaf ⟨4240,-4765,5645,2522,-6170⟩) (.leaf ⟨4199,-3292,5642,2062,-6240⟩) (.leaf ⟨4193,-4409,5083,2375,-6010⟩)) (.branch (.leaf ⟨4121,-1014,5446,1414,-6246⟩) (.leaf ⟨4146,-2045,5384,1693,-6212⟩) (.leaf ⟨4082,-1030,4966,1415,-6120⟩) (.leaf ⟨4105,-1958,4889,1654,-6080⟩)) (.branch (.leaf ⟨4155,-3086,5098,1976,-6089⟩) (.leaf ⟨4147,-4080,4580,2240,-5875⟩) (.leaf ⟨4111,-2890,4613,1894,-5962⟩) (.leaf ⟨4102,-3777,4131,2115,-5762⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2311 : BoxCovered ⟨⟨-512,0⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4212,-3555,480,2839,-5808⟩) (.leaf ⟨4162,-3499,341,3076,-5343⟩) (.leaf ⟨4172,-5413,4273,2641,-5679⟩) (.leaf ⟨4135,-3428,364,2834,-5259⟩)) (.leaf ⟨4180,-3418,140,3077,-4503⟩) (.branch (.leaf ⟨4125,-4969,3838,2461,-5573⟩) (.leaf ⟨4094,-5696,2900,2616,-5193⟩) (.leaf ⟨4080,-4566,3454,2297,-5486⟩) (.leaf ⟨4048,-5209,2604,2420,-5142⟩)) (.leaf ⟨4127,-3269,157,2569,-4524⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2312 : BoxCovered ⟨⟨-1024,-512⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4045,-1034,4533,1411,-6013⟩) (.leaf ⟨4065,-1871,4445,1615,-5969⟩) (.leaf ⟨4009,-1028,4141,1404,-5921⟩) (.leaf ⟨4027,-1783,4045,1575,-5874⟩)) (.branch (.leaf ⟨4069,-2706,4179,1817,-5854⟩) (.leaf ⟨4058,-3497,3732,2000,-5669⟩) (.leaf ⟨4028,-2533,3790,1744,-5765⟩) (.leaf ⟨4016,-3240,3375,1895,-5593⟩)) (.branch (.leaf ⟨3974,-1015,3786,1395,-5845⟩) (.leaf ⟨3989,-1697,3684,1537,-5796⟩) (.leaf ⟨3941,-996,3464,1383,-5781⟩) (.leaf ⟨3953,-1612,3360,1499,-5731⟩)) (.branch (.leaf ⟨3989,-2371,3442,1676,-5692⟩) (.leaf ⟨3977,-3004,3057,1797,-5532⟩) (.leaf ⟨3951,-2219,3129,1612,-5632⟩) (.leaf ⟨3939,-2786,2773,1708,-5484⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2313 : BoxCovered ⟨⟨-512,0⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4036,-4199,3112,2148,-5416⟩) (.leaf ⟨4004,-4770,2343,2243,-5105⟩) (.leaf ⟨3994,-3866,2809,2012,-5362⟩) (.leaf ⟨3962,-4373,2111,2082,-5079⟩)) (.leaf ⟨4069,-3104,171,2161,-4570⟩) (.branch (.leaf ⟨3954,-3562,2539,1889,-5320⟩) (.leaf ⟨3921,-4013,1905,1937,-5063⟩) (.leaf ⟨3915,-3285,2298,1776,-5289⟩) (.leaf ⟨3881,-3688,1722,1805,-5055⟩)) (.leaf ⟨4007,-2925,183,1829,-4633⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23200 box23201 box23202 box23203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3745,1068,2617,1095,-5533⟩) (.leaf ⟨3740,883,2759,1106,-5584⟩) (.leaf ⟨3727,997,2530,1120,-5530⟩) (.leaf ⟨3722,818,2664,1129,-5577⟩)) (.branch (.leaf ⟨3734,680,2888,1124,-5630⟩) (.leaf ⟨3726,461,3000,1149,-5670⟩) (.leaf ⟨3716,622,2784,1145,-5620⟩) (.leaf ⟨3709,411,2889,1166,-5657⟩)) (.branch (.leaf ⟨3711,929,2447,1145,-5527⟩) (.leaf ⟨3705,756,2572,1151,-5572⟩) (.leaf ⟨3694,866,2365,1167,-5526⟩) (.leaf ⟨3689,699,2483,1172,-5568⟩)) (.branch (.leaf ⟨3699,567,2684,1164,-5612⟩) (.leaf ⟨3691,364,2781,1182,-5646⟩) (.leaf ⟨3682,517,2587,1181,-5605⟩) (.leaf ⟨3673,321,2678,1197,-5638⟩))) (.branch (.leaf ⟨3859,84,3073,1203,-5707⟩) (.leaf ⟨3882,-427,3171,1280,-5737⟩) (.leaf ⟨3820,19,2839,1224,-5678⟩) (.leaf ⟨3852,-449,2918,1284,-5701⟩)) (.branch (.branch (.leaf ⟨3678,806,2287,1188,-5526⟩) (.leaf ⟨3672,645,2397,1190,-5565⟩) (.leaf ⟨3662,750,2211,1208,-5527⟩) (.leaf ⟨3656,594,2314,1208,-5563⟩)) (.branch (.leaf ⟨3665,469,2495,1198,-5600⟩) (.leaf ⟨3657,281,2579,1210,-5632⟩) (.leaf ⟨3649,425,2406,1213,-5598⟩) (.leaf ⟨3640,244,2484,1222,-5630⟩)) (.branch (.leaf ⟨3646,698,2137,1226,-5528⟩) (.leaf ⟨3640,547,2234,1224,-5564⟩) (.leaf ⟨3631,648,2066,1244,-5531⟩) (.leaf ⟨3624,503,2157,1238,-5571⟩)) (.branch (.leaf ⟨3633,384,2320,1226,-5599⟩) (.leaf ⟨3623,210,2392,1233,-5632⟩) (.leaf ⟨3617,346,2237,1238,-5605⟩) (.leaf ⟨3607,178,2304,1243,-5641⟩))) (.branch (.leaf ⟨3789,-35,2624,1241,-5658⟩) (.leaf ⟨3824,-464,2686,1287,-5675⟩) (.leaf ⟨3764,-80,2426,1255,-5648⟩) (.leaf ⟨3796,-473,2474,1287,-5660⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2322 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3840,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2323 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.branch (.outside) (.leaf ⟨3609,461,2083,1253,-5571⟩) (.outside) (.outside)) (.branch (.leaf ⟨3601,310,2157,1250,-5614⟩) (.leaf ⟨3592,149,2220,1252,-5659⟩) (.outside) (.leaf ⟨3576,122,2139,1261,-5676⟩)) (.outside) (.outside)) (.branch (.leaf ⟨3739,-117,2245,1266,-5653⟩) (.leaf ⟨3770,-477,2281,1287,-5659⟩) (.leaf ⟨3716,-147,2078,1275,-5658⟩) (.leaf ⟨3746,-477,2104,1285,-5673⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2330 : BoxCovered ⟨⟨-1024,-512⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3908,-972,3173,1369,-5729⟩) (.leaf ⟨3919,-1530,3067,1463,-5679⟩) (.leaf ⟨3876,-945,2908,1355,-5689⟩) (.leaf ⟨3885,-1450,2802,1428,-5638⟩)) (.branch (.leaf ⟨3915,-2076,2848,1552,-5585⟩) (.leaf ⟨3902,-2586,2518,1625,-5447⟩) (.leaf ⟨3882,-1943,2596,1496,-5549⟩) (.leaf ⟨3866,-2402,2289,1549,-5421⟩)) (.branch (.leaf ⟨3846,-916,2668,1340,-5659⟩) (.leaf ⟨3854,-1374,2563,1395,-5608⟩) (.leaf ⟨3817,-885,2450,1326,-5641⟩) (.leaf ⟨3824,-1300,2346,1364,-5589⟩)) (.branch (.leaf ⟨3850,-1819,2368,1443,-5523⟩) (.leaf ⟨3832,-2231,2084,1479,-5404⟩) (.leaf ⟨3819,-1703,2163,1395,-5506⟩) (.leaf ⟨3800,-2075,1899,1414,-5395⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2331 : BoxCovered ⟨⟨-512,0⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3877,-3033,2083,1673,-5269⟩) (.leaf ⟨3843,-3392,1558,1685,-5056⟩) (.leaf ⟨3841,-2802,1891,1579,-5257⟩) (.leaf ⟨3806,-3123,1413,1577,-5063⟩)) (.leaf ⟨3944,-2736,192,1559,-4709⟩) (.branch (.leaf ⟨3806,-2591,1718,1492,-5253⟩) (.leaf ⟨3771,-2879,1282,1478,-5076⟩) (.leaf ⟨3772,-2398,1563,1414,-5256⟩) (.leaf ⟨3736,-2656,1165,1387,-5094⟩)) (.leaf ⟨3877,-3016,508,1337,-4796⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2332 : BoxCovered ⟨⟨-1024,-512⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3790,-853,2251,1312,-5636⟩) (.leaf ⟨3796,-1230,2150,1335,-5581⟩) (.leaf ⟨3764,-820,2070,1300,-5650⟩) (.leaf ⟨3769,-1164,1972,1310,-5588⟩)) (.branch (.leaf ⟨3789,-1595,1977,1350,-5497⟩) (.leaf ⟨3769,-1930,1733,1354,-5393⟩) (.leaf ⟨3760,-1494,1809,1310,-5500⟩) (.leaf ⟨3740,-1797,1583,1298,-5397⟩)) (.branch (.leaf ⟨3739,-788,1905,1284,-5659⟩) (.leaf ⟨3742,-1100,1811,1287,-5610⟩) (.outside) (.outside)) (.branch (.leaf ⟨3732,-1399,1657,1278,-5521⟩) (.leaf ⟨3711,-1674,1448,1248,-5407⟩) (.leaf ⟨3706,-1312,1520,1235,-5530⟩) (.leaf ⟨3684,-1560,1325,1201,-5428⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2333 : BoxCovered ⟨⟨-512,0⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3739,-2221,1424,1341,-5265⟩) (.leaf ⟨3703,-2453,1060,1305,-5117⟩) (.leaf ⟨3709,-2059,1299,1275,-5280⟩) (.leaf ⟨3671,-2268,966,1230,-5144⟩)) (.leaf ⟨3811,-2561,419,1154,-4890⟩) (.branch (.leaf ⟨3680,-1910,1186,1214,-5299⟩) (.leaf ⟨3641,-2099,881,1161,-5174⟩) (.leaf ⟨3652,-1774,1085,1158,-5322⟩) (.leaf ⟨3613,-1944,805,1098,-5208⟩)) (.leaf ⟨3749,-2183,348,1002,-4991⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2000 box2001 box2002 box2003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2010 box2011 box2012 box2013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2020 box2021 box2022 box2023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2030 box2031 box2032 box2033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2100 box2101 box2102 box2103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211 : BoxCovered ⟨⟨-1024,0⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2110 box2111 box2112 box2113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2120 box2121 box2122 box2123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213 : BoxCovered ⟨⟨-1024,0⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2130 box2131 box2132 box2133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box220 : BoxCovered ⟨⟨-4096,-3072⟩,⟨3072,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2210 box2211 box2212 box2213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box222 : BoxCovered ⟨⟨-4096,-3072⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box223 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box230 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2300 box2301 box2302 box2303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box231 : BoxCovered ⟨⟨-1024,0⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2310 box2311 box2312 box2313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box232 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2320 box2321 box2322 box2323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box233 : BoxCovered ⟨⟨-1024,0⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2330 box2331 box2332 box2333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20 : BoxCovered ⟨⟨-4096,-2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box200 box201 box202 box203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21 : BoxCovered ⟨⟨-2048,0⟩,⟨2048,3072⟩⟩ :=
  covered_branch box210 box211 box212 box213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22 : BoxCovered ⟨⟨-4096,-2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box220 box221 box222 box223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23 : BoxCovered ⟨⟨-2048,0⟩,⟨3072,4096⟩⟩ :=
  covered_branch box230 box231 box232 box233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2 : BoxCovered ⟨⟨-4096,0⟩,⟨2048,4096⟩⟩ :=
  covered_branch box20 box21 box22 box23

end EHP.Certificates.SepticCriticalPairs.Full
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.Full.caps j := by unfold EHP.Certificates.SepticCriticalPairs.Full.caps; split <;> norm_num
  have inside : (⟨⟨-4096,0⟩,⟨2048,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.Full.box2
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.Full.caps, Finset.sum_range_succ] at h ⊢
  exact h

