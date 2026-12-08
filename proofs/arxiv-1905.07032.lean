import OMAStatements.S_arxiv_1905_07032

open MeasureTheory Set Polynomial Filter
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
noncomputable section

namespace D7Arc190507032
open OMA.S_arxiv_1905_07032

def PC {R : Type*} [CommRing R] (a b x y : R) : R :=
  (a-b)*x*y + (a+b)*x - (a+b)*y - (a-b)
def PS {R : Type*} [CommRing R] (a b x y : R) : R :=
  -(a-b)*x*y + (a+b)*x - (a+b)*y + (a-b)
def cp (a b : ℕ) : ℚ[X] := PC (C (a : ℚ)) (C (b : ℚ)) (X^a) (X^b)
def sp (a b : ℕ) : ℚ[X] := PS (C (a : ℚ)) (C (b : ℚ)) (X^a) (X^b)
def dp (a b c d : ℕ) : ℚ[X] :=
  cp a b * cp c d * sp a d * sp c b - cp a d * cp c b * sp a b * sp c d

set_option maxRecDepth 2048 in
lemma dp_expand (a b c d : ℕ) : dp a b c d =
    C ((-4) * (d : ℚ) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((b : ℚ) + ((-1) * (c : ℚ)))) * X ^ (a * 2 + b * 2 + c * 2 + d) +
    C (4 * (c : ℚ) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((b : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a * 2 + b * 2 + c + d * 2) +
    C ((-4) * (c : ℚ) * ((a : ℚ) + (d : ℚ)) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((b : ℚ) + (d : ℚ))) * X ^ (a * 2 + b * 2 + c) +
    C (4 * (d : ℚ) * ((a : ℚ) + (c : ℚ)) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((b : ℚ) + (c : ℚ))) * X ^ (a * 2 + b * 2 + d) +
    C ((-4) * (b : ℚ) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a * 2 + b + c * 2 + d * 2) +
    C (4 * (b : ℚ) * ((a : ℚ) + (d : ℚ)) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (a * 2 + b + c * 2) +
    C ((-4) * (b : ℚ) * ((a : ℚ) + (c : ℚ)) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (a * 2 + b + d * 2) +
    C (4 * (b : ℚ) * ((a : ℚ) + (c : ℚ)) * ((a : ℚ) + (d : ℚ)) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a * 2 + b) +
    C ((-4) * (d : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((b : ℚ) + (c : ℚ))) * X ^ (a * 2 + c * 2 + d) +
    C (4 * (c : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((b : ℚ) + (d : ℚ))) * X ^ (a * 2 + c + d * 2) +
    C ((-4) * (c : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + (d : ℚ)) * ((b : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a * 2 + c) +
    C (4 * (d : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + (c : ℚ)) * ((b : ℚ) + ((-1) * (c : ℚ)))) * X ^ (a * 2 + d) +
    C (4 * (a : ℚ) * ((b : ℚ) + ((-1) * (c : ℚ))) * ((b : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a + b * 2 + c * 2 + d * 2) +
    C ((-4) * (a : ℚ) * ((b : ℚ) + (d : ℚ)) * ((b : ℚ) + ((-1) * (c : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (a + b * 2 + c * 2) +
    C (4 * (a : ℚ) * ((b : ℚ) + (c : ℚ)) * ((b : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (a + b * 2 + d * 2) +
    C ((-4) * (a : ℚ) * ((b : ℚ) + (c : ℚ)) * ((b : ℚ) + (d : ℚ)) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a + b * 2) +
    C ((-4) * (a : ℚ) * ((b : ℚ) + (c : ℚ)) * ((b : ℚ) + (d : ℚ)) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a + c * 2 + d * 2) +
    C (4 * (a : ℚ) * ((b : ℚ) + (c : ℚ)) * ((b : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (a + c * 2) +
    C ((-4) * (a : ℚ) * ((b : ℚ) + (d : ℚ)) * ((b : ℚ) + ((-1) * (c : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (a + d * 2) +
    C (4 * (a : ℚ) * ((b : ℚ) + ((-1) * (c : ℚ))) * ((b : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (a) +
    C (4 * (d : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + (c : ℚ)) * ((b : ℚ) + ((-1) * (c : ℚ)))) * X ^ (b * 2 + c * 2 + d) +
    C ((-4) * (c : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + (d : ℚ)) * ((b : ℚ) + ((-1) * (d : ℚ)))) * X ^ (b * 2 + c + d * 2) +
    C (4 * (c : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((b : ℚ) + (d : ℚ))) * X ^ (b * 2 + c) +
    C ((-4) * (d : ℚ) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((b : ℚ) + (c : ℚ))) * X ^ (b * 2 + d) +
    C (4 * (b : ℚ) * ((a : ℚ) + (c : ℚ)) * ((a : ℚ) + (d : ℚ)) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (b + c * 2 + d * 2) +
    C ((-4) * (b : ℚ) * ((a : ℚ) + (c : ℚ)) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (b + c * 2) +
    C (4 * (b : ℚ) * ((a : ℚ) + (d : ℚ)) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((c : ℚ) + (d : ℚ))) * X ^ (b + d * 2) +
    C ((-4) * (b : ℚ) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + ((-1) * (d : ℚ)))) * X ^ (b) +
    C (4 * (d : ℚ) * ((a : ℚ) + (c : ℚ)) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((b : ℚ) + (c : ℚ))) * X ^ (c * 2 + d) +
    C ((-4) * (c : ℚ) * ((a : ℚ) + (d : ℚ)) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((b : ℚ) + (d : ℚ))) * X ^ (c + d * 2) +
    C (4 * (c : ℚ) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((a : ℚ) + ((-1) * (d : ℚ))) * ((b : ℚ) + ((-1) * (d : ℚ)))) * X ^ (c) +
    C ((-4) * (d : ℚ) * ((a : ℚ) + ((-1) * (b : ℚ))) * ((a : ℚ) + ((-1) * (c : ℚ))) * ((b : ℚ) + ((-1) * (c : ℚ)))) * X ^ (d) := by
  unfold dp cp sp PC PS
  simp only [map_add, map_mul, map_sub, map_neg, map_natCast, map_ofNat, map_one, map_zero,
    Nat.mul_two, pow_add]
  ring

lemma dp_coeff (a b c d : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (dp a b c d).coeff (a + b * 2 + c * 2 + d * 2) = (4 * (a : ℚ) * ((b : ℚ) + ((-1) * (c : ℚ))) * ((b : ℚ) + ((-1) * (d : ℚ))) * ((c : ℚ) + ((-1) * (d : ℚ)))) := by
  rw [dp_expand]
  have h0 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b * 2 + c * 2 + d) := by omega
  have h1 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b * 2 + c + d * 2) := by omega
  have h2 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b * 2 + c) := by omega
  have h3 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b * 2 + d) := by omega
  have h4 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b + c * 2 + d * 2) := by omega
  have h5 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b + c * 2) := by omega
  have h6 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b + d * 2) := by omega
  have h7 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + b) := by omega
  have h8 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + c * 2 + d) := by omega
  have h9 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + c + d * 2) := by omega
  have h10 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + c) := by omega
  have h11 : (a + b * 2 + c * 2 + d * 2) ≠ (a * 2 + d) := by omega
  have h13 : (a + b * 2 + c * 2 + d * 2) ≠ (a + b * 2 + c * 2) := by omega
  have h14 : (a + b * 2 + c * 2 + d * 2) ≠ (a + b * 2 + d * 2) := by omega
  have h15 : (a + b * 2 + c * 2 + d * 2) ≠ (a + b * 2) := by omega
  have h16 : (a + b * 2 + c * 2 + d * 2) ≠ (a + c * 2 + d * 2) := by omega
  have h17 : (a + b * 2 + c * 2 + d * 2) ≠ (a + c * 2) := by omega
  have h18 : (a + b * 2 + c * 2 + d * 2) ≠ (a + d * 2) := by omega
  have h19 : (a + b * 2 + c * 2 + d * 2) ≠ (a) := by omega
  have h20 : (a + b * 2 + c * 2 + d * 2) ≠ (b * 2 + c * 2 + d) := by omega
  have h21 : (a + b * 2 + c * 2 + d * 2) ≠ (b * 2 + c + d * 2) := by omega
  have h22 : (a + b * 2 + c * 2 + d * 2) ≠ (b * 2 + c) := by omega
  have h23 : (a + b * 2 + c * 2 + d * 2) ≠ (b * 2 + d) := by omega
  have h24 : (a + b * 2 + c * 2 + d * 2) ≠ (b + c * 2 + d * 2) := by omega
  have h25 : (a + b * 2 + c * 2 + d * 2) ≠ (b + c * 2) := by omega
  have h26 : (a + b * 2 + c * 2 + d * 2) ≠ (b + d * 2) := by omega
  have h27 : (a + b * 2 + c * 2 + d * 2) ≠ (b) := by omega
  have h28 : (a + b * 2 + c * 2 + d * 2) ≠ (c * 2 + d) := by omega
  have h29 : (a + b * 2 + c * 2 + d * 2) ≠ (c + d * 2) := by omega
  have h30 : (a + b * 2 + c * 2 + d * 2) ≠ (c) := by omega
  have h31 : (a + b * 2 + c * 2 + d * 2) ≠ (d) := by omega
  simp only [coeff_add, coeff_C_mul_X_pow, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_neg h17, if_neg h18, if_neg h19, if_neg h20, if_neg h21, if_neg h22, if_neg h23, if_neg h24, if_neg h25, if_neg h26, if_neg h27, if_neg h28, if_neg h29, if_neg h30, if_neg h31, ite_true, zero_add, add_zero]

lemma dp_ne_zero (a b c d : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    dp a b c d ≠ 0 := by
  intro hz
  have hc := dp_coeff a b c d ha hab hbc hcd
  rw [hz, coeff_zero] at hc
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hbcQ : (b : ℚ) ≠ (c : ℚ) := by exact_mod_cast (Nat.ne_of_lt hbc)
  have hbdQ : (b : ℚ) ≠ (d : ℚ) := by exact_mod_cast (Nat.ne_of_lt (hbc.trans hcd))
  have hcdQ : (c : ℚ) ≠ (d : ℚ) := by exact_mod_cast (Nat.ne_of_lt hcd)
  have hn : (4 : ℚ)*a*(b-c)*(b-d)*(c-d) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) haQ)
      (sub_ne_zero.mpr hbcQ)) (sub_ne_zero.mpr hbdQ)) (sub_ne_zero.mpr hcdQ)
  apply hn
  linarith only [hc]

lemma exists_transcendental_phase : ∃ t : ℝ, 0 < t ∧ t < Real.pi / 2 ∧
    Transcendental ℚ (Complex.exp (2 * (t : ℂ) * Complex.I)) := by
  let f : ℝ → ℂ := fun t => Complex.exp (2 * (t : ℂ) * Complex.I)
  have himg (s : ℝ) : (2 * (s : ℂ) * Complex.I).im = 2*s := by
    simp [Complex.mul_im, Complex.mul_re]
  have hi : Set.InjOn f (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro x hx y hy hxy
    have he : 2 * (x : ℂ) * Complex.I = 2 * (y : ℂ) * Complex.I := by
      apply Complex.exp_inj_of_neg_pi_lt_of_le_pi _ _ _ _ hxy
      · rw [himg]; linarith [hx.1, Real.pi_pos]
      · rw [himg]; linarith [hx.2]
      · rw [himg]; linarith [hy.1, Real.pi_pos]
      · rw [himg]; linarith [hy.2]
    have him := congrArg Complex.im he
    rw [himg, himg] at him
    linarith
  by_contra h
  push_neg at h
  have hcount : (f '' Ioo (0 : ℝ) (Real.pi / 2)).Countable := by
    apply (Algebraic.countable ℚ ℂ).mono
    rintro z ⟨t, ht, rfl⟩
    exact not_not.mp (h t ht.1 ht.2)
  have hdom : (Ioo (0 : ℝ) (Real.pi / 2)).Countable :=
    Set.countable_of_injective_of_countable_image hi hcount
  have := Cardinal.Real.Ioo_countable_iff.mp hdom
  linarith [Real.pi_pos]

lemma green_boundary (n m : ℕ) (f g df dg : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : ∀ x, HasDerivAt df (-(n : ℂ)^2 * f x) x)
    (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : ∀ x, HasDerivAt dg (-(m : ℂ)^2 * g x) x)
    (t : ℝ) (horth : ∫ x in -t..t, star (f x) * g x = 0) :
    star (df t) * g t - star (f t) * dg t =
      star (df (-t)) * g (-t) - star (f (-t)) * dg (-t) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  have hH (x : ℝ) :
      HasDerivAt (fun x => star (df x) * g x - star (f x) * dg x)
        (((m : ℂ)^2-(n : ℂ)^2) * (star (f x) * g x)) x := by
    refine (((hdf x).star.mul (hg x)).sub ((hf x).star.mul (hdg x))).congr_deriv ?_
    simp only [star_neg, star_mul, star_pow, star_natCast]
    ring
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hH x)
    ((continuous_const.mul (hfc.star.mul hgc)).intervalIntegrable (-t) t)
  rw [intervalIntegral.integral_const_mul, horth, mul_zero] at hInt
  exact sub_eq_zero.mp hInt.symm

lemma hcos (n : ℕ) (x : ℝ) :
    HasDerivAt (cosN n) (-(n : ℂ) * sinN n x) x := by
  have h := ((Complex.hasDerivAt_cos ((n : ℂ)*(x : ℂ))).comp (x : ℂ)
    ((hasDerivAt_id (x := (x : ℂ))).const_mul (n : ℂ))).comp_ofReal
  change HasDerivAt (fun y : ℝ => Complex.cos ((n : ℂ)*(y : ℂ)))
    (-(n : ℂ)*Complex.sin ((n : ℂ)*(x : ℂ))) x
  exact h.congr_deriv (by ring)

lemma hsin (n : ℕ) (x : ℝ) :
    HasDerivAt (sinN n) ((n : ℂ) * cosN n x) x := by
  have h := ((Complex.hasDerivAt_sin ((n : ℂ)*(x : ℂ))).comp (x : ℂ)
    ((hasDerivAt_id (x := (x : ℂ))).const_mul (n : ℂ))).comp_ofReal
  change HasDerivAt (fun y : ℝ => Complex.sin ((n : ℂ)*(y : ℂ)))
    ((n : ℂ)*Complex.cos ((n : ℂ)*(x : ℂ))) x
  exact h.congr_deriv (by ring)

def dt (n : ℕ) (A B : ℂ) (x : ℝ) : ℂ :=
  -(n : ℂ)*A*sinN n x + (n : ℂ)*B*cosN n x

lemma htrig (n : ℕ) (A B : ℂ) (x : ℝ) : HasDerivAt (trig n A B) (dt n A B x) x := by
  change HasDerivAt (fun y => A*cosN n y+B*sinN n y)
    (-(n : ℂ)*A*sinN n x+(n : ℂ)*B*cosN n x) x
  refine (((hcos n x).const_mul A).add ((hsin n x).const_mul B)).congr_deriv ?_
  ring

lemma hdt (n : ℕ) (A B : ℂ) (x : ℝ) :
    HasDerivAt (dt n A B) (-(n : ℂ)^2 * trig n A B x) x := by
  change HasDerivAt (fun y => -(n : ℂ)*A*sinN n y+(n : ℂ)*B*cosN n y)
    (-(n : ℂ)^2*(A*cosN n x+B*sinN n x)) x
  refine (((hsin n x).const_mul (-(n : ℂ)*A)).add
    ((hcos n x).const_mul ((n : ℂ)*B))).congr_deriv ?_
  ring

lemma cosN_real (n : ℕ) (x : ℝ) : cosN n x = (Real.cos ((n : ℝ)*x) : ℂ) := by
  simp [cosN, Complex.ofReal_cos, Complex.ofReal_mul]
lemma sinN_real (n : ℕ) (x : ℝ) : sinN n x = (Real.sin ((n : ℝ)*x) : ℂ) := by
  simp [sinN, Complex.ofReal_sin, Complex.ofReal_mul]

lemma boundary_num (n m : ℕ) (A B C D : ℂ) (t : ℝ)
    (horth : ∫ x in -t..t, star (trig n A B x) * trig m C D x = 0) :
    star A*C*((n : ℂ)*sinN n t*cosN m t - (m : ℂ)*cosN n t*sinN m t) +
      star B*D*((m : ℂ)*sinN n t*cosN m t - (n : ℂ)*cosN n t*sinN m t) = 0 := by
  have h := sub_eq_zero.mpr (green_boundary n m _ _ _ _
    (htrig n A B) (hdt n A B) (htrig m C D) (hdt m C D) t horth)
  simp only [trig, dt, cosN_real, sinN_real, mul_neg, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, star_add, star_mul, star_neg, star_natCast, Complex.star_def,
    Complex.conj_ofReal] at h ⊢
  linear_combination (-1/2 : ℂ) * h

lemma phase_pow (a : ℕ) (t : ℝ) :
    Complex.exp (2*(t : ℂ)*Complex.I)^a =
      Complex.exp ((a : ℂ)*(t : ℂ)*Complex.I)^2 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma PC_phase (r s : ℂ) (a b : ℕ) (t : ℝ) :
    PC r s (Complex.exp (2*(t : ℂ)*Complex.I)^a)
      (Complex.exp (2*(t : ℂ)*Complex.I)^b) =
      4*Complex.I*Complex.exp ((a : ℂ)*(t : ℂ)*Complex.I)*
        Complex.exp ((b : ℂ)*(t : ℂ)*Complex.I)*
        (r*sinN a t*cosN b t - s*cosN a t*sinN b t) := by
  rw [phase_pow, phase_pow]
  simp only [PC, sinN, cosN, Complex.sin, Complex.cos, neg_mul, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  <;> ring_nf
  <;> norm_num [Complex.I_sq]
  <;> ring

lemma scaled_orthogonal (n m : ℕ) (A B C D : ℂ) (t : ℝ)
    (horth : ∫ x in -t..t, star (trig n A B x) * trig m C D x = 0) :
    star A*C*aeval (Complex.exp (2*(t : ℂ)*Complex.I)) (cp n m) +
      star B*D*aeval (Complex.exp (2*(t : ℂ)*Complex.I)) (sp n m) = 0 := by
  have h := boundary_num n m A B C D t horth
  have hps (a b x y : ℂ) : PS a b x y = PC b a x y := by
    dsimp [PS, PC]; ring
  simp only [cp, sp, PC, PS, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C,
    aeval_X, map_natCast]
  change star A*C*PC (n : ℂ) (m : ℂ) _ _ + star B*D*PS (n : ℂ) (m : ℂ) _ _ = 0
  rw [hps, PC_phase, PC_phase]
  linear_combination (4*Complex.I*Complex.exp ((n : ℂ)*(t : ℂ)*Complex.I)*
    Complex.exp ((m : ℂ)*(t : ℂ)*Complex.I)) * h

instance finite_arc (t : ℝ) : IsFiniteMeasure (arcMeasure t) := by
  unfold arcMeasure
  infer_instance

lemma arc_not_finite {t : ℝ} (ht : 0 < t) : ¬ FiniteDimensional ℂ (Arc t) := by
  intro hfd
  letI := hfd
  let S : ℕ → Set ℝ := fun n => Ioc (t / ((n : ℝ)+2)) (t / ((n : ℝ)+1))
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioc
  have hden1 (n : ℕ) : 0 < (n : ℝ)+1 := by positivity
  have hden2 (n : ℕ) : 0 < (n : ℝ)+2 := by positivity
  have hlen (n : ℕ) : t / ((n : ℝ)+2) < t / ((n : ℝ)+1) := by
    apply div_lt_div_of_pos_left ht (hden1 n)
    linarith
  have hsub (n : ℕ) : S n ⊆ Ioc (-t) t := by
    intro x hx
    refine ⟨(neg_lt_zero.mpr ht).trans ((div_pos ht (hden2 n)).trans hx.1), ?_⟩
    exact hx.2.trans (div_le_self ht.le (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hm (n : ℕ) : arcMeasure t (S n) =
      ENNReal.ofReal (t / ((n : ℝ)+1) - t / ((n : ℝ)+2)) := by
    rw [arcMeasure, Measure.restrict_apply (hs n), inter_eq_left.mpr (hsub n)]
    exact Real.volume_Ioc
  have hdis_lt (i j : ℕ) (hij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hden : (i : ℝ)+2 ≤ (j : ℝ)+1 := by
      have hn : i+2 ≤ j+1 := by omega
      exact_mod_cast hn
    have hle : t / ((j : ℝ)+1) ≤ t / ((i : ℝ)+2) :=
      div_le_div_of_nonneg_left ht.le (hden2 i) hden
    exact (not_lt_of_ge (hy.2.trans hle)) hx.1
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis_lt i j h
    · exact (hdis_lt j i h).symm
  have hfin (n : ℕ) : arcMeasure t (S n) ≠ ∞ := by finiteness
  let v : ℕ → Arc t := fun n => indicatorConstLp 2 (μ := arcMeasure t) (hs n) (hfin n) (1 : ℂ)
  have hself (n : ℕ) : (⟪v n, v n⟫_ℂ) = ((arcMeasure t (S n)).toReal : ℂ) := by
    dsimp only [v]
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    simp only [inter_self, Measure.real]
    rfl
  have hz (n : ℕ) : v n ≠ 0 := by
    intro hv
    have h := hself n
    rw [hv, inner_zero_left] at h
    have hzero : (arcMeasure t (S n)).toReal = 0 := by exact_mod_cast h.symm
    rw [hm, ENNReal.toReal_ofReal (sub_nonneg.mpr (hlen n).le)] at hzero
    linarith [hlen n]
  have ho : Pairwise (fun i j => (⟪v i, v j⟫_ℂ) = 0) := by
    intro i j hij
    dsimp only [v]
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    simp [disjoint_iff_inter_eq_empty.mp (hd hij), Measure.real]
  have hli : LinearIndependent ℂ v := linearIndependent_of_ne_zero_of_inner_eq_zero hz ho
  haveI : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

lemma cp_expand (a b : ℕ) : cp a b =
    C ((a : ℚ)-b)*X^(a+b) + C ((a : ℚ)+b)*X^a -
      C ((a : ℚ)+b)*X^b - C ((a : ℚ)-b) := by
  simp only [cp, PC, map_sub, map_add, pow_add]
  ring

lemma sp_expand (a b : ℕ) : sp a b =
    C (-((a : ℚ)-b))*X^(a+b) + C ((a : ℚ)+b)*X^a -
      C ((a : ℚ)+b)*X^b + C ((a : ℚ)-b) := by
  simp only [sp, PS, map_sub, map_add, map_neg, pow_add]
  ring

lemma cp_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : cp a b ≠ 0 := by
  have ha' : a+b ≠ a := by omega
  have hb' : a+b ≠ b := by omega
  have h0 : a+b ≠ 0 := by omega
  have hc : (cp a b).coeff (a+b) = (a : ℚ)-b := by
    rw [cp_expand]
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C, if_neg ha', if_neg hb',
      if_neg h0, ite_true, add_zero, sub_zero]
  intro hz
  rw [hz, coeff_zero] at hc
  have hn : (a : ℚ) ≠ (b : ℚ) := by exact_mod_cast hab
  exact hn (sub_eq_zero.mp hc.symm)

lemma sp_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : sp a b ≠ 0 := by
  have ha' : a+b ≠ a := by omega
  have hb' : a+b ≠ b := by omega
  have h0 : a+b ≠ 0 := by omega
  have hc : (sp a b).coeff (a+b) = -((a : ℚ)-b) := by
    rw [sp_expand]
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C, if_neg ha', if_neg hb',
      if_neg h0, ite_true, add_zero, sub_zero]
  intro hz
  rw [hz, coeff_zero] at hc
  have hn : (a : ℚ) ≠ (b : ℚ) := by exact_mod_cast hab
  exact hn (sub_eq_zero.mp (neg_eq_zero.mp hc.symm))

lemma first_coeff_ne_zero (A B C D E F X Y Z U V W : ℂ)
    (hv1 : A ≠ 0 ∨ B ≠ 0) (hv2 : C ≠ 0 ∨ D ≠ 0) (hv3 : E ≠ 0 ∨ F ≠ 0)
    (hY : Y ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (h12 : star A*C*X + star B*D*Y = 0)
    (h13 : star A*E*Z + star B*F*U = 0)
    (h23 : star C*E*V + star D*F*W = 0) : A ≠ 0 := by
  intro hA
  have hB : B ≠ 0 := hv1.resolve_left (fun h => h hA)
  have hD : D = 0 := by
    simp only [hA, star_zero, zero_mul, zero_add] at h12
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h12).resolve_right hY)).resolve_left
      (star_ne_zero.mpr hB)
  have hF : F = 0 := by
    simp only [hA, star_zero, zero_mul, zero_add] at h13
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h13).resolve_right hU)).resolve_left
      (star_ne_zero.mpr hB)
  have hC : C ≠ 0 := hv2.resolve_right (fun h => h hD)
  have hE : E ≠ 0 := hv3.resolve_right (fun h => h hF)
  have hn : star C*E*V ≠ 0 := mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hC) hE) hV
  apply hn
  simpa only [hD, star_zero, zero_mul, zero_add, add_zero] using h23

lemma cross_zero (A B C D E F G H X12 X34 X14 X32 Y12 Y34 Y14 Y32 : ℂ)
    (hA : A ≠ 0) (hC : C ≠ 0) (hE : E ≠ 0) (hG : G ≠ 0)
    (h12 : star A*C*X12 + star B*D*Y12 = 0)
    (h34 : star E*G*X34 + star F*H*Y34 = 0)
    (h14 : star A*G*X14 + star B*H*Y14 = 0)
    (h32 : star E*C*X32 + star F*D*Y32 = 0) :
    X12*X34*Y14*Y32 - X14*X32*Y12*Y34 = 0 := by
  have hleft : (star A*C*star E*G)*X12*X34 - (star B*D*star F*H)*Y12*Y34 = 0 := by
    linear_combination (star E*G*X34)*h12 - (star B*D*Y12)*h34
  have hright : (star A*C*star E*G)*X14*X32 - (star B*D*star F*H)*Y14*Y32 = 0 := by
    linear_combination (star E*C*X32)*h14 - (star B*H*Y14)*h32
  have hprod : (star A*C*star E*G)*(X12*X34*Y14*Y32 - X14*X32*Y12*Y34) = 0 := by
    linear_combination (Y14*Y32)*hleft - (Y12*Y34)*hright
  exact (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hA) hC)
      (star_ne_zero.mpr hE)) hG)

lemma mem_cos (t : ℝ) (n : ℕ) : MemLp (cosN n) 2 (arcMeasure t) := by
  have hc : Continuous (cosN n) := by change Continuous (fun x : ℝ => Complex.cos ((n : ℂ)*x)); fun_prop
  apply MemLp.of_bound hc.aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  rw [cosN_real, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

lemma mem_sin (t : ℝ) (n : ℕ) : MemLp (sinN n) 2 (arcMeasure t) := by
  have hc : Continuous (sinN n) := by change Continuous (fun x : ℝ => Complex.sin ((n : ℂ)*x)); fun_prop
  apply MemLp.of_bound hc.aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  rw [sinN_real, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

def cLp (t : ℝ) (n : ℕ) : Arc t := (mem_cos t n).toLp (cosN n)
def sLp (t : ℝ) (n : ℕ) : Arc t := (mem_sin t n).toLp (sinN n)

lemma range_infinite {t : ℝ} {ι : Type*} (b : HilbertBasis ι ℂ (Arc t))
    (n : ι → ℕ) (A B : ι → ℂ)
    (hbi : ∀ i, b i =ᵐ[arcMeasure t] trig (n i) (A i) (B i))
    (hnot : ¬ FiniteDimensional ℂ (Arc t)) : (Set.range n).Infinite := by
  classical
  by_contra hn
  have hnfin : (Set.range n).Finite := Set.not_infinite.mp hn
  let S : Set (Arc t) := cLp t '' Set.range n ∪ sLp t '' Set.range n
  have hsfin : S.Finite := (hnfin.image (cLp t)).union (hnfin.image (sLp t))
  let V : Submodule ℂ (Arc t) := Submodule.span ℂ S
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hsfin
  have hvec (i : ι) : b i = (A i) • cLp t (n i) + (B i) • sLp t (n i) := by
    apply Lp.ext
    filter_upwards [hbi i,
      Lp.coeFn_add ((A i) • cLp t (n i)) ((B i) • sLp t (n i)),
      Lp.coeFn_smul (A i) (cLp t (n i)), Lp.coeFn_smul (B i) (sLp t (n i)),
      (mem_cos t (n i)).coeFn_toLp, (mem_sin t (n i)).coeFn_toLp]
      with x hx hadd hA hB hcos hsin
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hA hB
    change (b i) x = (((A i) • cLp t (n i) + (B i) • sLp t (n i)) x)
    rw [hx, hadd, hA, hB]
    change trig (n i) (A i) (B i) x =
      (A i)*(mem_cos t (n i)).toLp (cosN (n i)) x +
        (B i)*(mem_sin t (n i)).toLp (sinN (n i)) x
    rw [hcos, hsin]
    rfl
  have hspan : Submodule.span ℂ (Set.range b) ≤ V := by
    apply Submodule.span_le.mpr
    rintro u ⟨i, rfl⟩
    rw [hvec]
    apply V.add_mem
    · apply V.smul_mem
      exact Submodule.subset_span (Or.inl ⟨n i, ⟨i, rfl⟩, rfl⟩)
    · apply V.smul_mem
      exact Submodule.subset_span (Or.inr ⟨n i, ⟨i, rfl⟩, rfl⟩)
  have hcl : V.topologicalClosure = V := V.closed_of_finiteDimensional.submodule_topologicalClosure_eq
  have hd : (⊤ : Submodule ℂ (Arc t)) ≤ V := by
    rw [← b.dense_span]
    exact (Submodule.topologicalClosure_mono hspan).trans_eq hcl
  have htop : V = ⊤ := top_unique hd
  apply hnot
  exact Module.Finite.of_surjective V.subtype (by
    intro x
    exact ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩)

lemma integral_orthogonal {t : ℝ} (ht : 0 ≤ t) {f g : Arc t}
    (n m : ℕ) (A B C D : ℂ)
    (hf : f =ᵐ[arcMeasure t] trig n A B) (hg : g =ᵐ[arcMeasure t] trig m C D)
    (horth : (⟪f,g⟫_ℂ) = 0) :
    ∫ x in -t..t, star (trig n A B x) * trig m C D x = 0 := by
  rw [intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
  change (∫ x, star (trig n A B x) * trig m C D x ∂arcMeasure t) = 0
  calc
    _ = ∫ x, star (f x) * g x ∂arcMeasure t := by
      apply integral_congr_ae
      filter_upwards [hf, hg] with x hx hy
      rw [hx, hy]
    _ = ⟪f,g⟫_ℂ := by
      simpa only [RCLike.inner_apply', starRingEnd_apply] using (L2.inner_def (𝕜 := ℂ) f g).symm
    _ = 0 := horth

lemma no_basis_with (hD : ∀ a b c d : ℕ, 0 < a → a < b → b < c → c < d → dp a b c d ≠ 0)
    {t : ℝ} (ht : 0 < t) (hz : Transcendental ℚ (Complex.exp (2*(t : ℂ)*Complex.I))) :
    ¬ HasRestrictedEigenbasis t := by
  classical
  rintro ⟨ι, basis, hb⟩
  choose n A B hbi using hb
  let z : ℂ := Complex.exp (2*(t : ℂ)*Complex.I)
  have hInf := range_infinite basis n A B hbi (arc_not_finite ht)
  obtain ⟨a, ⟨i, hi⟩, ha⟩ := hInf.exists_gt 0
  obtain ⟨b, ⟨j, hj⟩, hab⟩ := hInf.exists_gt a
  obtain ⟨c, ⟨k, hk⟩, hbc⟩ := hInf.exists_gt b
  obtain ⟨d, ⟨l, hl⟩, hcd⟩ := hInf.exists_gt c
  have hC (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
      aeval z (cp r s) ≠ 0 := by
    intro he
    exact cp_ne_zero hr hs hrs ((transcendental_iff.mp hz) _ he)
  have hS (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
      aeval z (sp r s) ≠ 0 := by
    intro he
    exact sp_ne_zero hr hs hrs ((transcendental_iff.mp hz) _ he)
  have hrel (r s : ι) (hrs : n r ≠ n s) :
      star (A r)*A s*aeval z (cp (n r) (n s)) +
        star (B r)*B s*aeval z (sp (n r) (n s)) = 0 := by
    apply scaled_orthogonal
    exact integral_orthogonal ht.le (n r) (n s) (A r) (B r) (A s) (B s)
      (hbi r) (hbi s) (basis.orthonormal.inner_eq_zero (fun h => hrs (congrArg n h)))
  have hv (r : ι) : A r ≠ 0 ∨ B r ≠ 0 := by
    by_cases hA : A r = 0
    · right
      intro hB
      apply basis.orthonormal.ne_zero r
      apply Lp.ext
      have hzero : (basis r : ℝ → ℂ) =ᵐ[arcMeasure t] 0 := by
        filter_upwards [hbi r] with x hx
        change (basis r) x = 0
        rw [hx]
        simp only [trig, hA, hB, zero_mul, zero_add]
      exact hzero.trans (Lp.coeFn_zero ℂ 2 (arcMeasure t)).symm
    · exact Or.inl hA
  have hfirst (r s u : ι) (hr : 0 < n r) (hs : 0 < n s) (hu : 0 < n u)
      (hrs : n r ≠ n s) (hru : n r ≠ n u) (hsu : n s ≠ n u) : A r ≠ 0 := by
    exact first_coeff_ne_zero (A r) (B r) (A s) (B s) (A u) (B u)
      (aeval z (cp (n r) (n s))) (aeval z (sp (n r) (n s)))
      (aeval z (cp (n r) (n u))) (aeval z (sp (n r) (n u)))
      (aeval z (cp (n s) (n u))) (aeval z (sp (n s) (n u)))
      (hv r) (hv s) (hv u) (hS _ _ hr hs hrs) (hS _ _ hr hu hru)
      (hC _ _ hs hu hsu) (hrel r s hrs) (hrel r u hru) (hrel s u hsu)
  have hAi : A i ≠ 0 := hfirst i j k (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hAj : A j ≠ 0 := hfirst j i k (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hAk : A k ≠ 0 := hfirst k i j (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hAl : A l ≠ 0 := hfirst l i j (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hzero : aeval z (dp (n i) (n j) (n k) (n l)) = 0 := by
    simp only [dp, map_sub, map_mul]
    exact cross_zero (A i) (B i) (A j) (B j) (A k) (B k) (A l) (B l)
      _ _ _ _ _ _ _ _ hAi hAj hAk hAl
      (hrel i j (by omega)) (hrel k l (by omega))
      (hrel i l (by omega)) (hrel k j (by omega))
  exact hD (n i) (n j) (n k) (n l) (by omega) (by omega) (by omega) (by omega)
    ((transcendental_iff.mp hz) _ hzero)

lemma whole_with (hD : ∀ a b c d : ℕ, 0 < a → a < b → b < c → c < d → dp a b c d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ ¬ HasRestrictedEigenbasis t := by
  obtain ⟨t, ht, htpi, hz⟩ := exists_transcendental_phase
  exact ⟨t, ht, by linarith [Real.pi_pos], no_basis_with hD ht hz⟩

end D7Arc190507032

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07032.main :=
  D7Arc190507032.whole_with D7Arc190507032.dp_ne_zero
