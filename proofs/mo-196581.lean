import OMAStatements.S_mo_196581
import Mathlib

/-!
# Why this zeta contour looks like an ellipse

With the source variable s = 1/2+2u, u = x+iy, the principal parts alone
have real difference 2x B/D where B = |u|²-9/16 and D = B²+9y²/4.
The regular parts contribute approximately 2x times 0.07933, with a
small cubic correction. Thus a zero must satisfy approximately
B + 0.07933 D = 0. The term linear in y² explains the observed ellipse.

We estimate the derivative of the regular part minus an explicit quartic.
Taking a horizontal difference then gives a bound uniform even as x tends
to zero. The vertical line is an exact component by conjugation. The
estimate implies two-sided containment on every non-axis ray. Finally
we test the numerical fit in the source itself.

Will Sawin suggested looking for a low-order series explanation in the
question's comments. The order-eight Euler–Maclaurin argument builds on
the method of @h1neolzr7f in proofs/mo-375886.lean (PR #186443).
-/

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

/-- Normalized Bernoulli polynomials. We use just eight, so all the
endpoint and derivative identities can be checked by ring arithmetic. -/
def B0 (_x : ℂ) : ℂ := 1
def B1 (x : ℂ) : ℂ := (-1/2) + x
def B2 (x : ℂ) : ℂ := (1/12) + (-1/2)*x + (1/2)*x^2
def B3 (x : ℂ) : ℂ := 0 + (1/12)*x + (-1/4)*x^2 + (1/6)*x^3
def B4 (x : ℂ) : ℂ := (-1/720) + (1/24)*x^2 + (-1/12)*x^3 + (1/24)*x^4
def B5 (x : ℂ) : ℂ := 0 + (-1/720)*x + (1/72)*x^3 + (-1/48)*x^4 + (1/120)*x^5
def B6 (x : ℂ) : ℂ := (1/30240) + (-1/1440)*x^2 + (1/288)*x^4 + (-1/240)*x^5 + (1/720)*x^6
def B7 (x : ℂ) : ℂ := 0 + (1/30240)*x + (-1/4320)*x^3 + (1/1440)*x^5 + (-1/1440)*x^6 + (1/5040)*x^7
def B8 (x : ℂ) : ℂ := (-1/1209600) + (1/60480)*x^2 + (-1/17280)*x^4 + (1/8640)*x^6 + (-1/10080)*x^7 + (1/40320)*x^8

lemma dB1 (x : ℝ) : HasDerivAt (fun t : ℝ => B1 t) (B0 x) x := by
  have h := ((hasDerivAt_const (x : ℂ) ((-1/2) : ℂ)).add
      (hasDerivAt_id' (x:ℂ)))
  have q : HasDerivAt B1 (B0 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B0]
  exact q.comp_ofReal

lemma dB2 (x : ℝ) : HasDerivAt (fun t : ℝ => B2 t) (B1 x) x := by
  have h := (((hasDerivAt_const (x : ℂ) ((1/12) : ℂ)).add
      ((hasDerivAt_id' (x:ℂ)).const_mul ((-1/2):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 2).const_mul ((1/2):ℂ)))
  have q : HasDerivAt B2 (B1 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B1]; ring
  exact q.comp_ofReal

lemma dB3 (x : ℝ) : HasDerivAt (fun t : ℝ => B3 t) (B2 x) x := by
  have h := ((((hasDerivAt_const (x : ℂ) (0 : ℂ)).add
      ((hasDerivAt_id' (x:ℂ)).const_mul ((1/12):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 2).const_mul ((-1/4):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 3).const_mul ((1/6):ℂ)))
  have q : HasDerivAt B3 (B2 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B2]; ring
  exact q.comp_ofReal

lemma dB4 (x : ℝ) : HasDerivAt (fun t : ℝ => B4 t) (B3 x) x := by
  have h := ((((hasDerivAt_const (x : ℂ) ((-1/720) : ℂ)).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 2).const_mul ((1/24):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 3).const_mul ((-1/12):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 4).const_mul ((1/24):ℂ)))
  have q : HasDerivAt B4 (B3 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B3]; ring
  exact q.comp_ofReal

lemma dB5 (x : ℝ) : HasDerivAt (fun t : ℝ => B5 t) (B4 x) x := by
  have h := (((((hasDerivAt_const (x : ℂ) (0 : ℂ)).add
      ((hasDerivAt_id' (x:ℂ)).const_mul ((-1/720):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 3).const_mul ((1/72):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 4).const_mul ((-1/48):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 5).const_mul ((1/120):ℂ)))
  have q : HasDerivAt B5 (B4 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B4]; ring
  exact q.comp_ofReal

lemma dB6 (x : ℝ) : HasDerivAt (fun t : ℝ => B6 t) (B5 x) x := by
  have h := (((((hasDerivAt_const (x : ℂ) ((1/30240) : ℂ)).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 2).const_mul ((-1/1440):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 4).const_mul ((1/288):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 5).const_mul ((-1/240):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 6).const_mul ((1/720):ℂ)))
  have q : HasDerivAt B6 (B5 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B5]; ring
  exact q.comp_ofReal

lemma dB7 (x : ℝ) : HasDerivAt (fun t : ℝ => B7 t) (B6 x) x := by
  have h := ((((((hasDerivAt_const (x : ℂ) (0 : ℂ)).add
      ((hasDerivAt_id' (x:ℂ)).const_mul ((1/30240):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 3).const_mul ((-1/4320):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 5).const_mul ((1/1440):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 6).const_mul ((-1/1440):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 7).const_mul ((1/5040):ℂ)))
  have q : HasDerivAt B7 (B6 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B6]; ring
  exact q.comp_ofReal

lemma dB8 (x : ℝ) : HasDerivAt (fun t : ℝ => B8 t) (B7 x) x := by
  have h := ((((((hasDerivAt_const (x : ℂ) ((-1/1209600) : ℂ)).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 2).const_mul ((1/60480):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 4).const_mul ((-1/17280):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 6).const_mul ((1/8640):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 7).const_mul ((-1/10080):ℂ))).add
      (((hasDerivAt_id' (x:ℂ)).fun_pow 8).const_mul ((1/40320):ℂ)))
  have q : HasDerivAt B8 (B7 x) (x:ℂ) := by
    apply h.congr_deriv
    norm_num [B7]; ring
  exact q.comp_ofReal

lemma B8_bound (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : ‖B8 t‖ ≤ 1/1209600 := by
  let u := t*(1-t)
  have up : 0 ≤ u := mul_nonneg h.1 (by linarith [h.2])
  have ub : u ≤ 1/4 := by unfold u; nlinarith [sq_nonneg (t-1/2)]
  have e : B8 t = (((-1/30 + 2/3*u^2 + 4/3*u^3 + u^4)/40320 : ℝ):ℂ) := by
    unfold B8 u
    push_cast
    ring
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor
  · linarith [pow_nonneg up 2,pow_nonneg up 3,pow_nonneg up 4]
  · linarith [pow_le_pow_left₀ up ub 2,pow_le_pow_left₀ up ub 3,pow_le_pow_left₀ up ub 4]

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

-- Adapted from @h1neolzr7f, proof of MO 375886, PR #186443.
-- We take eight terms and keep the factor z-1 to cross the pole.
def R1 (z : ℂ) := z
def R2 (z : ℂ) := R1 z*(z+1)
def R3 (z : ℂ) := R2 z*(z+2)
def R4 (z : ℂ) := R3 z*(z+3)
def R5 (z : ℂ) := R4 z*(z+4)
def R6 (z : ℂ) := R5 z*(z+5)
def R7 (z : ℂ) := R6 z*(z+6)
def R8 (z : ℂ) := R7 z*(z+7)

def A (m z : ℂ) : ℂ :=
  m^(1-z) + (z-1)*(
    1/2*m^(-z) + 1/12*R1 z*m^(-z-1) - 1/720*R3 z*m^(-z-3)
    + 1/30240*R5 z*m^(-z-5) - 1/1209600*R7 z*m^(-z-7))

def step (n : ℕ) (z : ℂ) :=
  A ((n:ℂ)+1) z - A n z + (z-1)*(n:ℂ)^(-z)

def prim (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ((n:ℂ)+t)^(1-z) + (z-1)*(
    1 * (B1 t * ((n:ℂ)+t)^(-z)) +
    R1 z * (B2 t * ((n:ℂ)+t)^(-z-1)) +
    R2 z * (B3 t * ((n:ℂ)+t)^(-z-2)) +
    R3 z * (B4 t * ((n:ℂ)+t)^(-z-3)) +
    R4 z * (B5 t * ((n:ℂ)+t)^(-z-4)) +
    R5 z * (B6 t * ((n:ℂ)+t)^(-z-5)) +
    R6 z * (B7 t * ((n:ℂ)+t)^(-z-6)) +
    R7 z * (B8 t * ((n:ℂ)+t)^(-z-7)))

lemma ends (n : ℕ) (z : ℂ) : prim n z 1 - prim n z 0 = step n z := by
  simp only [prim,step,A,B1,B2,B3,B4,B5,B6,B7,B8,ofReal_zero,ofReal_one,add_zero]
  ring

lemma dc {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (w : ℂ) :
    HasDerivAt (fun x : ℝ => ((n:ℂ)+x)^w) (w * ((n:ℂ)+t)^(w-1)) t := by
  have good : (n:ℂ)+t ∈ Complex.slitPlane := Or.inl (by
    rw [add_re,natCast_re,ofReal_re]
    linarith [ht.1,show (1:ℝ) ≤ n by exact_mod_cast hn])
  have a : HasDerivAt (fun x : ℂ => (n:ℂ)+x) 1 (t:ℂ) :=
    (hasDerivAt_id' _).const_add _
  simpa only [mul_one] using! (a.cpow_const (c := w) good).comp_ofReal

def rem (n : ℕ) (z : ℂ) (t : ℝ) :=
  -(z-1) * R8 z * B8 t * ((n:ℂ)+t)^(-z-8)

set_option maxHeartbeats 1200000 in
lemma deriv_prim {n : ℕ} (hn : 1 ≤ n) (z : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (prim n z) (rem n z t) t := by
  have c0 := dc hn ht (1-z)
  rw [show (1-z)-1 = -z by ring] at c0
  have c1 := dc hn ht (-z)
  rw [show (-z)-1 = -z-1 by ring] at c1
  have c2 := dc hn ht (-z-1)
  rw [show (-z-1)-1 = -z-2 by ring] at c2
  have c3 := dc hn ht (-z-2)
  rw [show (-z-2)-1 = -z-3 by ring] at c3
  have c4 := dc hn ht (-z-3)
  rw [show (-z-3)-1 = -z-4 by ring] at c4
  have c5 := dc hn ht (-z-4)
  rw [show (-z-4)-1 = -z-5 by ring] at c5
  have c6 := dc hn ht (-z-5)
  rw [show (-z-5)-1 = -z-6 by ring] at c6
  have c7 := dc hn ht (-z-6)
  rw [show (-z-6)-1 = -z-7 by ring] at c7
  have c8 := dc hn ht (-z-7)
  rw [show (-z-7)-1 = -z-8 by ring] at c8
  have h1 := ((dB1 t).mul c1).const_mul (1)
  have h2 := ((dB2 t).mul c2).const_mul (R1 z)
  have h3 := ((dB3 t).mul c3).const_mul (R2 z)
  have h4 := ((dB4 t).mul c4).const_mul (R3 z)
  have h5 := ((dB5 t).mul c5).const_mul (R4 z)
  have h6 := ((dB6 t).mul c6).const_mul (R5 z)
  have h7 := ((dB7 t).mul c7).const_mul (R6 z)
  have h8 := ((dB8 t).mul c8).const_mul (R7 z)
  have h := c0.add ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).const_mul (z-1))
  apply h.congr_deriv
  simp only [rem,B0,R8,R7,R6,R5,R4,R3,R2,R1]
  ring

lemma integral_step {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (∫ t in (0:ℝ)..1, rem n z t) = step n z := by
  rw [←ends]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact fun t ht => deriv_prim hn z ht
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  intro t ht
  exact (((continuousAt_const.mul (dB8 t).continuousAt).mul
    (dc hn ht (-z-8)).continuousAt)).continuousWithinAt

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

lemma prod_bound {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖R8 z‖ ≤ M*(M+1)*(M+2)*(M+3)*(M+4)*(M+5)*(M+6)*(M+7) := by
  have p : 0 ≤ M := (norm_nonneg _).trans hz
  simp only [R8,R7,R6,R5,R4,R3,R2,R1,norm_mul]
  gcongr <;> apply (norm_add_le _ _).trans <;> simpa using hz

lemma steple {n : ℕ} (hn : 1 ≤ n) (z : ℂ) (hz : -1 ≤ z.re) :
    ‖step n z‖ ≤ ‖z-1‖ * ‖R8 z‖ / 1209600 * (1/(n:ℝ)^7) := by
  rw [←integral_step hn]
  have b (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖rem n z t‖ ≤ ‖z-1‖ * ‖R8 z‖ / 1209600 * (1/(n:ℝ)^7) := by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have p : 0 < (n:ℝ)+t := by linarith [ht.1]
    have hb := B8_bound t ⟨ht.1.le,ht.2⟩
    have hp : ‖((n:ℂ)+t)^(-z-8)‖ ≤ 1/(n:ℝ)^7 := by
      rw [show (n:ℂ)+t = (((n:ℝ)+t:ℝ):ℂ) by push_cast;rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos p]
      calc
        _ ≤ ((n:ℝ)+t)^(-(7:ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1])
          simp
          linarith
        _ ≤ (n:ℝ)^(-(7:ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.1]) (by norm_num)
        _ = _ := by rw [Real.rpow_neg (by linarith),one_div]; norm_cast
    simp only [rem,norm_mul,norm_neg]
    rw [div_eq_mul_one_div (‖z-1‖*‖R8 z‖)]
    gcongr
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const b

def w (k : ℕ) : ℝ := 1/((4+k:ℕ):ℝ)^7

lemma wsum : Summable w ∧ ∑' k : ℕ, w k ≤ 1/8192 := by
  let a : ℕ → ℝ := fun k => 1/(2*(4+(k:ℝ))^6)
  have p (k : ℕ) : 0 ≤ w k := by unfold w; positivity
  have q (k : ℕ) : w k ≤ a k - a (k+1) := by
    unfold w a
    push_cast
    have e : (4+(k:ℝ))^7 + 2*(4+(k:ℝ)+1)^6 ≤ (4+(k:ℝ))*(4+(k:ℝ)+1)^6 := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    rw [← add_assoc]
    field_simp
    linarith
  have lim : Tendsto a atTop (𝓝 0) := by
    have t : Tendsto (fun k : ℕ => (4+(k:ℝ))^6) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp
        (tendsto_atTop_add_const_left _ 4 tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop (t.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have su : HasSum (fun k => a k - a (k+1)) (a 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (p k).trans (q k))]
    simp_rw [Finset.sum_range_sub' a]
    simpa using tendsto_const_nhds.sub lim
  have sm := Summable.of_nonneg_of_le p q su.summable
  exact ⟨sm,(sm.tsum_le_tsum q su.summable).trans_eq (su.tsum_eq.trans (by norm_num [a]))⟩

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

def disk := ball (1/4:ℂ) (5/4)
def total (z : ℂ) := ∑' k : ℕ, step (4+k) z
def start (z : ℂ) :=
  (z-1)*(1+(2:ℂ)^(-z)+(3:ℂ)^(-z)) + A 4 z

lemma boundDisk {z : ℂ} (h : z ∈ disk) : -1 ≤ z.re ∧ ‖z‖ ≤ 2 := by
  rw [disk,mem_ball,dist_eq_norm] at h
  have a := (abs_le.mp (abs_re_le_norm (z-1/4))).1
  norm_num at a
  have b := norm_le_norm_sub_add z (1/4)
  norm_num at b
  constructor <;> linarith

lemma major (k : ℕ) (z : ℂ) (h : z ∈ disk) : ‖step (4+k) z‖ ≤ 2*w k := by
  obtain ⟨l,t⟩ := boundDisk h
  have nz : ‖z-1‖ ≤ 3 := by simpa using (norm_sub_le z 1).trans (by rw [norm_one];linarith : ‖z‖+‖(1:ℂ)‖ ≤ 3)
  apply (steple (by omega : 1 ≤ 4+k) z l).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (div_le_div_of_nonneg_right (mul_le_mul nz (prod_bound t)
    (norm_nonneg _) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1209600)).trans (by norm_num)

lemma ds (k : ℕ) : Differentiable ℂ (step (4+k)) := by
  have n : (((4+k:ℕ):ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have m : (((4+k:ℕ):ℂ))+1 ≠ 0 := by exact_mod_cast (show (4+k)+1 ≠ 0 by omega)
  unfold step A R7 R6 R5 R4 R3 R2 R1
  fun_prop (disch := first | exact n | exact m | exact Or.inl n | exact Or.inl m)

lemma analytic : AnalyticOnNhd ℂ (fun z => start z + total z) disk := by
  have hu := tendstoUniformlyOn_tsum_nat (wsum.1.mul_left 2) major
  have ht : DifferentiableOn ℂ total disk := by
    apply hu.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
    exact Eventually.of_forall fun n =>
      (Differentiable.fun_sum fun k _ => ds k).differentiableOn
  have ha : Differentiable ℂ start := by
    unfold start A R7 R6 R5 R4 R3 R2 R1
    fun_prop (disch := first | norm_num | left;norm_num)
  exact (ha.differentiableOn.add ht).analyticOnNhd isOpen_ball

lemma total_le {z : ℂ} (l : -1 ≤ z.re) (b : ‖z‖ ≤ 5/4) :
    ‖total z‖ ≤ ‖z-1‖ * (8/10^6) := by
  let C := ‖z-1‖ * ‖R8 z‖ / 1209600
  have cp : 0 ≤ C := by unfold C;positivity
  have est (k : ℕ) : ‖step (4+k) z‖ ≤ C*w k := steple (by omega) z l
  have su := wsum.1.mul_left C
  have sn := Summable.of_nonneg_of_le (fun k => norm_nonneg _) est su
  apply (norm_tsum_le_tsum_norm sn).trans
  apply (sn.tsum_le_tsum est su).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left wsum.2 cp).trans
  unfold C
  rw [mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [prod_bound b]

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

lemma join (z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    start z + ∑ j ∈ Finset.range k, step (4+j) z =
      (z-1)*(∑ n ∈ Finset.range (4+k), (n:ℂ)^(-z)) + A ((4+k:ℕ):ℂ) z := by
  induction k with
  | zero =>
    norm_num [start,Finset.sum_range_succ,Complex.zero_cpow (neg_ne_zero.mpr hz)]
  | succ k ih =>
    rw [Finset.sum_range_succ,←add_assoc,ih,Nat.add_succ,Finset.sum_range_succ]
    simp only [step,Nat.cast_succ]
    ring

lemma right (z : ℂ) (hd : z ∈ disk) (hz : 1 < z.re) :
    start z + total z = riemannZeta₁ z := by
  have hz0 : z ≠ 0 := by intro h;rw [h,zero_re] at hz;linarith
  have hz1 : z ≠ 1 := by intro h;rw [h,one_re] at hz;linarith
  have su : Summable (fun k : ℕ => step (4+k) z) :=
    Summable.of_norm_bounded (wsum.1.mul_left 2) fun k => major k z hd
  have sg : Tendsto (fun k : ℕ => start z + ∑ j ∈ Finset.range k, step (4+j) z)
      atTop (𝓝 (start z + total z)) := tendsto_const_nhds.add su.hasSum.tendsto_sum_nat
  simp_rw [join z hz0] at sg
  have top : Tendsto (fun k : ℕ => 4+k) atTop atTop :=
    (tendsto_add_atTop_nat 4).congr fun n => add_comm n 4
  have vanish (w : ℂ) (hw : w.re < 0) :
      Tendsto (fun k : ℕ => ((4+k:ℕ):ℂ)^w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e (k : ℕ) := Complex.norm_natCast_cpow_of_pos (show 0 < 4+k by omega) w
    simp_rw [e]
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < -w.re)).comp
      (tendsto_natCast_atTop_atTop.comp top)).congr (by intro m;simp)
  have va : Tendsto (fun k : ℕ => A ((4+k:ℕ):ℂ) z) atTop (𝓝 0) := by
    have a := vanish (1-z) (by simp;linarith)
    have b := (vanish (-z) (by simp;linarith)).const_mul (1/2:ℂ)
    have c := (vanish (-z-1) (by simp;linarith)).const_mul (1/12*R1 z)
    have d := (vanish (-z-3) (by simp;linarith)).const_mul (1/720*R3 z)
    have e := (vanish (-z-5) (by simp;linarith)).const_mul (1/30240*R5 z)
    have f := (vanish (-z-7) (by simp;linarith)).const_mul (1/1209600*R7 z)
    simpa only [mul_zero,add_zero,sub_zero] using!
      a.add (((((b.add c).sub d).add e).sub f).const_mul (z-1))
  have dir : HasSum (fun n : ℕ => (n:ℂ)^(-z)) (riemannZeta z) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hz]
    simpa only [Complex.cpow_neg,one_div] using (Complex.summable_one_div_nat_cpow.mpr hz).hasSum
  have lim := ((dir.tendsto_sum_nat.comp top).const_mul (z-1)).add va
  apply (tendsto_nhds_unique sg lim).trans
  rw [add_zero,riemannZeta_eq_inv_sub_mul hz1,mul_inv_cancel_left₀ (sub_ne_zero.mpr hz1)]

lemma identity (z : ℂ) (hz : z ∈ disk) : start z + total z = riemannZeta₁ z := by
  have m : (5/4:ℂ) ∈ disk := by
    norm_num [disk,mem_ball,dist_eq_norm,show (5/4-1/4:ℂ) = 1 by norm_num]
  have u : 1 < (5/4:ℂ).re := by norm_num
  have open1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  apply analytic.eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ riemannZeta₁ disk from fun w _ => differentiable_riemannZeta₁.analyticAt w)
    (convex_ball _ _).isPreconnected m _ hz
  exact Filter.eventually_of_mem (inter_mem (isOpen_ball.mem_nhds m) (open1.mem_nhds u))
    fun y hy => right y hy.1 hy.2

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

def T (q : ℝ) (z : ℂ) := ∑ m ∈ Finset.range 18, (-(q:ℂ)*z)^m / (m.factorial:ℂ)

def q2 : ℝ := 69314718056/10^11
def q3 : ℝ := 109861228867/10^11

lemma q2_near : |Real.log 2-q2| ≤ 2/10^10 := by
  have g := abs_le.mp Real.log_two_near_10
  unfold q2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma approx_pow {z : ℂ} (hz : ‖z‖ ≤ 5/4)
    {n q : ℝ} (hn : 0 < n) (hq : |q| ≤ 3/2) (err : |Real.log n-q| ≤ 1/10^9) :
    ‖(n:ℂ)^(-z) - T q z‖ ≤ 4/10^8 := by
  let u : ℂ := -(q:ℂ)*z
  let d : ℂ := -((Real.log n-q:ℝ):ℂ)*z
  have uh : ‖u‖ ≤ 2 := by
    unfold u
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hq hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have dh : ‖d‖ ≤ 2/10^9 := by
    unfold d
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul err hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 : ‖Complex.exp u‖ ≤ 9 := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply (Real.exp_le_exp.mpr uh).trans
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have h2 : ‖Complex.exp d-1‖ ≤ 4/10^9 :=
    (Complex.norm_exp_sub_one_le (by linarith : ‖d‖ ≤ 1)).trans (by linarith)
  have eq : (n:ℂ)^(-z) - Complex.exp u = Complex.exp u*(Complex.exp d-1) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
      ←Complex.ofReal_log hn.le,mul_sub,←Complex.exp_add,mul_one]
    congr 2
    unfold u d
    push_cast
    ring
  have small : ‖Complex.exp u - T q z‖ ≤ 1/10^9 := by
    apply (Complex.exp_bound' (x := u) (n := 18) (by norm_num;linarith)).trans
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) uh 18) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans
    norm_num [Nat.factorial]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp u) _).trans
  rw [eq,norm_mul]
  exact (add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) small).trans (by norm_num)

lemma approx_three {z : ℂ} (hz : ‖z‖ ≤ 5/4) :
    ‖(2:ℂ)^(-z)-T q2 z‖ ≤ 4/10^8 ∧ ‖(3:ℂ)^(-z)-T q3 z‖ ≤ 4/10^8 ∧
    ‖(4:ℂ)^(-z)-T (2*q2) z‖ ≤ 4/10^8 := by
  have l := abs_le.mp q2_near
  have m := abs_le.mp Real.log_three_near_10
  have g : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  have e : |Real.log 4-2*q2| ≤ 1/10^9 := abs_le.mpr ⟨by linarith,by linarith⟩
  have f : |Real.log 3-q3| ≤ 1/10^9 := by unfold q3;norm_num;rw [abs_le];constructor <;> linarith
  refine ⟨?_,?_,?_⟩
  · simpa using approx_pow hz (by norm_num : (0:ℝ)<2) (by norm_num [q2] : |q2| ≤ 3/2)
      (q2_near.trans (by norm_num))
  · simpa using approx_pow hz (by norm_num : (0:ℝ)<3) (by norm_num [q3]) f
  · simpa using approx_pow hz (by norm_num : (0:ℝ)<4) (by norm_num [q2]) e

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

def P (z : ℂ) : ℂ :=
  let u := z - 1/4
  (5200549281/10000000000) + (396663137/5000000000)*u + (-9305593/2500000000)*u^2 + (-6660909/10000000000)*u^3 + (1171451/10000000000)*u^4 + (-1149/312500000)*u^5 + (-2543/2500000000)*u^6 + (1553/10000000000)*u^7

lemma horner {z : ℂ} (hz : ‖z‖ ≤ 5/4) (a : ℝ) {w : ℂ} {b : ℝ} (hw : ‖w‖ ≤ b) :
    ‖(a:ℂ)+z*w‖ ≤ |a|+5/4*b := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  gcongr

def D (z : ℂ) : ℂ :=
    (((7/2):ℝ):ℂ) + z*(
    (((39570883/82575360):ℝ):ℂ) + z*(
    (((14760403/707788800):ℝ):ℂ) + z*(
    (((-8507/198180864):ℝ):ℂ) + z*(
    (((-138323/6606028800):ℝ):ℂ) + z*(
    (((13/49545216):ℝ):ℂ) + z*(
    (((9/367001600):ℝ):ℂ) + z*(
    (((-1/990904320):ℝ):ℂ) + z*(
    (((-1/19818086400):ℝ):ℂ)))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
lemma D_bound {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖D z‖ ≤ 5 := by
  have a : ‖(((-1/19818086400):ℝ):ℂ)‖ ≤ |(-1/19818086400)| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have a7 := horner hz (-1/990904320) a
  have a6 := horner hz (9/367001600) a7
  have a5 := horner hz (13/49545216) a6
  have a4 := horner hz (-138323/6606028800) a5
  have a3 := horner hz (-8507/198180864) a4
  have a2 := horner hz (14760403/707788800) a3
  have a1 := horner hz (39570883/82575360) a2
  have a0 := horner hz (7/2) a1
  exact a0.trans (by norm_num)


end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

def c0 (z : ℂ) := (((4287/163840000000000):ℝ):ℂ) + z*(
    (((145006831/51609600000000000):ℝ):ℂ) + z*(
    (((13830131568426599/15120000000000000000000000):ℝ):ℂ) + z*(
    (((-70425415031012846815811557/18000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((78614221995559285693485258050047819739/50400000000000000000000000000000000000000000000):ℝ):ℂ)))))
lemma b0 {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖c0 z * z^0‖ ≤ (16417246494/10^18)*(5/4)^0 := by
  rw [norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  have a : ‖(((78614221995559285693485258050047819739/50400000000000000000000000000000000000000000000):ℝ):ℂ)‖ ≤ |(78614221995559285693485258050047819739/50400000000000000000000000000000000000000000000)| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have a3 := horner hz (-70425415031012846815811557/18000000000000000000000000000000000) a
  have a2 := horner hz (13830131568426599/15120000000000000000000000) a3
  have a1 := horner hz (145006831/51609600000000000) a2
  have a0 := horner hz (4287/163840000000000) a1
  unfold c0
  exact a0.trans (by norm_num)

def c5 (z : ℂ) := (((-1732468950375207570282256046610125764550686770907481/226800000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((39884948981101501604750254422316617811783835843436568472992757/2160000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((-115903649394677451677925436903035247993029308271166432904271295347960969821/4536000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((1454855949386231434742452290498512592512911022129054227286141395843146443720518726442531/76204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((-1369472173114553468220648408674289246064204393891596740469954598484810787418878494152367514303347/282240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)))))
lemma b5 {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖c5 z * z^5‖ ≤ (119779205238/10^18)*(5/4)^5 := by
  rw [norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  have a : ‖(((-1369472173114553468220648408674289246064204393891596740469954598484810787418878494152367514303347/282240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)‖ ≤ |(-1369472173114553468220648408674289246064204393891596740469954598484810787418878494152367514303347/282240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have a3 := horner hz (1454855949386231434742452290498512592512911022129054227286141395843146443720518726442531/76204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a
  have a2 := horner hz (-115903649394677451677925436903035247993029308271166432904271295347960969821/4536000000000000000000000000000000000000000000000000000000000000000000000000000000) a3
  have a1 := horner hz (39884948981101501604750254422316617811783835843436568472992757/2160000000000000000000000000000000000000000000000000000000000000000000) a2
  have a0 := horner hz (-1732468950375207570282256046610125764550686770907481/226800000000000000000000000000000000000000000000000000000000) a1
  unfold c5
  exact a0.trans (by norm_num)

def c10 (z : ℂ) := (((-3466910755695979583405172561942198787288782186623419681451737953937565190308183327046683627543647285141683569/3265920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((12011925906190785681360445660403053916252055477650202386888400814580519722728491975551019247493011014451268260193579404559/75442752000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((-94159041229717757781695549065493614420651912822959641674274080179675405325376984138106337367303434580255912669786196142202204922821/10059033600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((-206991155338929157325707504847211301221099891837733959587722470083393850595061308142673037666425886808751825109550333744727021188926443157447/1868106240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((1711677458711002442384461922170477338671290917804827612695322206059185135553122051171421831346918704507256810794565141575028661345139975215509129414928573/23538138624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)))))
lemma b10 {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖c10 z * z^10‖ ≤ (1275585662/10^18)*(5/4)^10 := by
  rw [norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  have a : ‖(((1711677458711002442384461922170477338671290917804827612695322206059185135553122051171421831346918704507256810794565141575028661345139975215509129414928573/23538138624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)‖ ≤ |(1711677458711002442384461922170477338671290917804827612695322206059185135553122051171421831346918704507256810794565141575028661345139975215509129414928573/23538138624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have a3 := horner hz (-206991155338929157325707504847211301221099891837733959587722470083393850595061308142673037666425886808751825109550333744727021188926443157447/1868106240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a
  have a2 := horner hz (-94159041229717757781695549065493614420651912822959641674274080179675405325376984138106337367303434580255912669786196142202204922821/10059033600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a3
  have a1 := horner hz (12011925906190785681360445660403053916252055477650202386888400814580519722728491975551019247493011014451268260193579404559/75442752000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a2
  have a0 := horner hz (-3466910755695979583405172561942198787288782186623419681451737953937565190308183327046683627543647285141683569/3265920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a1
  unfold c10
  exact a0.trans (by norm_num)

def c15 (z : ℂ) := (((-189356746675717029782003556661458785558037564833668873300568692319321388740446776360949971045700197342389846605276777914054858583830281029017408393143261589586717049/27461161728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((38297676233494818663979072106247663681544950855985655665347210322323326952132225965335419563809329804846999927873225277932870577795829986494201051906266822375613834757870871297/131813576294400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((60289983304604585410794077626453729698052829491304207042138332255051156067733076177491307777481214344453814796971699361998378797087600631252553489264547780554882608957141280373588123989/7387354275840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((-1525046340062942182699795198040923885077579373389035666989221634255556599058180894856938918439339123337281847704966576676589425839995793977822886970356837670427116742247502899492234344197823/7835072716800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((-3620401801995691842738825221367203179278542172452985916464793952531835249294933644059050140351087606889315892755349554690647801670888334820416720755461379001908225955150467157/270170708972727879881858825683593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)))))
lemma b15 {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖c15 z * z^15‖ ≤ (420151/10^18)*(5/4)^15 := by
  rw [norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  have a : ‖(((-3620401801995691842738825221367203179278542172452985916464793952531835249294933644059050140351087606889315892755349554690647801670888334820416720755461379001908225955150467157/270170708972727879881858825683593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)‖ ≤ |(-3620401801995691842738825221367203179278542172452985916464793952531835249294933644059050140351087606889315892755349554690647801670888334820416720755461379001908225955150467157/270170708972727879881858825683593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have a3 := horner hz (-1525046340062942182699795198040923885077579373389035666989221634255556599058180894856938918439339123337281847704966576676589425839995793977822886970356837670427116742247502899492234344197823/7835072716800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a
  have a2 := horner hz (60289983304604585410794077626453729698052829491304207042138332255051156067733076177491307777481214344453814796971699361998378797087600631252553489264547780554882608957141280373588123989/7387354275840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a3
  have a1 := horner hz (38297676233494818663979072106247663681544950855985655665347210322323326952132225965335419563809329804846999927873225277932870577795829986494201051906266822375613834757870871297/131813576294400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a2
  have a0 := horner hz (-189356746675717029782003556661458785558037564833668873300568692319321388740446776360949971045700197342389846605276777914054858583830281029017408393143261589586717049/27461161728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a1
  unfold c15
  exact a0.trans (by norm_num)

def c20 (z : ℂ) := (((-3589021988944420137981381183316187373704229034921064360641080117108931852828578359035067720280606137388911543758988482519287226761267071941325607026960861435537533974385099/24124334013322368264198303222656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((10059425290780762205455118552144157732423279027818561039639191770201773665060191279028023781759710656276641558069010217598334190286853374858903308122422971202395229976188931/696300019626505672931671142578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((14996217036225357026412038462926071385982050257225566777154011810708023784423427751844587657939996246173349120061513154332129074885302530196986353424519741947719549243853/199025755609909538179636001586914062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((-2577048850343718240874065707549222827139325193858190388251564547225966640680868522128022061290440913960803965662249904830030792956292399877045296842497321357027175452498551/119415453365945722907781600952148437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ) + z*(
    (((23000299859313877915856204275217742333369924072002596595906829441891131610968543961644336849506900519907792005066989086854640507535586972605798490449925400576112707231/81235002289758995175361633300781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)))))
lemma b20 {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖c20 z * z^20‖ ≤ (167/10^18)*(5/4)^20 := by
  rw [norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  have a : ‖(((23000299859313877915856204275217742333369924072002596595906829441891131610968543961644336849506900519907792005066989086854640507535586972605798490449925400576112707231/81235002289758995175361633300781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)‖ ≤ |(23000299859313877915856204275217742333369924072002596595906829441891131610968543961644336849506900519907792005066989086854640507535586972605798490449925400576112707231/81235002289758995175361633300781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have a3 := horner hz (-2577048850343718240874065707549222827139325193858190388251564547225966640680868522128022061290440913960803965662249904830030792956292399877045296842497321357027175452498551/119415453365945722907781600952148437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a
  have a2 := horner hz (14996217036225357026412038462926071385982050257225566777154011810708023784423427751844587657939996246173349120061513154332129074885302530196986353424519741947719549243853/199025755609909538179636001586914062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a3
  have a1 := horner hz (10059425290780762205455118552144157732423279027818561039639191770201773665060191279028023781759710656276641558069010217598334190286853374858903308122422971202395229976188931/696300019626505672931671142578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a2
  have a0 := horner hz (-3589021988944420137981381183316187373704229034921064360641080117108931852828578359035067720280606137388911543758988482519287226761267071941325607026960861435537533974385099/24124334013322368264198303222656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) a1
  unfold c20
  exact a0.trans (by norm_num)

def c25 (_z : ℂ) := (((8739831483720385579794586246785699441009241002326694449758809174711907796535879943117986202788860324091774498218511605311031821775523176349958902042396592853193880462957/238830906731891445815563201904296875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)
lemma b25 {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖c25 z * z^25‖ ≤ (1/10^18)*(5/4)^25 := by
  rw [norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  have a : ‖(((8739831483720385579794586246785699441009241002326694449758809174711907796535879943117986202788860324091774498218511605311031821775523176349958902042396592853193880462957/238830906731891445815563201904296875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000):ℝ):ℂ)‖ ≤ |(8739831483720385579794586246785699441009241002326694449758809174711907796535879943117986202788860324091774498218511605311031821775523176349958902042396592853193880462957/238830906731891445815563201904296875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)| := by rw [Complex.norm_real,Real.norm_eq_abs]
  unfold c25
  exact a.trans (by norm_num)

def residual (z : ℂ) := c0 z * z^0 + c5 z * z^5 + c10 z * z^10 + c15 z * z^15 + c20 z * z^20 + c25 z * z^25

lemma cat {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x+y‖ ≤ a+b :=
  (norm_add_le _ _).trans (add_le_add hx hy)

lemma residual_bound {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖residual z‖ ≤ 1/10^6 := by
  unfold residual
  exact (cat (cat (cat (cat (cat (b0 hz) (b5 hz)) (b10 hz)) (b15 hz)) (b20 hz)) (b25 hz)).trans
    (by norm_num)

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

lemma decomp (z : ℂ) :
    start z = (z-1)*(1+(2:ℂ)^(-z)+(3:ℂ)^(-z)) + D z * (4:ℂ)^(-z) := by
  have n : (4:ℂ) ≠ 0 := by norm_num
  have aux (m : ℕ) : (4:ℂ)^(-z-(m:ℂ)) = (4:ℂ)^(-z)/4^m := by
    rw [Complex.cpow_sub _ _ n, Complex.cpow_natCast]
  have e1 := aux 1
  have e3 := aux 3
  have e5 := aux 5
  have e7 := aux 7
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at e1 e3 e5 e7
  unfold start A
  rw [e1,e3,e5,e7,Complex.cpow_sub _ _ n,Complex.cpow_one,Complex.cpow_neg (4:ℂ) z]
  simp only [D,R7,R6,R5,R4,R3,R2,R1]
  push_cast
  ring


end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 5000 in
lemma exact_residual (z : ℂ) :
    (z-1)*(1+T q2 z+T q3 z) + D z*T (2*q2) z - 1 - (z-1)*P z = residual z := by
  simp only [T,D,q2,q3,P,residual,c0,c5,c10,c15,c20,c25,Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_succ,Nat.factorial_zero]
  push_cast
  ring

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

lemma trial {z : ℂ} (hz : ‖z‖ ≤ 5/4) :
    ‖start z - 1 - (z-1)*P z‖ ≤ 2/10^6 := by
  obtain ⟨a,b,c⟩ := approx_three hz
  have d := D_bound hz
  have z1 : ‖z-1‖ ≤ 3 := (norm_sub_le z 1).trans (by rw [norm_one];linarith)
  have eq : start z - 1 - (z-1)*P z = residual z +
      ((z-1)*(((2:ℂ)^(-z)-T q2 z)+((3:ℂ)^(-z)-T q3 z)) +
        D z * ((4:ℂ)^(-z)-T (2*q2) z)) := by
    rw [decomp,←exact_residual]
    ring
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (residual_bound hz) (norm_add_le _ _)).trans
  rw [norm_mul,norm_mul]
  have e := (norm_add_le _ _).trans (add_le_add a b)
  have l := mul_le_mul z1 e (norm_nonneg _) (by norm_num)
  have m := mul_le_mul d c (norm_nonneg _) (by norm_num)
  linarith only [l,m]

def Q (z : ℂ) := let u := z-1/4
                 (5200549281/10000000000:ℂ) + (396663137/5000000000)*u -
                 (9305593/2500000000)*u^2 - (6660909/10000000000)*u^3 +
                 (1171451/10000000000)*u^4

lemma diff_PQ {z : ℂ} (h : ‖z-1/4‖ = 1) : ‖P z - Q z‖ ≤ 5/10^6 := by
  have e : P z - Q z = (-1149/312500000)*(z-1/4)^5 +
      ((-2543/2500000000)*(z-1/4)^6 + (1553/10000000000)*(z-1/4)^7) := by
    unfold P Q
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  apply (add_le_add le_rfl (norm_add_le _ _)).trans
  simp only [norm_mul,norm_pow,h,norm_div,norm_neg,one_pow,mul_one]
  norm_num

def H (z : ℂ) := dslope riemannZeta₁ 1 z - Q z

lemma dH : Differentiable ℂ H := by
  have h : Differentiable ℂ (dslope riemannZeta₁ 1) := by
    rw [←differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
    exact differentiable_riemannZeta₁.differentiableOn
  exact h.sub (show Differentiable ℂ Q by unfold Q;fun_prop)

lemma H_eq (z : ℂ) (hz : z ≠ 1) :
    H z = riemannZeta z - 1/(z-1) - Q z := by
  rw [H,dslope_of_ne _ hz,slope_def_field,riemannZeta₁_one,sub_div,riemannZeta_eq_inv_sub_mul hz]
  rw [div_eq_inv_mul]

lemma sph (z : ℂ) (h : ‖z-1/4‖ = 1) : ‖H z‖ ≤ 21/10^6 := by
  have a : z ∈ disk := by rw [disk,mem_ball,dist_eq_norm,h];norm_num
  have b : ‖z‖ ≤ 5/4 := by
    have t := norm_le_norm_sub_add z (1/4)
    rw [h] at t
    norm_num at t
    linarith
  have z1 : 1/4 ≤ ‖z-1‖ := by
    have c := norm_sub_le_norm_sub_add_norm_sub z 1 (1/4)
    rw [h,show (1-1/4:ℂ)=3/4 by norm_num] at c
    norm_num at c
    linarith
  have pp : 0 < ‖z-1‖ := by linarith
  have ne := norm_pos_iff.mp pp
  have eq : H z = ((start z-1-(z-1)*P z)+total z)/(z-1)+(P z-Q z) := by
    rw [H,dslope_of_ne _ (sub_ne_zero.mp ne),slope_def_field,riemannZeta₁_one,←identity z a]
    field_simp
    ring
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_div]
  apply (add_le_add _ (diff_PQ h)).trans (show 16/10^6 + 5/10^6 ≤ (21:ℝ)/10^6 by norm_num)
  rw [div_le_iff₀ pp]
  apply (norm_add_le _ _).trans
  linarith only [trial b,total_le (boundDisk a).1 b,z1]

lemma small (z : ℂ) (h : ‖z-1/4‖ ≤ 1) : ‖H z‖ ≤ 21/10^6 := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (1/4:ℂ)) (r := 1)) dH.diffContOnCl
  · rw [frontier_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    intro w hw
    rw [mem_sphere,dist_eq_norm] at hw
    exact sph w hw
  · rwa [closure_ball _ (by norm_num : (1:ℝ) ≠ 0),mem_closedBall,dist_eq_norm]

lemma dsmall (z : ℂ) (h : ‖z-1/4‖ ≤ 4/5) : ‖deriv H z‖ ≤ 0.00015 := by
  apply le_trans _ (show (21/10^6:ℝ)/(1/5) ≤ 0.00015 by norm_num)
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) dH.diffContOnCl
  intro w hw
  rw [mem_sphere,dist_eq_norm] at hw
  exact small w ((norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by linarith))

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter OMA.S_mo_196581
open scoped Topology ComplexConjugate
noncomputable section

lemma vertical (u : ℂ) (h : u.re = 0) : value u = 0 := by
  have eq : 1/4-u = conj (1/4+u) := by apply Complex.ext <;> norm_num [h]
  rw [value, eq,riemannZeta_conj,sub_re,conj_re,sub_self]

lemma dd (u : ℂ) :
    denom u = normSq (u-3/4)*normSq (-u-3/4) := by
  norm_num [denom,shift,normSq_apply]
  ring

lemma dp {u : ℂ} (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) : 0 < denom u := by
  rw [dd]
  exact mul_pos (normSq_pos.mpr (sub_ne_zero.mpr hp))
    (normSq_pos.mpr (sub_ne_zero.mpr (by intro e;apply hm;simpa using congrArg Neg.neg e)))

lemma polar {u : ℂ} (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) :
    denom u * (1/(1/4+u-1) - 1/(1/4-u-1) : ℂ).re = 2*u.re*shift u := by
  have e : normSq (u-3/4) ≠ 0 := left_ne_zero_of_mul ((dd u) ▸ (dp hp hm).ne' :
    normSq (u-3/4)*normSq (-u-3/4) ≠ 0)
  have f : normSq (-u-3/4) ≠ 0 := right_ne_zero_of_mul ((dd u) ▸ (dp hp hm).ne' :
    normSq (u-3/4)*normSq (-u-3/4) ≠ 0)
  rw [show 1/4+u-1=u-3/4 by ring,show 1/4-u-1= -u-3/4 by ring,
    dd,sub_re,one_div,one_div,Complex.inv_re,Complex.inv_re]
  have alg (a b x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : a*b*(x/a-y/b) = b*x-a*y := by field_simp
  rw [alg _ _ _ _ e f]
  norm_num [normSq_apply,shift]
  ring

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter OMA.S_mo_196581
open scoped Topology ComplexConjugate
noncomputable section

def coeff (u : ℂ) : ℝ := 0.0793326274 - 0.0006660909 * (u.re^2 - 3*u.im^2)

lemma poly (u : ℂ) :
    (Q (1/4+u) - Q (1/4-conj u)).re = 2*u.re*coeff u := by
  simp only [Q,add_sub_cancel_left,sub_right_comm (1/4:ℂ) (conj u),sub_self,zero_sub]
  norm_num [pow_succ,coeff,Complex.mul_re,Complex.mul_im]
  ring

lemma gap_len (u : ℂ) : ‖(1/4+u)-(1/4-conj u)‖ = |2*u.re| := by
  have e : (1/4+u)-(1/4-conj u) = ((2*u.re:ℝ):ℂ) := by
    apply Complex.ext <;> norm_num; ring
  rw [e,Complex.norm_real,Real.norm_eq_abs]

lemma gap {u : ℂ} (hu : ‖u‖ ≤ 4/5) :
    |(H (1/4+u) - H (1/4-conj u)).re| ≤ 0.00015 * |2*u.re| := by
  have ma : 1/4+u ∈ closedBall (1/4:ℂ) (4/5) := by
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have mb : 1/4-conj u ∈ closedBall (1/4:ℂ) (4/5) := by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    simpa using hu
  have a := (convex_closedBall (1/4:ℂ) (4/5)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => dH z) (fun z hz => dsmall z (by rwa [mem_closedBall,dist_eq_norm] at hz)) mb ma
  rw [gap_len] at a
  exact (abs_re_le_norm _).trans a

lemma expansion {u : ℂ} (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) :
    denom u * value u =
      2*u.re*(shift u+coeff u*denom u) + denom u*(H (1/4+u)-H (1/4-conj u)).re := by
  have e1 : 1/4+u ≠ 1 := by intro h;apply hp;linear_combination h
  have e2 : 1/4-u ≠ 1 := by intro h;apply hm;linear_combination -h
  have e3 : 1/4-conj u = conj (1/4-u) := by apply Complex.ext <;> norm_num
  have e4 : 1/4-conj u ≠ 1 := by
    rw [e3]
    intro y
    apply e2
    simpa only [starRingEnd_apply,star_star,star_one] using congrArg (starRingEnd ℂ) y
  rw [H_eq _ e1,H_eq _ e4]
  have a := polar hp hm
  have b := poly u
  rw [sub_re] at a b
  have e5 : riemannZeta (1/4-conj u) = conj (riemannZeta (1/4-u)) := by
    rw [e3,riemannZeta_conj]
  have e6 : 1/(1/4-conj u-1) = conj (1/(1/4-u-1)) := by rw [map_div₀,map_one,map_sub,map_one,←e3]
  simp only [value,e5,e6,sub_re,conj_re]
  linear_combination a + denom u*b

lemma estimate {u : ℂ} (hu : ‖u‖ ≤ 4/5) (hx : u.re ≠ 0) (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) :
    |denom u * value u / (2*u.re) - model u| ≤ 0.00015 * denom u := by
  have ne : 2*u.re ≠ 0 := mul_ne_zero two_ne_zero hx
  have g := gap hu
  have eq : model u = shift u + coeff u * denom u := rfl
  rw [eq,expansion hp hm,add_div,mul_div_cancel_left₀ _ ne,add_sub_cancel_left,abs_div,
    abs_mul,abs_of_pos (dp hp hm),div_le_iff₀ (abs_pos.mpr ne)]
  exact (mul_le_mul_of_nonneg_left g (dp hp hm).le).trans_eq (by ring)

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter OMA.S_mo_196581
open scoped Topology ComplexConjugate
noncomputable section

lemma sqz (u : ℂ) : u.re^2 + u.im^2 = ‖u‖^2 := by
  rw [Complex.sq_norm,normSq_apply,sq,sq]

def test (u : ℂ) := denom u * value u / (2*u.re)

lemma bracket {u : ℂ} (hu : ‖u‖ ≤ 4/5) (hx : u.re ≠ 0) (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) :
    shift u + 0.0787 * denom u < test u ∧ test u < shift u + 0.081 * denom u := by
  have b := abs_le.mp (estimate hu hx hp hm)
  change -(0.00015 * denom u) ≤ test u - (shift u + coeff u*denom u) ∧
    test u - (shift u + coeff u*denom u) ≤ 0.00015 * denom u at b
  have s := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [←sqz] at s
  have l : 0.0787+0.00015 < coeff u := by unfold coeff; linarith [sq_nonneg u.im]
  have r : coeff u < 0.081-0.00015 := by unfold coeff; linarith [sq_nonneg u.re]
  exact ⟨by linarith [mul_lt_mul_of_pos_right l (dp hp hm)],
    by linarith [mul_lt_mul_of_pos_right r (dp hp hm)]⟩

lemma band_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (l : x+y-9/16 + 0.0787*((x+y-9/16)^2+9/4*y) < 0)
    (r : 0 < x+y-9/16 + 0.081*((x+y-9/16)^2+9/4*y)) :
    x + 1.176*y < 9/16 ∧ 9/16 < x + 1.185*y := by
  let a := 9/16-x-y
  have i : 0.0787*(a^2+9/4*y) < a := by unfold a;linarith
  have j : a < 0.081*(a^2+9/4*y) := by unfold a;linarith
  have ap : 0 < a := by linarith [sq_nonneg a]
  have aj : a+y ≤ 9/16 := by unfold a;linarith
  have e : a^2 ≤ 9/16*a := by nlinarith
  have z : a ≤ 0.104 := by linarith
  have k : a^2 ≤ 0.104*a := by nlinarith
  have q : 0.176*y < a := by linarith [sq_nonneg a]
  have p : a < 0.185*y := by linarith
  unfold a at q p
  constructor <;> linarith

lemma located {u : ℂ} (hu : ‖u‖ ≤ 4/5) (hx : u.re ≠ 0) (hp : u ≠ 3/4) (hm : u ≠ -(3/4))
    (h : value u = 0) : band u := by
  have b := bracket hu hx hp hm
  rw [test,h,mul_zero,zero_div] at b
  exact band_aux (sq_nonneg _) (sq_nonneg _) b.1 b.2

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter OMA.S_mo_196581
open scoped Topology ComplexConjugate
noncomputable section

lemma test_cont {u : ℂ} (hx : u.re ≠ 0) (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) :
    ContinuousAt test u := by
  have e1 : 1/4+u ≠ 1 := by intro h;apply hp;linear_combination h
  have e2 : 1/4-u ≠ 1 := by intro h;apply hm;linear_combination -h
  have a : ContinuousAt (fun v : ℂ => riemannZeta (1/4+v)) u :=
    (differentiableAt_riemannZeta e1).continuousAt.comp
      (show ContinuousAt (fun v : ℂ => 1/4+v) u by fun_prop)
  have b : ContinuousAt (fun v : ℂ => riemannZeta (1/4-v)) u :=
    (differentiableAt_riemannZeta e2).continuousAt.comp
      (show ContinuousAt (fun v : ℂ => 1/4-v) u by fun_prop)
  have c : ContinuousAt value u := continuous_re.continuousAt.comp (a.sub b)
  have d : ContinuousAt denom u := by unfold denom shift;fun_prop
  exact (d.mul c).div (show ContinuousAt (fun v : ℂ => 2*v.re) u by fun_prop)
    (mul_ne_zero two_ne_zero hx)

lemma inner {u : ℂ} (hu : ‖u‖ = 2/3) (hx : u.re ≠ 0) (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) :
    test u ≤ 0 := by
  apply (bracket (by linarith : ‖u‖ ≤ 4/5) hx hp hm).2.le.trans
  have h : shift u = (2/3)^2-9/16 := by rw [shift,sqz,hu]
  rw [denom,h]
  have m := sqz u
  rw [hu] at m
  linarith [sq_nonneg u.re]

lemma outer {u : ℂ} (hu : ‖u‖ = 3/4) (hx : u.re ≠ 0) (hp : u ≠ 3/4) (hm : u ≠ -(3/4)) :
    0 ≤ test u := by
  apply le_trans _ (bracket (by linarith : ‖u‖ ≤ 4/5) hx hp hm).1.le
  rw [shift,sqz,hu]
  linarith [dp hp hm]

lemma ray (v : ℂ) (hv : ‖v‖ = 1) (hx : v.re ≠ 0) (hy : v.im ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 3/4 ∧ band (r • v) ∧ value (r • v) = 0 := by
  have rgood (r : ℝ) (hr : 0 < r) :
      ‖r • v‖ = r ∧ (r • v).re ≠ 0 ∧ (r • v) ≠ 3/4 ∧ (r • v) ≠ -(3/4) := by
    have a : (r • v).im ≠ 0 := by rw [smul_im,smul_eq_mul]; exact mul_ne_zero hr.ne' hy
    refine ⟨by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hr.le],
      by rw [smul_re,smul_eq_mul]; exact mul_ne_zero hr.ne' hx,?_,?_⟩
    · intro e;apply a;rw [e];norm_num
    · intro e;apply a;rw [e];norm_num
  have cont : ContinuousOn (fun r : ℝ => test (r • v)) (Icc (2/3) (3/4)) := by
    intro r hr
    obtain ⟨_,x,p,m⟩ := rgood r (by linarith [hr.1])
    exact ((test_cont x p m).comp (f := fun r : ℝ => r • v)
      (show ContinuousAt (fun r : ℝ => r • v) r by fun_prop)).continuousWithinAt
  obtain ⟨l,lx,lp,lm⟩ := rgood (2/3) (by norm_num)
  obtain ⟨j,jx,jp,jm⟩ := rgood (3/4) (by norm_num)
  obtain ⟨r,hr,h⟩ := intermediate_value_Icc (by norm_num : (2:ℝ)/3 ≤ 3/4)
    cont (show (0:ℝ) ∈ Icc _ _ from ⟨inner l lx lp lm,outer j jx jp jm⟩)
  have rp : 0 < r := by linarith [hr.1]
  obtain ⟨u,x,p,m⟩ := rgood r rp
  change test (r • v) = 0 at h
  rw [test,div_eq_zero_iff] at h
  have a := (mul_eq_zero.mp (h.resolve_right (mul_ne_zero two_ne_zero x))).resolve_left (dp p m).ne'
  exact ⟨r,rp,hr.2,located (by linarith [hr.2] : ‖r • v‖ ≤ 4/5) x p m a,a⟩

end
end ZetaOval

namespace ZetaOval
open Complex Metric Set Filter OMA.S_mo_196581
open scoped Topology ComplexConjugate
noncomputable section

lemma miss : ∃ X : ℝ, 1.99 < X ∧ X < 2 ∧ fit X 0 = 0 ∧ value (((X:ℂ)-1/2)/2) ≠ 0 := by
  have c : ContinuousOn (fun X => fit X 0) (Icc 1.99 2) := by unfold fit;fun_prop
  obtain ⟨X,hx,h⟩ := intermediate_value_Icc (by norm_num : (1.99:ℝ) ≤ 2)
    c (show (0:ℝ) ∈ Icc _ _ from ⟨by norm_num [fit],by norm_num [fit]⟩)
  change fit X 0 = 0 at h
  have lo : 1.99 < X := hx.1.lt_of_ne (by intro e;rw [←e] at h;norm_num [fit] at h)
  have hi : X < 2 := hx.2.lt_of_ne (by intro e;rw [e] at h;norm_num [fit] at h)
  refine ⟨X,lo,hi,h,?_⟩
  let u := ((X:ℂ)-1/2)/2
  have r : u.re = (X-1/2)/2 := by norm_num [u]
  have i : u.im = 0 := by norm_num [u]
  have t : ‖u‖ ≤ 4/5 := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [r,i,abs_zero,abs_of_pos (by linarith : (0:ℝ)<(X-1/2)/2)]
    linarith
  have a : u.re ≠ 0 := by linarith
  have p : u ≠ 3/4 := by intro e;rw [e] at r;norm_num at r;linarith
  have m : u ≠ -(3/4) := by intro e;rw [e] at r;norm_num at r;linarith
  intro e
  have b := located t a p m e
  rw [band,i] at b
  linarith

end
end ZetaOval

theorem OMA.solution : type_of% @OMA.S_mo_196581.main := by
  exact ⟨ZetaOval.vertical,fun _ hu hx hp hm =>
    ⟨ZetaOval.estimate hu hx hp hm,ZetaOval.located hu hx hp hm⟩, ZetaOval.ray, ZetaOval.miss⟩
