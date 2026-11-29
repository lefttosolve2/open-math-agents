import OMAStatements.S_oeis_a144014

-- Credit: @minimumnz
/-
DONE: Written proof of Kotesovec's A144014 asymptotic with a further correction. Write A'=1+z A^4, A(0)=1. All Taylor coefficients are nonnegative by the coefficient recurrence, and the constant and linear coefficients are both one. On the positive real axis put w=1/A and invert to get x'(w)=-w^2/(x+w^4), x(1)=0. This equation is regular from w=1 to w=0: x increases as w decreases, and after any initial step x is bounded below by a positive constant, so its derivative stays bounded. Put r=x(0)>0. The analytic ODE for A gives a convergent germ; positivity and Pringsheim's theorem imply its Taylor radius is precisely r, since A is regular at every real 0<=x<r and diverges as x approaches r.
There is no other singularity on |z|=r. Fix theta not congruent to 0 and t0 in (0,r). Strict triangle inequality applied to the first two Taylor terms gives |A(t0 exp(i theta))|<A(t0). Choose a positive b strictly between them. Along that ray the modulus is bounded by the real solution B'=1+t B^4, B(t0)=b, by scalar integral comparison. B reaches infinity strictly later than A: once B reaches A(t0), its inverse x_B(w) exceeds x_A(w) at w=1/A(t0), and the two inverse solutions are regular on the rest of the closed interval down to w=0 (denominator at least t0). Uniqueness at w=0 prevents equality of their endpoint values. B reaches A(t0) since B'>=1. Thus A stays bounded approaching r exp(i theta); the ODE bounds its derivative, gives a limiting value there, and analytic local existence extends it across that point.
At w=0 the inverse has Taylor expansion x(w)=r-w^3/(3r)-w^6/(18r^3)+O(w^7), from its differential equation. With t=1-z/r, analytic inversion of the cube root of 1-x(w)/r gives A(z)=K*t^(-1/3)*(1+t/6+O(t^(4/3))), K=(3r^2)^(-1/3), on a slit neighborhood. Together with ordinary-point continuation elsewhere on the circle this gives a dented disk. Singularity transfer and the gamma-ratio expansion give [z^n]A = K*r^(-n)*n^(-2/3)/Gamma(1/3)*(1-2/(9n)+O(n^(-4/3))). The binomial first correction from t^(-1/3) is -1/9, and (1/6)*Gamma(1/3)/Gamma(-2/3)=-1/9 gives the other term. The O(t) remainder transfers to O(n^-2) in absolute normalized coefficients. Multiplying by Stirling gives the exact catalogue formula times (1-5/(36n)+O(n^(-4/3))). The proof also gives H2 in the attached reduction: after subtracting K*t^(-1/3) the coefficients are O(n^(-5/3)).

DONE: Certified r=0.52731343741213797304 with absolute error below 4.3e-21, resolving the catalogue's 14 decimal places. In u=1-w use x'=(1-u)^2/(x+(1-u)^4). For a computable center c at each of 512 steps with h=1/512 use R=1/32, B=1/8. Put w=1-i*h, D=c+w^4-B-((w+R)^4-w^4). Check D>0 and R*(w+R)^2<B*D. On |v|<=R, |X-c|<=B these bounds keep the denominator away from zero and bound the RHS by B/R. Picard iteration along the radial segment stays in that ball and converges normally by the usual factorial estimate (the derivative of the RHS in X is bounded); thus the true solution from c is holomorphic there and |X-c|<=B. Its degree-18 Taylor tail at h is <=B*(h/R)^19/(1-h/R). On the real axis two trajectories cannot increase their separation because the RHS is decreasing in X on the positive-denominator region. Therefore midpoint rounding, the accumulated previous error and the new tail simply add. The following entire Python/Arb calculation uses outward rounding and succeeds with the enclosure above.
from flint import arb, ctx
ctx.prec = 160
R, h, B = arb(1)/32, arb(1)/512, arb(1)/8
order = 18
x, err = arb(0), arb(0)
tail = B*(h/R)**(order+1)/(1-h/R)
for i in range(512):
    w = 1-i*h
    center = x.mid()
    err += abs(x-center)
    den = center+w**4-B-((w+R)**4-w**4)
    assert den > 0 and R*(w+R)**2 < B*den
    # v is the displacement in u=1-w; x'(v)*(x(v)+(w-v)^4)=(w-v)^2.
    fourth = [w**4, -4*w**3, 6*w**2, -4*w, arb(1)]
    square = [w**2, -2*w, arb(1)]
    cs = [center]
    for k in range(order):
        rest = sum((j+1)*cs[j+1]*(cs[k-j]+(fourth[k-j] if k-j<5 else 0))
                   for j in range(k))
        cs.append(((square[k] if k<3 else 0)-rest)/((k+1)*(center+w**4)))
    x = sum(c*h**j for j,c in enumerate(cs))
    err += tail
enclosure = x+arb(0,err.abs_upper())
print(enclosure)
assert enclosure > arb('0.52731343741213') and enclosure < arb('0.52731343741214')
-/
namespace OMA.R_oeis_a144014_R1

open OMA.S_oeis_a144014 Filter PowerSeries Asymptotics
open scoped Topology Asymptotics

/-- Enclosure of the first positive real singularity. -/
def H1 : Prop := ∀ A : PowerSeries ℚ, coeff 0 A=1 → derivPS A=1+X*A^4 →
  ∃ r : ℝ, 0.52731343741213 ≤ r ∧ r < 0.52731343741214 ∧ (0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≠ r → (Summable (fun n : ℕ => ((coeff n A : ℚ) : ℝ)*t^n) ↔ t < r))

/-- After subtraction of the cubic-root term the boundary derivative has bounded Fourier coefficients. -/
def H2 : Prop := ∀ A : PowerSeries ℚ, coeff 0 A=1 → derivPS A=1+X*A^4 →
  ∀ r : ℝ, (0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≠ r → (Summable (fun n : ℕ => ((coeff n A : ℚ) : ℝ)*t^n) ↔ t < r)) → ∃ C : ℝ, ∀ n : ℕ, 0<n →
    |(n : ℝ)*(r^n*((coeff n A : ℚ) : ℝ) -
      ((∏ j ∈ Finset.range n, (((1/3):ℝ)+j)) / n.factorial) / ((3:ℝ)^((1:ℝ)/3)*r^((2:ℝ)/3)))| ≤ C

lemma power_nonneg {A : PowerSeries ℚ} {k : ℕ}
    (h : ∀ j ≤ k, 0 ≤ coeff j A) (d : ℕ) : ∀ j ≤ k, 0 ≤ coeff j (A^d) := by
  induction d with
  | zero => intro j hj; simp only [pow_zero,coeff_one]; split <;> norm_num
  | succ d ih =>
    intro j hj
    rw [pow_succ,coeff_mul]
    apply Finset.sum_nonneg
    intro p hp
    have e : p.1+p.2=j := by simpa using hp
    exact mul_nonneg (ih _ (by omega)) (h _ (by omega))

lemma coefficients_nonneg {A : PowerSeries ℚ} (az : coeff 0 A=1)
    (ad : derivPS A=1+X*A^4) (n : ℕ) : 0 ≤ coeff n A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [az]; norm_num
    | succ m =>
      have e := congrArg (coeff m) ad
      simp only [derivPS,coeff_mk,map_add] at e
      have rhs : 0 ≤ coeff m (1 : PowerSeries ℚ) + coeff m (X*A^4) := by
        cases m with
        | zero => simp
        | succ j =>
          rw [coeff_succ_X_mul,coeff_one,if_neg (by omega),zero_add]
          exact power_nonneg (k:=j) (fun i hi => ih i (by omega)) 4 j le_rfl
      have hp : (0:ℚ) < ((m+1:ℕ):ℚ) := by positivity
      exact nonneg_of_mul_nonneg_right (e.symm ▸ rhs) hp

/-- Euler's product gives the asymptotic for the exact binomial coefficients of (1-z)^(-s). -/
lemma kernel_limit (s : ℝ) (hs : 0<s) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1-s)*((∏ j ∈ Finset.range n, ((s:ℝ)+j)) / n.factorial)) atTop (𝓝 (1/Real.Gamma s)) := by
  have hg := Real.GammaSeq_tendsto_Gamma s
  have hΓ := Real.Gamma_pos_of_pos hs
  have hfrac : Tendsto (fun n : ℕ => (1+s/(n:ℝ))⁻¹) atTop (𝓝 1) := by
    have hz := tendsto_const_div_atTop_nhds_zero_nat s
    simpa using (tendsto_const_nhds.add hz).inv₀ (by norm_num : (1:ℝ)+0≠0)
  have hh := hfrac.mul (hg.inv₀ hΓ.ne')
  rw [one_mul] at hh
  rw [one_div]
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hprod : 0 < ∏ j ∈ Finset.range n, (s+(j:ℝ)) :=
    Finset.prod_pos (fun j _ => by positivity)
  have hp : (0:ℝ)<(n.factorial:ℝ) := by positivity
  rw [Real.GammaSeq, Finset.prod_range_succ, Real.rpow_sub hn',Real.rpow_one]
  have hns : (n:ℝ)^s ≠0 := (Real.rpow_pos_of_pos hn' _).ne'
  field_simp
  ring


lemma coefficient_limit (A : PowerSeries ℚ) (r C : ℝ)
    (hc : ∀ n : ℕ, 0<n →
      |(n : ℝ)*(r^n*((coeff n A : ℚ):ℝ) -
        ((∏ j ∈ Finset.range n, (((1/3):ℝ)+j)) / n.factorial) / ((3:ℝ)^((1:ℝ)/3)*r^((2:ℝ)/3)))| ≤ C) :
    Tendsto (fun n : ℕ => (n:ℝ)^((2:ℝ)/3)*r^n*((coeff n A : ℚ):ℝ)) atTop
      (𝓝 (1/(((3:ℝ)^((1:ℝ)/3)*r^((2:ℝ)/3))*Real.Gamma (1/3)))) := by
  let D := (3:ℝ)^((1:ℝ)/3)*r^((2:ℝ)/3)
  let e := fun n : ℕ => r^n*((coeff n A : ℚ):ℝ)-((∏ j ∈ Finset.range n, (((1/3):ℝ)+j)) / n.factorial)/D
  have hzero : Tendsto (fun n : ℕ => (n:ℝ)^((2:ℝ)/3)*e n) atTop (𝓝 0) := by
    have hz := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
      tendsto_natCast_atTop_atTop).mul_const C
    apply squeeze_zero_norm' _ (by simpa using hz)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have ex : (n:ℝ)^((2:ℝ)/3)=(n:ℝ)^(-(1/3:ℝ))*(n:ℝ) := by
      rw [←Real.rpow_add_one hn'.ne']; norm_num
    rw [ex,mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hn' _)]
    simpa only [e,D,one_div] using mul_le_mul_of_nonneg_left (hc n hn) (Real.rpow_nonneg hn'.le (-(1/3:ℝ)))
  have hk := (kernel_limit (1/3) (by norm_num)).div_const D
  norm_num only [show (1:ℝ)-1/3=2/3 by norm_num] at hk
  have h := hk.add hzero
  rw [add_zero] at h
  convert (h.congr' (Eventually.of_forall (fun (n : ℕ) => show
      (n:ℝ)^(2/3:ℝ)*((∏ j ∈ Finset.range n, (((1/3):ℝ)+j)) / n.factorial)/D+(n:ℝ)^(2/3:ℝ)*e n =
        (n:ℝ)^(2/3:ℝ)*r^n*((coeff n A : ℚ):ℝ) by dsimp [e]; ring))) using 2
  dsimp [D]; ring

lemma finish (A : PowerSeries ℚ) (r : ℝ) (hr : 0<r)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^((2:ℝ)/3)*r^n*((coeff n A : ℚ):ℝ)) atTop
      (𝓝 (1/(((3:ℝ)^((1:ℝ)/3)*r^((2:ℝ)/3))*Real.Gamma (1/3))))) :
    (fun n : ℕ => ((n.factorial : ℚ)*coeff n A : ℝ)) ~[atTop] mainTerm r := by
  let D := ((3:ℝ)^((1:ℝ)/3)*r^((2:ℝ)/3))*Real.Gamma (1/3)
  have hD : 0<D := by dsimp [D]; exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num))
  have hc : (fun n : ℕ => ((coeff n A : ℚ):ℝ)) ~[atTop]
      (fun n : ℕ => 1/(D*(n:ℝ)^(2/3:ℝ)*r^n)) := by
    apply isEquivalent_of_tendsto_one
    have hs := h.mul_const D
    change Tendsto _ _ (𝓝 ((1/D)*D)) at hs
    rw [one_div,inv_mul_cancel₀ hD.ne'] at hs
    exact hs.congr' (Eventually.of_forall (fun n => by dsimp; simp only [div_eq_mul_inv,one_mul,inv_inv]; ring))
  have hs := Stirling.factorial_isEquivalent_stirling.mul hc
  apply hs.congr_right
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  simp only [Pi.mul_apply,mainTerm,D]
  rw [show 2*(n:ℝ)*Real.pi=(2*Real.pi)*(n:ℝ) by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow, div_pow, ← Real.exp_nat_mul, mul_one,
    Real.rpow_sub hn',Real.rpow_add hr,Real.rpow_natCast,Real.rpow_natCast]
  have ep : (n:ℝ)^((2:ℝ)/3)=(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/6:ℝ) := by
    rw [←Real.rpow_add hn']; norm_num
  rw [ep]
  simp only [Real.sqrt_eq_rpow]
  field_simp

/-- The inverse ODE determines both terms needed for the first relative correction. -/
lemma inverse_jet (q : PowerSeries ℝ) (r : ℝ) (hr : 0<r) (h0 : coeff 0 q=r)
    (ode : (q+X^4)*PowerSeries.mk (fun j => ((j+1:ℕ):ℝ)*coeff (j+1) q) = -X^2) :
    coeff 1 q=0 ∧ coeff 2 q=0 ∧ coeff 3 q= -1/(3*r) ∧ coeff 4 q=0 ∧
    coeff 5 q=0 ∧ coeff 6 q= -1/(18*r^3) := by
  have h1 : coeff 1 q=0 := by
    have h := congrArg (coeff 0) ode
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,coeff_mk,coeff_X_pow,h0] at h
    simpa [hr.ne', mul_assoc, mul_comm, mul_left_comm] using h
  have h2 : coeff 2 q=0 := by
    have h := congrArg (coeff 1) ode
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,coeff_mk,coeff_X_pow,h0,h1] at h
    simpa [hr.ne', mul_assoc, mul_comm, mul_left_comm] using h
  have h3 : coeff 3 q=-1/(3*r) := by
    have h := congrArg (coeff 2) ode
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,coeff_mk,coeff_X_pow,h0,h1,h2] at h
    field_simp [hr.ne'] at h ⊢
    nlinarith
  have h4 : coeff 4 q=0 := by
    have h := congrArg (coeff 3) ode
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,coeff_mk,coeff_X_pow,h0,h1,h2,h3] at h
    simpa [hr.ne', mul_assoc, mul_comm, mul_left_comm] using h
  have h5 : coeff 5 q=0 := by
    have h := congrArg (coeff 4) ode
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,coeff_mk,coeff_X_pow,h0,h1,h2,h3,h4] at h
    simpa [hr.ne', mul_assoc, mul_comm, mul_left_comm] using h
  have h6 : coeff 6 q=-1/(18*r^3) := by
    have h := congrArg (coeff 5) ode
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,coeff_mk,coeff_X_pow,h0,h1,h2,h3,h4,h5] at h
    field_simp [hr.ne'] at h ⊢
    nlinarith
  exact ⟨h1,h2,h3,h4,h5,h6⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144014.main := by
  intro radius bounds A az ad
  obtain ⟨r,lo,hi,rad⟩ := radius A az ad
  obtain ⟨C,hC⟩ := bounds A az ad r rad
  exact ⟨r,lo,hi,finish A r rad.1 (coefficient_limit A r C hC)⟩

end OMA.R_oeis_a144014_R1
