import OMAStatements.S_mo_155841
import Mathlib

/-!
# mo-155841: the primes are zeros of multiplicity exactly two

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/155841 (MO 155841)

Proof. Write `P = G I * G (-I)` with `G c z = sin (π z) + c * sin (π (Γ z + 1) / z)`.
Each factor is analytic near a prime `p` and vanishes there: `sin (π p) = 0`, and by Wilson
`Γ p + 1 = (p - 1)! + 1 = p * m`, so the second sine is `sin (m π) = 0`.
On the real axis `G c x = sin (π x) + c * b x` with `b` real-valued and differentiable, so
`deriv (G c) p = π cos (π p) + c * b' p`, whose real part is `± π ≠ 0` when `c = ± I`.
Hence each factor has order one and the product has order two.
-/

namespace OMA.P155841

noncomputable def G (c : ℂ) (z : ℂ) : ℂ :=
  Complex.sin ((Real.pi : ℂ) * z) +
    c * Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z)

noncomputable def b (x : ℝ) : ℝ := Real.sin (Real.pi * (Real.Gamma x + 1) / x)

lemma G_ofReal (c : ℂ) (x : ℝ) :
    G c (x : ℂ) = ((Real.sin (Real.pi * x) : ℝ) : ℂ) + c * ((b x : ℝ) : ℂ) := by
  unfold G b
  rw [Complex.Gamma_ofReal]
  push_cast
  rfl

lemma G_diff (c : ℂ) (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ (G c) z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hzm : ∀ m : ℕ, z ≠ -m := by
    intro m h
    rw [h] at hz
    simp at hz
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hG : G c = fun z => Complex.sin ((Real.pi : ℂ) * z) +
      c * Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z) := rfl
  rw [hG]
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) * (Complex.Gamma z + 1)) z :=
    ((Complex.differentiableAt_Gamma z hzm).add_const 1).const_mul _
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) * (Complex.Gamma z + 1) / z) z :=
    h1.div differentiableAt_id hz0
  exact ((differentiableAt_id.const_mul _).csin).add (h2.csin.const_mul c)

lemma G_analytic (c : ℂ) (p : ℕ) (hp : p.Prime) : AnalyticAt ℂ (G c) (p : ℂ) := by
  have hd : DifferentiableOn ℂ (G c) {z : ℂ | 0 < z.re} :=
    fun z hz => (G_diff c z hz).differentiableWithinAt
  refine hd.analyticAt ?_
  refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
  simp [hp.pos]

lemma G_zero (c : ℂ) (p : ℕ) (hp : p.Prime) : G c (p : ℂ) = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : Fact p.Prime := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := p)
  have hz : ((Nat.factorial (p - 1) + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hw]
    ring
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hz
  have hΓ : Complex.Gamma (p : ℂ) = ((Nat.factorial (p - 1) : ℕ) : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial (p - 1)
    have hc : ((p - 1 : ℕ) : ℂ) + 1 = (p : ℂ) := by
      have := Nat.sub_add_cancel hp.one_le
      exact_mod_cast this
    rwa [hc] at h
  have hm' : ((Nat.factorial (p - 1) : ℕ) : ℂ) + 1 = (p : ℂ) * (m : ℂ) := by
    exact_mod_cast hm
  have harg : (Real.pi : ℂ) * (Complex.Gamma (p : ℂ) + 1) / (p : ℂ) = (m : ℂ) * Real.pi := by
    rw [hΓ, hm']
    field_simp
  have h1 : Complex.sin ((Real.pi : ℂ) * (p : ℂ)) = 0 := by
    rw [mul_comm]
    exact Complex.sin_nat_mul_pi p
  unfold G
  rw [harg, h1, Complex.sin_nat_mul_pi]
  simp

lemma G_deriv_ne (c : ℂ) (hc : c.re = 0) (p : ℕ) (hp : p.Prime) :
    deriv (G c) (p : ℂ) ≠ 0 := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hD : HasDerivAt (G c) (deriv (G c) (p : ℂ)) (((p : ℝ)) : ℂ) := by
    rw [Complex.ofReal_natCast]
    exact (G_diff c (p : ℂ) (by simp [hp.pos])).hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => G c (x : ℂ)) (deriv (G c) (p : ℂ)) (p : ℝ) :=
    hD.comp_ofReal
  have ha : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x))
      (Real.cos (Real.pi * p) * (Real.pi * 1)) (p : ℝ) :=
    ((hasDerivAt_id (p : ℝ)).const_mul Real.pi).sin
  have hpm : ∀ m : ℕ, (p : ℝ) ≠ -m := by
    intro m h
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hb : DifferentiableAt ℝ b (p : ℝ) := by
    have hbe : b = fun x : ℝ => Real.sin (Real.pi * (Real.Gamma x + 1) / x) := rfl
    rw [hbe]
    have e1 : DifferentiableAt ℝ (fun x : ℝ => Real.pi * (Real.Gamma x + 1)) (p : ℝ) :=
      ((Real.differentiableAt_Gamma hpm).add_const 1).const_mul _
    exact (e1.div differentiableAt_id hpr.ne').sin
  have h2 : HasDerivAt (fun x : ℝ => ((Real.sin (Real.pi * x) : ℝ) : ℂ) + c * ((b x : ℝ) : ℂ))
      (((Real.cos (Real.pi * p) * (Real.pi * 1) : ℝ) : ℂ) + c * ((deriv b (p : ℝ) : ℝ) : ℂ))
      (p : ℝ) :=
    ha.ofReal_comp.add ((hb.hasDerivAt.ofReal_comp).const_mul c)
  have he : (fun x : ℝ => G c (x : ℂ)) =
      fun x : ℝ => ((Real.sin (Real.pi * x) : ℝ) : ℂ) + c * ((b x : ℝ) : ℂ) := by
    funext x
    exact G_ofReal c x
  rw [he] at h1
  have hu := h1.unique h2
  have hcos : Real.cos (Real.pi * p) ≠ 0 := by
    rw [mul_comm, Real.cos_nat_mul_pi]
    exact pow_ne_zero _ (by norm_num)
  intro h0
  rw [h0] at hu
  have hre := congrArg Complex.re hu
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, hc] at hre
  have h3 : Real.cos (Real.pi * p) * (Real.pi * 1) = 0 := by linarith
  exact mul_ne_zero hcos (mul_ne_zero Real.pi_ne_zero one_ne_zero) h3

lemma G_order (c : ℂ) (hc : c.re = 0) (p : ℕ) (hp : p.Prime) :
    analyticOrderAt (G c) (p : ℂ) = 1 :=
  (G_analytic c p hp).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (G_zero c p hp)
    (G_deriv_ne c hc p hp)

lemma P_eq : OMA.S_mo_155841.P = G Complex.I * G (-Complex.I) := by
  funext z
  simp only [OMA.S_mo_155841.P, G, Pi.mul_apply]
  linear_combination
    (Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z) ^ 2) * Complex.I_sq

end OMA.P155841

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  rw [OMA.P155841.P_eq, analyticOrderAt_mul (OMA.P155841.G_analytic _ p hp)
    (OMA.P155841.G_analytic _ p hp), OMA.P155841.G_order _ (by simp) p hp,
    OMA.P155841.G_order _ (by simp) p hp]
  rfl
