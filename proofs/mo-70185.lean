import OMAStatements.S_mo_70185
open OMA.S_mo_70185

namespace Mo70185Proof

open Real Set

noncomputable def mode (k a t : ℝ) : ℝ := sin (k * a) * exp (-k * t)

noncomputable def U (a t : ℝ) : ℝ := 9 * mode 1 a t - mode 3 a t

def f (x : ℝ) : ℝ := 12 * (1 - x ^ 2)

noncomputable def u (x : ℝ) : ℝ := if x ∈ Ioo (-1 : ℝ) 1 then U (arccos x) 0 else 0

lemma linear_deriv (k x : ℝ) : HasDerivAt (fun y : ℝ => k * y) k x := by
  simpa using (hasDerivAt_id x).const_mul k

lemma mode_a (k a t : ℝ) :
    HasDerivAt (fun b => mode k b t) (cos (k * a) * k * exp (-k * t)) a :=
  (linear_deriv k a).sin.mul_const _

lemma mode_t (k a t : ℝ) :
    HasDerivAt (mode k a) (sin (k * a) * (exp (-k * t) * -k)) t :=
  (linear_deriv (-k) t).exp.const_mul _

lemma U_a (a t : ℝ) :
    HasDerivAt (fun b => U b t)
      (9 * (cos (1 * a) * 1 * exp (-(1 : ℝ) * t)) -
        cos (3 * a) * 3 * exp (-(3 : ℝ) * t)) a :=
  ((mode_a 1 a t).const_mul 9).sub (mode_a 3 a t)

lemma U_t (a t : ℝ) :
    HasDerivAt (U a)
      (9 * (sin (1 * a) * (exp (-(1 : ℝ) * t) * -1)) -
        sin (3 * a) * (exp (-(3 : ℝ) * t) * -3)) t :=
  ((mode_t 1 a t).const_mul 9).sub (mode_t 3 a t)

lemma U_aa (a t : ℝ) :
    HasDerivAt (deriv (fun b => U b t))
      (9 * ((-sin (1 * a) * 1) * 1 * exp (-(1 : ℝ) * t)) -
        (-sin (3 * a) * 3) * 3 * exp (-(3 : ℝ) * t)) a := by
  have he := funext (fun b => (U_a b t).deriv)
  rw [he]
  exact (((((linear_deriv 1 a).cos.mul_const 1).mul_const _).const_mul 9).sub
    (((linear_deriv 3 a).cos.mul_const 3).mul_const _))

lemma U_tt (a t : ℝ) :
    HasDerivAt (deriv (U a))
      (9 * (sin (1 * a) * ((exp (-(1 : ℝ) * t) * -1) * -1)) -
        sin (3 * a) * ((exp (-(3 : ℝ) * t) * -3) * -3)) t := by
  have he := funext (fun v => (U_t a v).deriv)
  rw [he]
  exact (((((linear_deriv (-1) t).exp.mul_const (-1)).const_mul _).const_mul 9).sub
    (((linear_deriv (-3) t).exp.mul_const (-3)).const_mul _))

lemma mode_bound {k : ℝ} (hk : 0 ≤ k) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |mode k a t| ≤ 1 := by
  have he : exp (-k * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht)
  rw [mode, abs_mul, abs_of_pos (exp_pos _)]
  simpa using mul_le_mul (abs_sin_le_one (k * a)) he (exp_pos _).le (show (0 : ℝ) ≤ 1 by norm_num)

lemma extension : Extension U f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ => U p.1 p.2)
    unfold U mode
    fun_prop
  · refine ⟨10, ?_⟩
    intro a ha t ht
    unfold U
    calc
      _ ≤ |9 * mode 1 a t| + |mode 3 a t| := abs_sub _ _
      _ ≤ 10 := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 9 by norm_num)]
        have h1 := mode_bound (show (0 : ℝ) ≤ 1 by norm_num) a ht
        have h3 := mode_bound (show (0 : ℝ) ≤ 3 by norm_num) a ht
        linarith
  · intro t ht
    constructor
    · simp [U, mode]
    · simp [U, mode, show (3 : ℝ) * π = π + (π + π) by ring, Real.sin_add]
  · intro a ha t ht
    rw [(U_aa a t).deriv, (U_tt a t).deriv]
    ring
  · intro a ha
    rw [(U_t a 0).deriv]
    simp only [mul_zero, exp_zero, one_mul, f]
    rw [Real.sin_three_mul]
    nlinarith [Real.sin_sq_add_cos_sq a, congrArg (fun x : ℝ => sin a * x) (Real.sin_sq_add_cos_sq a)]

lemma u_exterior (x : ℝ) (hx : x ∉ Ioo (-1 : ℝ) 1) : u x = 0 := by
  simp [u, hx]

lemma u_trace (a : ℝ) (ha : a ∈ Icc 0 π) : u (cos a) = U a 0 := by
  by_cases h0 : a = 0
  · subst a
    simp [u, U, mode]
  by_cases hp : a = π
  · subst a
    simp [u, U, mode, show (3 : ℝ) * π = π + (π + π) by ring, Real.sin_add]
  have h0' : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h0)
  have hp' : a < π := lt_of_le_of_ne ha.2 hp
  have hc0 := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ha h0'
  have hcp := strictAntiOn_cos ha (right_mem_Icc.mpr pi_pos.le) hp'
  rw [cos_zero] at hc0
  rw [cos_pi] at hcp
  simp [u, show cos a ∈ Ioo (-1 : ℝ) 1 from ⟨hcp, hc0⟩, arccos_cos ha.1 ha.2]

end Mo70185Proof

open Real Set Mo70185Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70185.main) := by
  intro h
  have hd := (h U f u extension (by unfold f; fun_prop) (by norm_num [f])
    (by norm_num [f]) u_exterior u_trace).hasDerivWithinAt
  have hcos : HasDerivWithinAt cos 0 (Icc 0 π) 0 := by
    simpa using (Real.hasDerivAt_cos 0).hasDerivWithinAt (s := Icc 0 π)
  have hd' : HasDerivWithinAt u (derivWithin u (Icc (-1) 1) 1)
      (Icc (-1) 1) (cos 0) := by
    simpa using hd
  have hc : HasDerivWithinAt (u ∘ cos) 0 (Icc 0 π) 0 := by
    simpa using hd'.comp 0 hcos (fun x hx => ⟨neg_one_le_cos x, cos_le_one x⟩)
  have hu : HasDerivWithinAt (fun a => U a 0) 0 (Icc 0 π) 0 :=
    hc.congr (fun a ha => (u_trace a ha).symm) (u_trace 0 (left_mem_Icc.mpr pi_pos.le)).symm
  have hk : HasDerivWithinAt (fun a => U a 0) 6 (Icc 0 π) 0 := by
    have hka := (U_a 0 0).hasDerivWithinAt (s := Icc 0 π)
    norm_num at hka
    exact hka
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 π) 0 :=
    uniqueDiffOn_Icc pi_pos 0 (left_mem_Icc.mpr pi_pos.le)
  exact (by norm_num : (0 : ℝ) ≠ 6) ((hu.derivWithin huniq).symm.trans (hk.derivWithin huniq))
