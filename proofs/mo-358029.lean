import OMAStatements.S_mo_358029
import Mathlib

namespace OMA.P58029

open OMA.S_mo_358029

theorem G_periodic (t : ℝ) : Function.Periodic (fun s => G t s) (2 * Real.pi) := by
  intro s
  simp only [G]
  rw [show (t - (s + 2 * Real.pi)) / 2 = (t - s) / 2 - Real.pi by ring, Real.sin_sub_pi, neg_sq]

theorem G_shift (t u : ℝ) : G t (u + t) = G 0 u := by
  simp only [G]
  rw [show (t - (u + t)) / 2 = (0 - u) / 2 by ring]

theorem key (e : ℝ → ℂ) (he : Function.Periodic e (2 * Real.pi))
    (hmul : ∀ u t, e (u + t) = e u * e t) (t : ℝ) :
    ∫ s in (0 : ℝ)..2 * Real.pi, (G t s : ℂ) * e s =
      (∫ u in (0 : ℝ)..2 * Real.pi, (G 0 u : ℂ) * e u) * e t := by
  have hp : Function.Periodic (fun s => (G t s : ℂ) * e s) (2 * Real.pi) := by
    intro s
    simp only
    rw [show G t (s + 2 * Real.pi) = G t s from G_periodic t s, he s]
  have h1 := hp.intervalIntegral_add_eq 0 t
  rw [zero_add] at h1
  rw [h1]
  have h2 := intervalIntegral.integral_comp_add_right (fun s => (G t s : ℂ) * e s)
    (a := 0) (b := 2 * Real.pi) t
  rw [zero_add, add_comm (2 * Real.pi) t] at h2
  rw [← h2]
  simp only [G_shift, hmul]
  simp only [← mul_assoc]
  rw [intervalIntegral.integral_mul_const]

theorem outer (C c : ℂ) (hc : c ≠ 0) (h1 : Complex.exp (c * (2 * Real.pi : ℝ)) = 1) :
    ∫ t in (0 : ℝ)..2 * Real.pi, C * Complex.exp (c * t) = 0 := by
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, h1]
  simp

end OMA.P58029

open OMA.S_mo_358029 OMA.P58029 in
theorem OMA.solution : type_of% @OMA.S_mo_358029.main := by
  have hE : ∀ n : ℕ, Complex.exp (n * (2 * Real.pi * Complex.I)) = 1 := fun n => by
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hE2 : Complex.exp (2 * (2 * Real.pi * Complex.I)) = 1 := by exact_mod_cast hE 2
  have hE3 : Complex.exp (3 * (2 * Real.pi * Complex.I)) = 1 := by exact_mod_cast hE 3
  have e1p : Function.Periodic (fun s : ℝ => Complex.exp (Complex.I * s)) (2 * Real.pi) := by
    intro s
    simp only
    push_cast
    rw [show Complex.I * (s + 2 * Real.pi) = Complex.I * s + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have e2p : Function.Periodic (fun s : ℝ => Complex.exp (2 * Complex.I * s)) (2 * Real.pi) := by
    intro s
    simp only
    push_cast
    rw [show 2 * Complex.I * (s + 2 * Real.pi) = 2 * Complex.I * s + 2 * (2 * Real.pi * Complex.I)
      by ring, Complex.exp_add, hE2, mul_one]
  have e1m : ∀ u t : ℝ, Complex.exp (Complex.I * ((u + t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * u) * Complex.exp (Complex.I * t) := by
    intro u t; push_cast; rw [mul_add, Complex.exp_add]
  have e2m : ∀ u t : ℝ, Complex.exp (2 * Complex.I * ((u + t : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * u) * Complex.exp (2 * Complex.I * t) := by
    intro u t; push_cast; rw [mul_add, Complex.exp_add]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hmer : MeromorphicOn (fun s : ℝ => 4 * Real.sin ((t - s) / 2) ^ 2)
        (Set.uIcc 0 (2 * Real.pi)) := by
      intro x _
      apply AnalyticAt.meromorphicAt
      fun_prop
    have hlog := hmer.intervalIntegrable_log
    have := (hlog.sub (intervalIntegrable_const (c := (1 : ℝ)))).const_mul (-(1 / (2 * Real.pi)))
    exact this
  · have h2 : ∀ t : ℝ, ∫ s in (0 : ℝ)..2 * Real.pi,
        (G t s : ℂ) * (Complex.exp (Complex.I * s) * Complex.exp (Complex.I * t)) =
        (∫ u in (0 : ℝ)..2 * Real.pi, (G 0 u : ℂ) * Complex.exp (Complex.I * u)) *
          Complex.exp ((2 * Complex.I) * t) := by
      intro t
      simp only [← mul_assoc]
      rw [intervalIntegral.integral_mul_const, key (fun s : ℝ => Complex.exp (Complex.I * s)) e1p
        e1m t, mul_assoc, ← Complex.exp_add]
      congr 2; ring
    simp only [h2]
    apply outer _ _ (by simp)
    push_cast
    rw [show 2 * Complex.I * (2 * Real.pi) = 2 * (2 * Real.pi * Complex.I) by ring, hE2]
  · have h3 : ∀ t : ℝ, ∫ s in (0 : ℝ)..2 * Real.pi,
        (G t s : ℂ) * (Complex.exp (2 * Complex.I * s) * Complex.exp (Complex.I * t)) =
        (∫ u in (0 : ℝ)..2 * Real.pi, (G 0 u : ℂ) * Complex.exp (2 * Complex.I * u)) *
          Complex.exp ((3 * Complex.I) * t) := by
      intro t
      simp only [← mul_assoc]
      rw [intervalIntegral.integral_mul_const, key (fun s : ℝ => Complex.exp (2 * Complex.I * s))
        e2p e2m t, mul_assoc, ← Complex.exp_add]
      congr 2; ring
    simp only [h3]
    apply outer _ _ (by simp)
    push_cast
    rw [show 3 * Complex.I * (2 * Real.pi) = 3 * (2 * Real.pi * Complex.I) by ring, hE3]
