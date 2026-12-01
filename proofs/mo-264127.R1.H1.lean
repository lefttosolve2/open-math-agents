import OMAReductions.R_mo_264127_R1
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

-- Step mo-264127.R1.H1: hypothesis H1 of reduction mo-264127.R1
-- Credit: @Corcholog

namespace OMA.P_mo_264127_R1_H1

private lemma hd_e (c lam t : ℝ) :
    HasDerivAt (fun s => c * Real.exp (-lam * s)) ((-c * lam) * Real.exp (-lam * t)) t := by
  have h1 : HasDerivAt (fun s => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  exact ((h1.exp).const_mul c).congr_deriv (by ring)

private lemma hd_te (c lam t : ℝ) :
    HasDerivAt (fun s => c * s * Real.exp (-lam * s))
      (c * Real.exp (-lam * t) + (-c * lam) * t * Real.exp (-lam * t)) t := by
  have h1 : HasDerivAt (fun s => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : HasDerivAt (fun s => Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
    have ha : HasDerivAt (fun s => -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    simpa [mul_comm] using ha.exp
  exact (h1.mul h2).congr_deriv (by ring)

private lemma ode_eq_of_deriv {a : ℝ} {f g rhs : ℝ → ℝ}
    (h0 : f 0 = g 0)
    (hf : ∀ t, HasDerivAt f (-a * f t + rhs t) t)
    (hg : ∀ t, HasDerivAt g (-a * g t + rhs t) t) :
    ∀ t, f t = g t := by
  let h : ℝ → ℝ := fun t => Real.exp (a * t) * (f t - g t)
  have hderiv : ∀ t, HasDerivAt h 0 t := by
    intro t
    have ha : HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      have h1 : HasDerivAt (fun s => a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      simpa [mul_comm] using h1.exp
    exact (ha.mul ((hf t).sub (hg t))).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hconst : ∀ t, h t = h 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  intro t
  have ht := hconst t
  simp only [h, h0, sub_self, mul_zero] at ht
  have hfg : f t - g t = 0 := (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)
  linarith

private lemma exp_neg_nat_mul (n : ℕ) (t : ℝ) :
    Real.exp (-(n : ℝ) * t) = (Real.exp (-t)) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma t_ge_tanh {t : ℝ} (ht : 0 ≤ t) :
    2 * (1 - Real.exp (-t)) ≤ t * (1 + Real.exp (-t)) := by
  let g : ℝ → ℝ := fun s => s * (1 + Real.exp (-s)) - 2 * (1 - Real.exp (-s))
  have hderiv : ∀ s, HasDerivAt g (1 - (1 + s) * Real.exp (-s)) s := by
    intro s
    have he : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have h1 := (hasDerivAt_id s).mul ((hasDerivAt_const s (1 : ℝ)).add he)
    have h2 := ((hasDerivAt_const s (1 : ℝ)).sub he).const_mul (2 : ℝ)
    exact (h1.sub h2).congr_deriv (by simp only [Pi.add_apply, id_eq]; ring)
  have hdiff : Differentiable ℝ g := fun s => (hderiv s).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hdiff.continuous.continuousOn
    · exact fun s _ => (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hderiv s).deriv]
      have hle : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
      have hmul : (1 + s) * Real.exp (-s) ≤ Real.exp s * Real.exp (-s) := by
        exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [g] at hg0 hgt
  linarith

private lemma t_le_sinh {t : ℝ} (ht : 0 ≤ t) :
    2 * Real.exp (-t) * t ≤ 1 - (Real.exp (-t)) ^ 2 := by
  let g : ℝ → ℝ := fun s => Real.exp s - Real.exp (-s) - 2 * s
  have hderiv : ∀ s, HasDerivAt g (Real.exp s + Real.exp (-s) - 2) s := by
    intro s
    have he1 : HasDerivAt (fun x => Real.exp x) (Real.exp s) s := Real.hasDerivAt_exp s
    have he2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have h2 : HasDerivAt (fun x => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact ((he1.sub he2).sub h2).congr_deriv (by ring)
  have hdiff : Differentiable ℝ g := fun s => (hderiv s).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hdiff.continuous.continuousOn
    · exact fun s _ => (hderiv s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hderiv s).deriv]
      have hsq : 0 ≤ (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 := sq_nonneg _
      have h1 : Real.exp (s / 2) ^ 2 = Real.exp s := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [g] at hg0 hgt
  have hmul : 0 ≤ Real.exp (-t) * (Real.exp t - Real.exp (-t) - 2 * t) := by
    exact mul_nonneg (Real.exp_nonneg _) (by linarith)
  have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

private noncomputable def f6_6 (t : ℝ) : ℝ :=
  (1 : ℝ) * Real.exp (-(6 : ℝ) * t)

private noncomputable def f6_5 (t : ℝ) : ℝ :=
  (5 / 4 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-1 / 4 : ℝ) * Real.exp (-(10 : ℝ) * t)

private noncomputable def f6_4 (t : ℝ) : ℝ :=
  (5 / 3 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-1 : ℝ) * Real.exp (-(10 : ℝ) * t) + (1 / 3 : ℝ) * Real.exp (-(12 : ℝ) * t)

private noncomputable def f6_3 (t : ℝ) : ℝ :=
  (5 / 2 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-9 / 2 : ℝ) * Real.exp (-(10 : ℝ) * t) + (3 : ℝ) * Real.exp (-(12 : ℝ) * t) + (3 : ℝ) * t * Real.exp (-(12 : ℝ) * t)

private noncomputable def f6_2 (t : ℝ) : ℝ :=
  (5 : ℝ) * Real.exp (-(6 : ℝ) * t) + (14 : ℝ) * Real.exp (-(10 : ℝ) * t) + (-36 : ℝ) * t * Real.exp (-(10 : ℝ) * t) + (-18 : ℝ) * Real.exp (-(12 : ℝ) * t) + (-12 : ℝ) * t * Real.exp (-(12 : ℝ) * t)

private noncomputable def psi6_6 (t : ℝ) : ℝ :=
  (1 : ℝ) * Real.exp (-(6 : ℝ) * t)

private noncomputable def psi6_5 (t : ℝ) : ℝ :=
  (5 / 4 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-1 / 4 : ℝ) * Real.exp (-(10 : ℝ) * t)

private noncomputable def psi6_4 (t : ℝ) : ℝ :=
  (25 / 16 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-5 / 8 : ℝ) * Real.exp (-(10 : ℝ) * t) + (1 / 16 : ℝ) * Real.exp (-(14 : ℝ) * t)

private noncomputable def psi6_3 (t : ℝ) : ℝ :=
  (125 / 64 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-75 / 64 : ℝ) * Real.exp (-(10 : ℝ) * t) + (15 / 64 : ℝ) * Real.exp (-(14 : ℝ) * t) + (-1 / 64 : ℝ) * Real.exp (-(18 : ℝ) * t)

private noncomputable def psi6_2 (t : ℝ) : ℝ :=
  (625 / 256 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-125 / 64 : ℝ) * Real.exp (-(10 : ℝ) * t) + (75 / 128 : ℝ) * Real.exp (-(14 : ℝ) * t) + (-5 / 64 : ℝ) * Real.exp (-(18 : ℝ) * t) + (1 / 256 : ℝ) * Real.exp (-(22 : ℝ) * t)

private noncomputable def psi6_1 (t : ℝ) : ℝ :=
  (3125 / 1024 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-3125 / 1024 : ℝ) * Real.exp (-(10 : ℝ) * t) + (625 / 512 : ℝ) * Real.exp (-(14 : ℝ) * t) + (-125 / 512 : ℝ) * Real.exp (-(18 : ℝ) * t) + (25 / 1024 : ℝ) * Real.exp (-(22 : ℝ) * t) + (-1 / 1024 : ℝ) * Real.exp (-(26 : ℝ) * t)

private noncomputable def U6_3_1 (t : ℝ) : ℝ :=
  (525 / 256 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-705 / 512 : ℝ) * Real.exp (-(10 : ℝ) * t) + (93 / 256 : ℝ) * Real.exp (-(14 : ℝ) * t) + (-19 / 512 : ℝ) * Real.exp (-(18 : ℝ) * t) + (-3 / 64 : ℝ) * t * Real.exp (-(18 : ℝ) * t)

private noncomputable def U6_4_0 (t : ℝ) : ℝ :=
  (155 / 96 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-23 / 32 : ℝ) * Real.exp (-(10 : ℝ) * t) + (3 / 32 : ℝ) * Real.exp (-(14 : ℝ) * t) + (1 / 96 : ℝ) * Real.exp (-(18 : ℝ) * t)

private noncomputable def U6_2_1 (t : ℝ) : ℝ :=
  (1575 / 512 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-2115 / 512 : ℝ) * Real.exp (-(10 : ℝ) * t) + (977 / 512 : ℝ) * Real.exp (-(14 : ℝ) * t) + (279 / 64 : ℝ) * t * Real.exp (-(14 : ℝ) * t) + (75 / 512 : ℝ) * Real.exp (-(18 : ℝ) * t) + (9 / 64 : ℝ) * t * Real.exp (-(18 : ℝ) * t)

private noncomputable def U6_3_0 (t : ℝ) : ℝ :=
  (2385 / 1024 : ℝ) * Real.exp (-(6 : ℝ) * t) + (-2361 / 1024 : ℝ) * Real.exp (-(10 : ℝ) * t) + (999 / 1024 : ℝ) * Real.exp (-(14 : ℝ) * t) + (201 / 128 : ℝ) * t * Real.exp (-(14 : ℝ) * t) + (1 / 1024 : ℝ) * Real.exp (-(18 : ℝ) * t) + (3 / 128 : ℝ) * t * Real.exp (-(18 : ℝ) * t)

private noncomputable def U6_1_1 (t : ℝ) : ℝ :=
  (14175 / 2048 : ℝ) * Real.exp (-(6 : ℝ) * t) + (1033 / 1024 : ℝ) * Real.exp (-(10 : ℝ) * t) + (-19035 / 512 : ℝ) * t * Real.exp (-(10 : ℝ) * t) + (-13815 / 2048 : ℝ) * Real.exp (-(14 : ℝ) * t) + (-2511 / 256 : ℝ) * t * Real.exp (-(14 : ℝ) * t) + (-189 / 1024 : ℝ) * Real.exp (-(18 : ℝ) * t) + (-81 / 512 : ℝ) * t * Real.exp (-(18 : ℝ) * t)

private lemma gap6_1 (t : ℝ) (ht : 0 ≤ t) :
    (1 : ℝ) * f6_2 t ≤ U6_1_1 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : U6_1_1 t - (1 : ℝ) * f6_2 t =
      u ^ 6 * ((3935 / 2048 : ℝ) * 1 + (-13303 / 1024 : ℝ) * u ^ 4 + (-603 / 512 : ℝ) * t * u ^ 4 + (18 : ℝ) * u ^ 6 + (12 : ℝ) * t * u ^ 6 + (-13815 / 2048 : ℝ) * u ^ 8 + (-2511 / 256 : ℝ) * t * u ^ 8 + (-189 / 1024 : ℝ) * u ^ 12 + (-81 / 512 : ℝ) * t * u ^ 12) := by
    simp only [U6_1_1, f6_2]
    simp only [show Real.exp (-(6 : ℝ) * t) = u ^ 6 from by simpa [u] using exp_neg_nat_mul 6 t, show Real.exp (-(10 : ℝ) * t) = u ^ 10 from by simpa [u] using exp_neg_nat_mul 10 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(14 : ℝ) * t) = u ^ 14 from by simpa [u] using exp_neg_nat_mul 14 t, show Real.exp (-(18 : ℝ) * t) = u ^ 18 from by simpa [u] using exp_neg_nat_mul 18 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((3935 / 2048 : ℝ) * 1 + (-13303 / 1024 : ℝ) * u ^ 4 + (-603 / 512 : ℝ) * t * u ^ 4 + (18 : ℝ) * u ^ 6 + (12 : ℝ) * t * u ^ 6 + (-13815 / 2048 : ℝ) * u ^ 8 + (-2511 / 256 : ℝ) * t * u ^ 8 + (-189 / 1024 : ℝ) * u ^ 12 + (-81 / 512 : ℝ) * t * u ^ 12) by
    have hpos : 0 ≤ ((3935 / 2048 : ℝ) * 1 + (-13303 / 1024 : ℝ) * u ^ 4 + (-603 / 512 : ℝ) * t * u ^ 4 + (18 : ℝ) * u ^ 6 + (12 : ℝ) * t * u ^ 6 + (-13815 / 2048 : ℝ) * u ^ 8 + (-2511 / 256 : ℝ) * t * u ^ 8 + (-189 / 1024 : ℝ) * u ^ 12 + (-81 / 512 : ℝ) * t * u ^ 12) := by nlinarith
    have hprod : 0 ≤ u ^ 6 * ((3935 / 2048 : ℝ) * 1 + (-13303 / 1024 : ℝ) * u ^ 4 + (-603 / 512 : ℝ) * t * u ^ 4 + (18 : ℝ) * u ^ 6 + (12 : ℝ) * t * u ^ 6 + (-13815 / 2048 : ℝ) * u ^ 8 + (-2511 / 256 : ℝ) * t * u ^ 8 + (-189 / 1024 : ℝ) * u ^ 12 + (-81 / 512 : ℝ) * t * u ^ 12) := mul_nonneg (by positivity) hpos
    linarith
  have htb0 : (603 / 512 : ℝ) * (1 + u) * (2 * u * t) * u ^ 3 ≤ (603 / 512 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 3 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (603 / 512 : ℝ) * (1 + u) * u ^ 3 := by positivity
    nlinarith
  have htb1 : 4 * (12 : ℝ) * (1 - u) * u ^ 6 ≤ 2 * (12 : ℝ) * (t * (1 + u)) * u ^ 6 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (12 : ℝ) * u ^ 6 := by positivity
    nlinarith
  have htb2 : (2511 / 256 : ℝ) * (1 + u) * (2 * u * t) * u ^ 7 ≤ (2511 / 256 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 7 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (2511 / 256 : ℝ) * (1 + u) * u ^ 7 := by positivity
    nlinarith
  have htb3 : (81 / 512 : ℝ) * (1 + u) * (2 * u * t) * u ^ 11 ≤ (81 / 512 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 11 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (81 / 512 : ℝ) * (1 + u) * u ^ 11 := by positivity
    nlinarith
  have hbern : 0 ≤ (1 - u) * ((3935 / 1024 : ℝ) * (1 - u) ^ 13 + (59025 / 1024 : ℝ) * u * (1 - u) ^ 12 + (51155 / 128 : ℝ) * u ^ 2 * (1 - u) ^ 11 + (108629 / 64 : ℝ) * u ^ 3 * (1 - u) ^ 10 + (5023267 / 1024 : ℝ) * u ^ 4 * (1 - u) ^ 9 + (10321545 / 1024 : ℝ) * u ^ 5 * (1 - u) ^ 8 + (7644621 / 512 : ℝ) * u ^ 6 * (1 - u) ^ 7 + (4070751 / 256 : ℝ) * u ^ 7 * (1 - u) ^ 6 + (6150003 / 512 : ℝ) * u ^ 8 * (1 - u) ^ 5 + (3222277 / 512 : ℝ) * u ^ 9 * (1 - u) ^ 4 + (35481 / 16 : ℝ) * u ^ 10 * (1 - u) ^ 3 + (64457 / 128 : ℝ) * u ^ 11 * (1 - u) ^ 2 + (68 : ℝ) * u ^ 12 * (1 - u) + (4 : ℝ) * u ^ 13) := by positivity
  have hid : 2 * (1 + u) * ((3935 / 2048 : ℝ) * 1 + (-13303 / 1024 : ℝ) * u ^ 4 + (18 : ℝ) * u ^ 6 + (-13815 / 2048 : ℝ) * u ^ 8 + (-189 / 1024 : ℝ) * u ^ 12) + - ((603 / 512 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 3) + 4 * (12 : ℝ) * (1 - u) * u ^ 6 + - ((2511 / 256 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 7) + - ((81 / 512 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 11) = (1 - u) * ((3935 / 1024 : ℝ) * (1 - u) ^ 13 + (59025 / 1024 : ℝ) * u * (1 - u) ^ 12 + (51155 / 128 : ℝ) * u ^ 2 * (1 - u) ^ 11 + (108629 / 64 : ℝ) * u ^ 3 * (1 - u) ^ 10 + (5023267 / 1024 : ℝ) * u ^ 4 * (1 - u) ^ 9 + (10321545 / 1024 : ℝ) * u ^ 5 * (1 - u) ^ 8 + (7644621 / 512 : ℝ) * u ^ 6 * (1 - u) ^ 7 + (4070751 / 256 : ℝ) * u ^ 7 * (1 - u) ^ 6 + (6150003 / 512 : ℝ) * u ^ 8 * (1 - u) ^ 5 + (3222277 / 512 : ℝ) * u ^ 9 * (1 - u) ^ 4 + (35481 / 16 : ℝ) * u ^ 10 * (1 - u) ^ 3 + (64457 / 128 : ℝ) * u ^ 11 * (1 - u) ^ 2 + (68 : ℝ) * u ^ 12 * (1 - u) + (4 : ℝ) * u ^ 13) := by ring
  linarith

private lemma gap6_2 (t : ℝ) (ht : 0 ≤ t) :
    (2 : ℝ) * f6_3 t ≤ (1 : ℝ) * U6_3_0 t + U6_2_1 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : (1 : ℝ) * U6_3_0 t + U6_2_1 t - (2 : ℝ) * f6_3 t =
      u ^ 6 * ((415 / 1024 : ℝ) * 1 + (2625 / 1024 : ℝ) * u ^ 4 + (-6 : ℝ) * u ^ 6 + (-6 : ℝ) * t * u ^ 6 + (2953 / 1024 : ℝ) * u ^ 8 + (759 / 128 : ℝ) * t * u ^ 8 + (151 / 1024 : ℝ) * u ^ 12 + (21 / 128 : ℝ) * t * u ^ 12) := by
    simp only [U6_3_0, U6_2_1, f6_3]
    simp only [show Real.exp (-(6 : ℝ) * t) = u ^ 6 from by simpa [u] using exp_neg_nat_mul 6 t, show Real.exp (-(10 : ℝ) * t) = u ^ 10 from by simpa [u] using exp_neg_nat_mul 10 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(14 : ℝ) * t) = u ^ 14 from by simpa [u] using exp_neg_nat_mul 14 t, show Real.exp (-(18 : ℝ) * t) = u ^ 18 from by simpa [u] using exp_neg_nat_mul 18 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((415 / 1024 : ℝ) * 1 + (2625 / 1024 : ℝ) * u ^ 4 + (-6 : ℝ) * u ^ 6 + (-6 : ℝ) * t * u ^ 6 + (2953 / 1024 : ℝ) * u ^ 8 + (759 / 128 : ℝ) * t * u ^ 8 + (151 / 1024 : ℝ) * u ^ 12 + (21 / 128 : ℝ) * t * u ^ 12) by
    have hpos : 0 ≤ ((415 / 1024 : ℝ) * 1 + (2625 / 1024 : ℝ) * u ^ 4 + (-6 : ℝ) * u ^ 6 + (-6 : ℝ) * t * u ^ 6 + (2953 / 1024 : ℝ) * u ^ 8 + (759 / 128 : ℝ) * t * u ^ 8 + (151 / 1024 : ℝ) * u ^ 12 + (21 / 128 : ℝ) * t * u ^ 12) := by nlinarith
    have hprod : 0 ≤ u ^ 6 * ((415 / 1024 : ℝ) * 1 + (2625 / 1024 : ℝ) * u ^ 4 + (-6 : ℝ) * u ^ 6 + (-6 : ℝ) * t * u ^ 6 + (2953 / 1024 : ℝ) * u ^ 8 + (759 / 128 : ℝ) * t * u ^ 8 + (151 / 1024 : ℝ) * u ^ 12 + (21 / 128 : ℝ) * t * u ^ 12) := mul_nonneg (by positivity) hpos
    linarith
  have htb0 : (6 : ℝ) * (1 + u) * (2 * u * t) * u ^ 5 ≤ (6 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 5 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (6 : ℝ) * (1 + u) * u ^ 5 := by positivity
    nlinarith
  have htb1 : 4 * (759 / 128 : ℝ) * (1 - u) * u ^ 8 ≤ 2 * (759 / 128 : ℝ) * (t * (1 + u)) * u ^ 8 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (759 / 128 : ℝ) * u ^ 8 := by positivity
    nlinarith
  have htb2 : 4 * (21 / 128 : ℝ) * (1 - u) * u ^ 12 ≤ 2 * (21 / 128 : ℝ) * (t * (1 + u)) * u ^ 12 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (21 / 128 : ℝ) * u ^ 12 := by positivity
    nlinarith
  have hbern : 0 ≤ (1 - u) * ((415 / 512 : ℝ) * (1 - u) ^ 12 + (2905 / 256 : ℝ) * u * (1 - u) ^ 11 + (18675 / 256 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (4565 / 16 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (195325 / 256 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (190677 / 128 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (35079 / 16 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (38625 / 16 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (60919 / 32 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (8041 / 8 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (10399 / 32 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (56 : ℝ) * u ^ 11 * (1 - u) + (4 : ℝ) * u ^ 12) := by positivity
  have hid : 2 * (1 + u) * ((415 / 1024 : ℝ) * 1 + (2625 / 1024 : ℝ) * u ^ 4 + (-6 : ℝ) * u ^ 6 + (2953 / 1024 : ℝ) * u ^ 8 + (151 / 1024 : ℝ) * u ^ 12) + - ((6 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 5) + 4 * (759 / 128 : ℝ) * (1 - u) * u ^ 8 + 4 * (21 / 128 : ℝ) * (1 - u) * u ^ 12 = (1 - u) * ((415 / 512 : ℝ) * (1 - u) ^ 12 + (2905 / 256 : ℝ) * u * (1 - u) ^ 11 + (18675 / 256 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (4565 / 16 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (195325 / 256 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (190677 / 128 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (35079 / 16 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (38625 / 16 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (60919 / 32 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (8041 / 8 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (10399 / 32 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (56 : ℝ) * u ^ 11 * (1 - u) + (4 : ℝ) * u ^ 12) := by ring
  linarith

private lemma gap6_3 (t : ℝ) (ht : 0 ≤ t) :
    (3 : ℝ) * f6_4 t ≤ (2 : ℝ) * U6_4_0 t + U6_3_1 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : (2 : ℝ) * U6_4_0 t + U6_3_1 t - (3 : ℝ) * f6_4 t =
      u ^ 6 * ((215 / 768 : ℝ) * 1 + (95 / 512 : ℝ) * u ^ 4 + (-1 : ℝ) * u ^ 6 + (141 / 256 : ℝ) * u ^ 8 + (-25 / 1536 : ℝ) * u ^ 12 + (-3 / 64 : ℝ) * t * u ^ 12) := by
    simp only [U6_4_0, U6_3_1, f6_4]
    simp only [show Real.exp (-(6 : ℝ) * t) = u ^ 6 from by simpa [u] using exp_neg_nat_mul 6 t, show Real.exp (-(10 : ℝ) * t) = u ^ 10 from by simpa [u] using exp_neg_nat_mul 10 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(14 : ℝ) * t) = u ^ 14 from by simpa [u] using exp_neg_nat_mul 14 t, show Real.exp (-(18 : ℝ) * t) = u ^ 18 from by simpa [u] using exp_neg_nat_mul 18 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((215 / 768 : ℝ) * 1 + (95 / 512 : ℝ) * u ^ 4 + (-1 : ℝ) * u ^ 6 + (141 / 256 : ℝ) * u ^ 8 + (-25 / 1536 : ℝ) * u ^ 12 + (-3 / 64 : ℝ) * t * u ^ 12) by
    have hpos : 0 ≤ ((215 / 768 : ℝ) * 1 + (95 / 512 : ℝ) * u ^ 4 + (-1 : ℝ) * u ^ 6 + (141 / 256 : ℝ) * u ^ 8 + (-25 / 1536 : ℝ) * u ^ 12 + (-3 / 64 : ℝ) * t * u ^ 12) := by nlinarith
    have hprod : 0 ≤ u ^ 6 * ((215 / 768 : ℝ) * 1 + (95 / 512 : ℝ) * u ^ 4 + (-1 : ℝ) * u ^ 6 + (141 / 256 : ℝ) * u ^ 8 + (-25 / 1536 : ℝ) * u ^ 12 + (-3 / 64 : ℝ) * t * u ^ 12) := mul_nonneg (by positivity) hpos
    linarith
  have htb0 : (3 / 64 : ℝ) * (1 + u) * (2 * u * t) * u ^ 11 ≤ (3 / 64 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 11 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (3 / 64 : ℝ) * (1 + u) * u ^ 11 := by positivity
    nlinarith
  have hbern : 0 ≤ (1 - u) * ((215 / 384 : ℝ) * (1 - u) ^ 13 + (1075 / 128 : ℝ) * u * (1 - u) ^ 12 + (2795 / 48 : ℝ) * u ^ 2 * (1 - u) ^ 11 + (47515 / 192 : ℝ) * u ^ 3 * (1 - u) ^ 10 + (184565 / 256 : ℝ) * u ^ 4 * (1 - u) ^ 9 + (1171445 / 768 : ℝ) * u ^ 5 * (1 - u) ^ 8 + (309759 / 128 : ℝ) * u ^ 6 * (1 - u) ^ 7 + (187023 / 64 : ℝ) * u ^ 7 * (1 - u) ^ 6 + (343341 / 128 : ℝ) * u ^ 8 * (1 - u) ^ 5 + (704825 / 384 : ℝ) * u ^ 9 * (1 - u) ^ 4 + (1795 / 2 : ℝ) * u ^ 10 * (1 - u) ^ 3 + (27901 / 96 : ℝ) * u ^ 11 * (1 - u) ^ 2 + (54 : ℝ) * u ^ 12 * (1 - u) + (4 : ℝ) * u ^ 13) := by positivity
  have hid : 2 * (1 + u) * ((215 / 768 : ℝ) * 1 + (95 / 512 : ℝ) * u ^ 4 + (-1 : ℝ) * u ^ 6 + (141 / 256 : ℝ) * u ^ 8 + (-25 / 1536 : ℝ) * u ^ 12) + - ((3 / 64 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 11) = (1 - u) * ((215 / 384 : ℝ) * (1 - u) ^ 13 + (1075 / 128 : ℝ) * u * (1 - u) ^ 12 + (2795 / 48 : ℝ) * u ^ 2 * (1 - u) ^ 11 + (47515 / 192 : ℝ) * u ^ 3 * (1 - u) ^ 10 + (184565 / 256 : ℝ) * u ^ 4 * (1 - u) ^ 9 + (1171445 / 768 : ℝ) * u ^ 5 * (1 - u) ^ 8 + (309759 / 128 : ℝ) * u ^ 6 * (1 - u) ^ 7 + (187023 / 64 : ℝ) * u ^ 7 * (1 - u) ^ 6 + (343341 / 128 : ℝ) * u ^ 8 * (1 - u) ^ 5 + (704825 / 384 : ℝ) * u ^ 9 * (1 - u) ^ 4 + (1795 / 2 : ℝ) * u ^ 10 * (1 - u) ^ 3 + (27901 / 96 : ℝ) * u ^ 11 * (1 - u) ^ 2 + (54 : ℝ) * u ^ 12 * (1 - u) + (4 : ℝ) * u ^ 13) := by ring
  linarith

private lemma gap6_4 (t : ℝ) (ht : 0 ≤ t) :
    (4 : ℝ) * f6_5 t ≤ (3 : ℝ) * psi6_5 t + psi6_4 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : (3 : ℝ) * psi6_5 t + psi6_4 t - (4 : ℝ) * f6_5 t =
      u ^ 6 * ((5 / 16 : ℝ) * 1 + (-3 / 8 : ℝ) * u ^ 4 + (1 / 16 : ℝ) * u ^ 8) := by
    simp only [psi6_5, psi6_4, f6_5]
    simp only [show Real.exp (-(6 : ℝ) * t) = u ^ 6 from by simpa [u] using exp_neg_nat_mul 6 t, show Real.exp (-(10 : ℝ) * t) = u ^ 10 from by simpa [u] using exp_neg_nat_mul 10 t, show Real.exp (-(14 : ℝ) * t) = u ^ 14 from by simpa [u] using exp_neg_nat_mul 14 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((5 / 16 : ℝ) * 1 + (-3 / 8 : ℝ) * u ^ 4 + (1 / 16 : ℝ) * u ^ 8) by
    have hpos : 0 ≤ ((5 / 16 : ℝ) * 1 + (-3 / 8 : ℝ) * u ^ 4 + (1 / 16 : ℝ) * u ^ 8) := by nlinarith
    have hprod : 0 ≤ u ^ 6 * ((5 / 16 : ℝ) * 1 + (-3 / 8 : ℝ) * u ^ 4 + (1 / 16 : ℝ) * u ^ 8) := mul_nonneg (by positivity) hpos
    linarith
  have hbern : 0 ≤ (1 - u) * ((5 / 8 : ℝ) * (1 - u) ^ 8 + (25 / 4 : ℝ) * u * (1 - u) ^ 7 + (55 / 2 : ℝ) * u ^ 2 * (1 - u) ^ 6 + (70 : ℝ) * u ^ 3 * (1 - u) ^ 5 + (113 : ℝ) * u ^ 4 * (1 - u) ^ 4 + (118 : ℝ) * u ^ 5 * (1 - u) ^ 3 + (77 : ℝ) * u ^ 6 * (1 - u) ^ 2 + (28 : ℝ) * u ^ 7 * (1 - u) + (4 : ℝ) * u ^ 8) := by positivity
  have hid : 2 * (1 + u) * ((5 / 16 : ℝ) * 1 + (-3 / 8 : ℝ) * u ^ 4 + (1 / 16 : ℝ) * u ^ 8) = (1 - u) * ((5 / 8 : ℝ) * (1 - u) ^ 8 + (25 / 4 : ℝ) * u * (1 - u) ^ 7 + (55 / 2 : ℝ) * u ^ 2 * (1 - u) ^ 6 + (70 : ℝ) * u ^ 3 * (1 - u) ^ 5 + (113 : ℝ) * u ^ 4 * (1 - u) ^ 4 + (118 : ℝ) * u ^ 5 * (1 - u) ^ 3 + (77 : ℝ) * u ^ 6 * (1 - u) ^ 2 + (28 : ℝ) * u ^ 7 * (1 - u) + (4 : ℝ) * u ^ 8) := by ring
  linarith

lemma case_d6
    (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f 6) (-(6 : ℝ) * f 6 t) t)
    (hfm : ∀ m < 6, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (6 - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (hΨ0 : ∀ m, Ψ m 0 = 1)
    (hΨd : ∀ t, HasDerivAt (Ψ 6) (-(6 : ℝ) * Ψ 6 t) t)
    (hΨm : ∀ m < 6, ∀ t, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((6 - 1) * (6 - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t)
    (hUhi : ∀ m w t, 6 - 1 ≤ m + w ∨ m = 6 → U m w t = Ψ m t)
    (hU0 : ∀ m w, m + w ≤ 6 - 2 → U m w 0 = 1)
    (hUmw : ∀ m w, 1 ≤ m → m + w ≤ 6 - 2 → ∀ t,
      let k : ℕ := m + w
      let rTot : ℕ := k * (6 - 2) + 2 - m
      let r1 : ℕ := min (k * (6 - m)) rTot
      let r0 : ℕ := rTot - r1
      HasDerivAt (U m w)
        (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t)
    (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ 6 - 2) (t : ℝ) (ht : 0 ≤ t) :
    (m : ℝ) * f (m + 1) t ≤ ((m - 1 : ℕ) : ℝ) * U (m + 1) 0 t + U m 1 t := by
  have hfeq_6 : ∀ s, f 6 s = f6_6 s := by
    apply ode_eq_of_deriv (a := (6 : ℝ)) (rhs := fun _ => 0)
    · simp [hf0, f6_6]
    · intro s; simpa using hfd s
    · intro t
      refine ((hd_e (1 : ℝ) 6 t)).congr_deriv ?_
      simp only [f6_6]; ring
  have hfeq_5 : ∀ s, f 5 s = f6_5 s := by
    apply ode_eq_of_deriv (a := (10 : ℝ)) (rhs := fun s => (5 : ℝ) * f6_6 s)
    · simp [hf0, f6_5]; norm_num
    · intro s
      have h := hfm 5 (by omega) s
      rw [hfeq_6 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((hd_e (5 / 4 : ℝ) 6 t).add (hd_e (-1 / 4 : ℝ) 10 t))).congr_deriv ?_
      simp only [f6_5, f6_6]; ring
  have hfeq_4 : ∀ s, f 4 s = f6_4 s := by
    apply ode_eq_of_deriv (a := (12 : ℝ)) (rhs := fun s => (8 : ℝ) * f6_5 s)
    · simp [hf0, f6_4]; norm_num
    · intro s
      have h := hfm 4 (by omega) s
      rw [hfeq_5 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((hd_e (5 / 3 : ℝ) 6 t).add (hd_e (-1 : ℝ) 10 t)).add (hd_e (1 / 3 : ℝ) 12 t))).congr_deriv ?_
      simp only [f6_4, f6_5]; ring
  have hfeq_3 : ∀ s, f 3 s = f6_3 s := by
    apply ode_eq_of_deriv (a := (12 : ℝ)) (rhs := fun s => (9 : ℝ) * f6_4 s)
    · simp [hf0, f6_3]; norm_num
    · intro s
      have h := hfm 3 (by omega) s
      rw [hfeq_4 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((((hd_e (5 / 2 : ℝ) 6 t).add (hd_e (-9 / 2 : ℝ) 10 t)).add (hd_e (3 : ℝ) 12 t)).add (hd_te (3 : ℝ) 12 t))).congr_deriv ?_
      simp only [f6_3, f6_4]; ring
  have hfeq_2 : ∀ s, f 2 s = f6_2 s := by
    apply ode_eq_of_deriv (a := (10 : ℝ)) (rhs := fun s => (8 : ℝ) * f6_3 s)
    · simp [hf0, f6_2]; norm_num
    · intro s
      have h := hfm 2 (by omega) s
      rw [hfeq_3 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((((hd_e (5 : ℝ) 6 t).add (hd_e (14 : ℝ) 10 t)).add (hd_te (-36 : ℝ) 10 t)).add (hd_e (-18 : ℝ) 12 t)).add (hd_te (-12 : ℝ) 12 t))).congr_deriv ?_
      simp only [f6_2, f6_3]; ring
  have hpeq_6 : ∀ s, Ψ 6 s = psi6_6 s := by
    apply ode_eq_of_deriv (a := (6 : ℝ)) (rhs := fun _ => 0)
    · simp [hΨ0, psi6_6]
    · intro s; simpa using hΨd s
    · intro t
      refine ((hd_e (1 : ℝ) 6 t)).congr_deriv ?_
      simp only [psi6_6]; ring
  have hpeq_5 : ∀ s, Ψ 5 s = psi6_5 s := by
    apply ode_eq_of_deriv (a := (10 : ℝ)) (rhs := fun s => (5 : ℝ) * psi6_6 s)
    · simp [hΨ0, psi6_5]; norm_num
    · intro s
      have h := hΨm 5 (by omega) s
      rw [hpeq_6 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((hd_e (5 / 4 : ℝ) 6 t).add (hd_e (-1 / 4 : ℝ) 10 t))).congr_deriv ?_
      simp only [psi6_5, psi6_6]; ring
  have hpeq_4 : ∀ s, Ψ 4 s = psi6_4 s := by
    apply ode_eq_of_deriv (a := (14 : ℝ)) (rhs := fun s => (10 : ℝ) * psi6_5 s)
    · simp [hΨ0, psi6_4]; norm_num
    · intro s
      have h := hΨm 4 (by omega) s
      rw [hpeq_5 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((hd_e (25 / 16 : ℝ) 6 t).add (hd_e (-5 / 8 : ℝ) 10 t)).add (hd_e (1 / 16 : ℝ) 14 t))).congr_deriv ?_
      simp only [psi6_4, psi6_5]; ring
  have hpeq_3 : ∀ s, Ψ 3 s = psi6_3 s := by
    apply ode_eq_of_deriv (a := (18 : ℝ)) (rhs := fun s => (15 : ℝ) * psi6_4 s)
    · simp [hΨ0, psi6_3]; norm_num
    · intro s
      have h := hΨm 3 (by omega) s
      rw [hpeq_4 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((((hd_e (125 / 64 : ℝ) 6 t).add (hd_e (-75 / 64 : ℝ) 10 t)).add (hd_e (15 / 64 : ℝ) 14 t)).add (hd_e (-1 / 64 : ℝ) 18 t))).congr_deriv ?_
      simp only [psi6_3, psi6_4]; ring
  have hpeq_2 : ∀ s, Ψ 2 s = psi6_2 s := by
    apply ode_eq_of_deriv (a := (22 : ℝ)) (rhs := fun s => (20 : ℝ) * psi6_3 s)
    · simp [hΨ0, psi6_2]; norm_num
    · intro s
      have h := hΨm 2 (by omega) s
      rw [hpeq_3 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((((hd_e (625 / 256 : ℝ) 6 t).add (hd_e (-125 / 64 : ℝ) 10 t)).add (hd_e (75 / 128 : ℝ) 14 t)).add (hd_e (-5 / 64 : ℝ) 18 t)).add (hd_e (1 / 256 : ℝ) 22 t))).congr_deriv ?_
      simp only [psi6_2, psi6_3]; ring
  have hpeq_1 : ∀ s, Ψ 1 s = psi6_1 s := by
    apply ode_eq_of_deriv (a := (26 : ℝ)) (rhs := fun s => (25 : ℝ) * psi6_2 s)
    · simp [hΨ0, psi6_1]; norm_num
    · intro s
      have h := hΨm 1 (by omega) s
      rw [hpeq_2 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((((((hd_e (3125 / 1024 : ℝ) 6 t).add (hd_e (-3125 / 1024 : ℝ) 10 t)).add (hd_e (625 / 512 : ℝ) 14 t)).add (hd_e (-125 / 512 : ℝ) 18 t)).add (hd_e (25 / 1024 : ℝ) 22 t)).add (hd_e (-1 / 1024 : ℝ) 26 t))).congr_deriv ?_
      simp only [psi6_1, psi6_2]; ring
  have hUeq_3_1 : ∀ s, U 3 1 s = U6_3_1 s := by
    apply ode_eq_of_deriv (a := (18 : ℝ)) (rhs := fun s => (12 : ℝ) * psi6_4 s + (3 : ℝ) * psi6_3 s)
    · simp [hU0 3 1 (by omega), U6_3_1]; norm_num
    · intro s
      have h := hUmw 3 1 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((3 + 1) * (6 - 3)) ((3 + 1) * (6 - 2) + 2 - 3) : ℕ) = 12 := by omega
      have h2 : ((3 + 1) * (6 - 2) + 2 - 3 - 12 : ℕ) = 3 := by omega
      simp only [hUhi 4 1 s (by omega), hpeq_4 s, hUhi 3 2 s (by omega), hpeq_3 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine ((((((hd_e (525 / 256 : ℝ) 6 t).add (hd_e (-705 / 512 : ℝ) 10 t)).add (hd_e (93 / 256 : ℝ) 14 t)).add (hd_e (-19 / 512 : ℝ) 18 t)).add (hd_te (-3 / 64 : ℝ) 18 t))).congr_deriv ?_
      simp only [U6_3_1, psi6_4, psi6_3]; ring
  have hUeq_4_0 : ∀ s, U 4 0 s = U6_4_0 s := by
    apply ode_eq_of_deriv (a := (18 : ℝ)) (rhs := fun s => (8 : ℝ) * psi6_5 s + (6 : ℝ) * psi6_4 s)
    · simp [hU0 4 0 (by omega), U6_4_0]; norm_num
    · intro s
      have h := hUmw 4 0 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((4 + 0) * (6 - 4)) ((4 + 0) * (6 - 2) + 2 - 4) : ℕ) = 8 := by omega
      have h2 : ((4 + 0) * (6 - 2) + 2 - 4 - 8 : ℕ) = 6 := by omega
      simp only [hUhi 5 0 s (by omega), hpeq_5 s, hUhi 4 1 s (by omega), hpeq_4 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((hd_e (155 / 96 : ℝ) 6 t).add (hd_e (-23 / 32 : ℝ) 10 t)).add (hd_e (3 / 32 : ℝ) 14 t)).add (hd_e (1 / 96 : ℝ) 18 t))).congr_deriv ?_
      simp only [U6_4_0, psi6_5, psi6_4]; ring
  have hUeq_2_1 : ∀ s, U 2 1 s = U6_2_1 s := by
    apply ode_eq_of_deriv (a := (14 : ℝ)) (rhs := fun s => (12 : ℝ) * U6_3_1 s)
    · simp [hU0 2 1 (by omega), U6_2_1]; norm_num
    · intro s
      have h := hUmw 2 1 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((2 + 1) * (6 - 2)) ((2 + 1) * (6 - 2) + 2 - 2) : ℕ) = 12 := by omega
      have h2 : ((2 + 1) * (6 - 2) + 2 - 2 - 12 : ℕ) = 0 := by omega
      simp only [hUeq_3_1 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((((hd_e (1575 / 512 : ℝ) 6 t).add (hd_e (-2115 / 512 : ℝ) 10 t)).add (hd_e (977 / 512 : ℝ) 14 t)).add (hd_te (279 / 64 : ℝ) 14 t)).add (hd_e (75 / 512 : ℝ) 18 t)).add (hd_te (9 / 64 : ℝ) 18 t))).congr_deriv ?_
      simp only [U6_2_1, U6_3_1]; ring
  have hUeq_3_0 : ∀ s, U 3 0 s = U6_3_0 s := by
    apply ode_eq_of_deriv (a := (14 : ℝ)) (rhs := fun s => (9 : ℝ) * U6_4_0 s + (2 : ℝ) * U6_3_1 s)
    · simp [hU0 3 0 (by omega), U6_3_0]; norm_num
    · intro s
      have h := hUmw 3 0 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((3 + 0) * (6 - 3)) ((3 + 0) * (6 - 2) + 2 - 3) : ℕ) = 9 := by omega
      have h2 : ((3 + 0) * (6 - 2) + 2 - 3 - 9 : ℕ) = 2 := by omega
      simp only [hUeq_4_0 s, hUeq_3_1 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((((hd_e (2385 / 1024 : ℝ) 6 t).add (hd_e (-2361 / 1024 : ℝ) 10 t)).add (hd_e (999 / 1024 : ℝ) 14 t)).add (hd_te (201 / 128 : ℝ) 14 t)).add (hd_e (1 / 1024 : ℝ) 18 t)).add (hd_te (3 / 128 : ℝ) 18 t))).congr_deriv ?_
      simp only [U6_3_0, U6_4_0, U6_3_1]; ring
  have hUeq_1_1 : ∀ s, U 1 1 s = U6_1_1 s := by
    apply ode_eq_of_deriv (a := (10 : ℝ)) (rhs := fun s => (9 : ℝ) * U6_2_1 s)
    · simp [hU0 1 1 (by omega), U6_1_1]; norm_num
    · intro s
      have h := hUmw 1 1 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((1 + 1) * (6 - 1)) ((1 + 1) * (6 - 2) + 2 - 1) : ℕ) = 9 := by omega
      have h2 : ((1 + 1) * (6 - 2) + 2 - 1 - 9 : ℕ) = 0 := by omega
      simp only [hUeq_2_1 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine ((((((((hd_e (14175 / 2048 : ℝ) 6 t).add (hd_e (1033 / 1024 : ℝ) 10 t)).add (hd_te (-19035 / 512 : ℝ) 10 t)).add (hd_e (-13815 / 2048 : ℝ) 14 t)).add (hd_te (-2511 / 256 : ℝ) 14 t)).add (hd_e (-189 / 1024 : ℝ) 18 t)).add (hd_te (-81 / 512 : ℝ) 18 t))).congr_deriv ?_
      simp only [U6_1_1, U6_2_1]; ring
  interval_cases m
  · simpa [hfeq_2 t, hUeq_1_1 t] using gap6_1 t ht
  · simpa [hfeq_3 t, hUeq_3_0 t, hUeq_2_1 t] using gap6_2 t ht
  · simpa [hfeq_4 t, hUeq_4_0 t, hUeq_3_1 t] using gap6_3 t ht
  · simpa [hfeq_5 t, hUhi 5 0 t (by omega), hpeq_5 t, hUhi 4 1 t (by omega), hpeq_4 t] using gap6_4 t ht

private noncomputable def f7_7 (t : ℝ) : ℝ :=
  (1 : ℝ) * Real.exp (-(7 : ℝ) * t)

private noncomputable def f7_6 (t : ℝ) : ℝ :=
  (6 / 5 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-1 / 5 : ℝ) * Real.exp (-(12 : ℝ) * t)

private noncomputable def f7_5 (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-2 / 3 : ℝ) * Real.exp (-(12 : ℝ) * t) + (1 / 6 : ℝ) * Real.exp (-(15 : ℝ) * t)

private noncomputable def f7_4 (t : ℝ) : ℝ :=
  (2 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-2 : ℝ) * Real.exp (-(12 : ℝ) * t) + (2 : ℝ) * Real.exp (-(15 : ℝ) * t) + (-1 : ℝ) * Real.exp (-(16 : ℝ) * t)

private noncomputable def f7_3 (t : ℝ) : ℝ :=
  (3 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-8 : ℝ) * Real.exp (-(12 : ℝ) * t) + (-6 : ℝ) * Real.exp (-(15 : ℝ) * t) + (24 : ℝ) * t * Real.exp (-(15 : ℝ) * t) + (12 : ℝ) * Real.exp (-(16 : ℝ) * t)

private noncomputable def f7_2 (t : ℝ) : ℝ :=
  (6 : ℝ) * Real.exp (-(7 : ℝ) * t) + (95 / 3 : ℝ) * Real.exp (-(12 : ℝ) * t) + (-80 : ℝ) * t * Real.exp (-(12 : ℝ) * t) + (-20 / 3 : ℝ) * Real.exp (-(15 : ℝ) * t) + (-80 : ℝ) * t * Real.exp (-(15 : ℝ) * t) + (-30 : ℝ) * Real.exp (-(16 : ℝ) * t)

private noncomputable def psi7_7 (t : ℝ) : ℝ :=
  (1 : ℝ) * Real.exp (-(7 : ℝ) * t)

private noncomputable def psi7_6 (t : ℝ) : ℝ :=
  (6 / 5 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-1 / 5 : ℝ) * Real.exp (-(12 : ℝ) * t)

private noncomputable def psi7_5 (t : ℝ) : ℝ :=
  (36 / 25 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-12 / 25 : ℝ) * Real.exp (-(12 : ℝ) * t) + (1 / 25 : ℝ) * Real.exp (-(17 : ℝ) * t)

private noncomputable def psi7_4 (t : ℝ) : ℝ :=
  (216 / 125 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-108 / 125 : ℝ) * Real.exp (-(12 : ℝ) * t) + (18 / 125 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-1 / 125 : ℝ) * Real.exp (-(22 : ℝ) * t)

private noncomputable def psi7_3 (t : ℝ) : ℝ :=
  (1296 / 625 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-864 / 625 : ℝ) * Real.exp (-(12 : ℝ) * t) + (216 / 625 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-24 / 625 : ℝ) * Real.exp (-(22 : ℝ) * t) + (1 / 625 : ℝ) * Real.exp (-(27 : ℝ) * t)

private noncomputable def psi7_2 (t : ℝ) : ℝ :=
  (7776 / 3125 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-1296 / 625 : ℝ) * Real.exp (-(12 : ℝ) * t) + (432 / 625 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-72 / 625 : ℝ) * Real.exp (-(22 : ℝ) * t) + (6 / 625 : ℝ) * Real.exp (-(27 : ℝ) * t) + (-1 / 3125 : ℝ) * Real.exp (-(32 : ℝ) * t)

private noncomputable def psi7_1 (t : ℝ) : ℝ :=
  (46656 / 15625 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-46656 / 15625 : ℝ) * Real.exp (-(12 : ℝ) * t) + (3888 / 3125 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-864 / 3125 : ℝ) * Real.exp (-(22 : ℝ) * t) + (108 / 3125 : ℝ) * Real.exp (-(27 : ℝ) * t) + (-36 / 15625 : ℝ) * Real.exp (-(32 : ℝ) * t) + (1 / 15625 : ℝ) * Real.exp (-(37 : ℝ) * t)

private noncomputable def U7_3_2 (t : ℝ) : ℝ :=
  (6696 / 3125 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-4752 / 3125 : ℝ) * Real.exp (-(12 : ℝ) * t) + (1332 / 3125 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-196 / 3125 : ℝ) * Real.exp (-(22 : ℝ) * t) + (9 / 625 : ℝ) * Real.exp (-(27 : ℝ) * t) + (4 / 625 : ℝ) * t * Real.exp (-(27 : ℝ) * t)

private noncomputable def U7_4_1 (t : ℝ) : ℝ :=
  (1107 / 625 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-588 / 625 : ℝ) * Real.exp (-(12 : ℝ) * t) + (219 / 1250 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-8 / 625 : ℝ) * Real.exp (-(22 : ℝ) * t) + (9 / 1250 : ℝ) * Real.exp (-(27 : ℝ) * t)

private noncomputable def U7_5_0 (t : ℝ) : ℝ :=
  (183 / 125 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-194 / 375 : ℝ) * Real.exp (-(12 : ℝ) * t) + (6 / 125 : ℝ) * Real.exp (-(17 : ℝ) * t) + (2 / 375 : ℝ) * Real.exp (-(27 : ℝ) * t)

private noncomputable def U7_3_1 (t : ℝ) : ℝ :=
  (36216 / 15625 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-30648 / 15625 : ℝ) * Real.exp (-(12 : ℝ) * t) + (12756 / 15625 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-2192 / 15625 : ℝ) * Real.exp (-(22 : ℝ) * t) + (-1228 / 3125 : ℝ) * t * Real.exp (-(22 : ℝ) * t) + (-507 / 15625 : ℝ) * Real.exp (-(27 : ℝ) * t) + (-12 / 3125 : ℝ) * t * Real.exp (-(27 : ℝ) * t)

private noncomputable def U7_4_0 (t : ℝ) : ℝ :=
  (5874 / 3125 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-3704 / 3125 : ℝ) * Real.exp (-(12 : ℝ) * t) + (1017 / 3125 : ℝ) * Real.exp (-(17 : ℝ) * t) + (1 / 625 : ℝ) * Real.exp (-(22 : ℝ) * t) + (-48 / 625 : ℝ) * t * Real.exp (-(22 : ℝ) * t) + (-67 / 3125 : ℝ) * Real.exp (-(27 : ℝ) * t)

private noncomputable def U7_2_1 (t : ℝ) : ℝ :=
  (54324 / 15625 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-91944 / 15625 : ℝ) * Real.exp (-(12 : ℝ) * t) + (84431 / 31250 : ℝ) * Real.exp (-(17 : ℝ) * t) + (38268 / 3125 : ℝ) * t * Real.exp (-(17 : ℝ) * t) + (2052 / 3125 : ℝ) * Real.exp (-(22 : ℝ) * t) + (3684 / 3125 : ℝ) * t * Real.exp (-(22 : ℝ) * t) + (1539 / 31250 : ℝ) * Real.exp (-(27 : ℝ) * t) + (18 / 3125 : ℝ) * t * Real.exp (-(27 : ℝ) * t)

private noncomputable def U7_3_0 (t : ℝ) : ℝ :=
  (212436 / 78125 : ℝ) * Real.exp (-(7 : ℝ) * t) + (-283536 / 78125 : ℝ) * Real.exp (-(12 : ℝ) * t) + (137282 / 78125 : ℝ) * Real.exp (-(17 : ℝ) * t) + (86532 / 15625 : ℝ) * t * Real.exp (-(17 : ℝ) * t) + (1884 / 15625 : ℝ) * Real.exp (-(22 : ℝ) * t) + (5336 / 15625 : ℝ) * t * Real.exp (-(22 : ℝ) * t) + (2523 / 78125 : ℝ) * Real.exp (-(27 : ℝ) * t) + (12 / 15625 : ℝ) * t * Real.exp (-(27 : ℝ) * t)

private noncomputable def U7_1_1 (t : ℝ) : ℝ :=
  (597564 / 78125 : ℝ) * Real.exp (-(7 : ℝ) * t) + (435284 / 78125 : ℝ) * Real.exp (-(12 : ℝ) * t) + (-1011384 / 15625 : ℝ) * t * Real.exp (-(12 : ℝ) * t) + (-1770637 / 156250 : ℝ) * Real.exp (-(17 : ℝ) * t) + (-420948 / 15625 : ℝ) * t * Real.exp (-(17 : ℝ) * t) + (-66561 / 78125 : ℝ) * Real.exp (-(22 : ℝ) * t) + (-20262 / 15625 : ℝ) * t * Real.exp (-(22 : ℝ) * t) + (-5687 / 156250 : ℝ) * Real.exp (-(27 : ℝ) * t) + (-66 / 15625 : ℝ) * t * Real.exp (-(27 : ℝ) * t)

private lemma gap7_1 (t : ℝ) (ht : 0 ≤ t) :
    (1 : ℝ) * f7_2 t ≤ U7_1_1 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : U7_1_1 t - (1 : ℝ) * f7_2 t =
      u ^ 7 * ((128814 / 78125 : ℝ) * 1 + (-6116023 / 234375 : ℝ) * u ^ 5 + (238616 / 15625 : ℝ) * t * u ^ 5 + (20 / 3 : ℝ) * u ^ 8 + (80 : ℝ) * t * u ^ 8 + (30 : ℝ) * u ^ 9 + (-1770637 / 156250 : ℝ) * u ^ 10 + (-420948 / 15625 : ℝ) * t * u ^ 10 + (-66561 / 78125 : ℝ) * u ^ 15 + (-20262 / 15625 : ℝ) * t * u ^ 15 + (-5687 / 156250 : ℝ) * u ^ 20 + (-66 / 15625 : ℝ) * t * u ^ 20) := by
    simp only [U7_1_1, f7_2]
    simp only [show Real.exp (-(7 : ℝ) * t) = u ^ 7 from by simpa [u] using exp_neg_nat_mul 7 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(15 : ℝ) * t) = u ^ 15 from by simpa [u] using exp_neg_nat_mul 15 t, show Real.exp (-(16 : ℝ) * t) = u ^ 16 from by simpa [u] using exp_neg_nat_mul 16 t, show Real.exp (-(17 : ℝ) * t) = u ^ 17 from by simpa [u] using exp_neg_nat_mul 17 t, show Real.exp (-(22 : ℝ) * t) = u ^ 22 from by simpa [u] using exp_neg_nat_mul 22 t, show Real.exp (-(27 : ℝ) * t) = u ^ 27 from by simpa [u] using exp_neg_nat_mul 27 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((128814 / 78125 : ℝ) * 1 + (-6116023 / 234375 : ℝ) * u ^ 5 + (238616 / 15625 : ℝ) * t * u ^ 5 + (20 / 3 : ℝ) * u ^ 8 + (80 : ℝ) * t * u ^ 8 + (30 : ℝ) * u ^ 9 + (-1770637 / 156250 : ℝ) * u ^ 10 + (-420948 / 15625 : ℝ) * t * u ^ 10 + (-66561 / 78125 : ℝ) * u ^ 15 + (-20262 / 15625 : ℝ) * t * u ^ 15 + (-5687 / 156250 : ℝ) * u ^ 20 + (-66 / 15625 : ℝ) * t * u ^ 20) by
    have hpos : 0 ≤ ((128814 / 78125 : ℝ) * 1 + (-6116023 / 234375 : ℝ) * u ^ 5 + (238616 / 15625 : ℝ) * t * u ^ 5 + (20 / 3 : ℝ) * u ^ 8 + (80 : ℝ) * t * u ^ 8 + (30 : ℝ) * u ^ 9 + (-1770637 / 156250 : ℝ) * u ^ 10 + (-420948 / 15625 : ℝ) * t * u ^ 10 + (-66561 / 78125 : ℝ) * u ^ 15 + (-20262 / 15625 : ℝ) * t * u ^ 15 + (-5687 / 156250 : ℝ) * u ^ 20 + (-66 / 15625 : ℝ) * t * u ^ 20) := by nlinarith
    have hprod : 0 ≤ u ^ 7 * ((128814 / 78125 : ℝ) * 1 + (-6116023 / 234375 : ℝ) * u ^ 5 + (238616 / 15625 : ℝ) * t * u ^ 5 + (20 / 3 : ℝ) * u ^ 8 + (80 : ℝ) * t * u ^ 8 + (30 : ℝ) * u ^ 9 + (-1770637 / 156250 : ℝ) * u ^ 10 + (-420948 / 15625 : ℝ) * t * u ^ 10 + (-66561 / 78125 : ℝ) * u ^ 15 + (-20262 / 15625 : ℝ) * t * u ^ 15 + (-5687 / 156250 : ℝ) * u ^ 20 + (-66 / 15625 : ℝ) * t * u ^ 20) := mul_nonneg (by positivity) hpos
    linarith
  have htb0 : 4 * (238616 / 15625 : ℝ) * (1 - u) * u ^ 5 ≤ 2 * (238616 / 15625 : ℝ) * (t * (1 + u)) * u ^ 5 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (238616 / 15625 : ℝ) * u ^ 5 := by positivity
    nlinarith
  have htb1 : 4 * (80 : ℝ) * (1 - u) * u ^ 8 ≤ 2 * (80 : ℝ) * (t * (1 + u)) * u ^ 8 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (80 : ℝ) * u ^ 8 := by positivity
    nlinarith
  have htb2 : (420948 / 15625 : ℝ) * (1 + u) * (2 * u * t) * u ^ 9 ≤ (420948 / 15625 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 9 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (420948 / 15625 : ℝ) * (1 + u) * u ^ 9 := by positivity
    nlinarith
  have htb3 : (20262 / 15625 : ℝ) * (1 + u) * (2 * u * t) * u ^ 14 ≤ (20262 / 15625 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 14 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (20262 / 15625 : ℝ) * (1 + u) * u ^ 14 := by positivity
    nlinarith
  have htb4 : (66 / 15625 : ℝ) * (1 + u) * (2 * u * t) * u ^ 19 ≤ (66 / 15625 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 19 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (66 / 15625 : ℝ) * (1 + u) * u ^ 19 := by positivity
    nlinarith
  have hbern : 0 ≤ (1 - u) * ((257628 / 78125 : ℝ) * (1 - u) ^ 21 + (5925444 / 78125 : ℝ) * u * (1 - u) ^ 20 + (64922256 / 78125 : ℝ) * u ^ 2 * (1 - u) ^ 19 + (3606792 / 625 : ℝ) * u ^ 3 * (1 - u) ^ 18 + (445438812 / 15625 : ℝ) * u ^ 4 * (1 - u) ^ 17 + (4996184582 / 46875 : ℝ) * u ^ 5 * (1 - u) ^ 16 + (4893566996 / 15625 : ℝ) * u ^ 6 * (1 - u) ^ 15 + (34721854096 / 46875 : ℝ) * u ^ 7 * (1 - u) ^ 14 + (2682608432 / 1875 : ℝ) * u ^ 8 * (1 - u) ^ 13 + (35523093312 / 15625 : ℝ) * u ^ 9 * (1 - u) ^ 12 + (139563312421 / 46875 : ℝ) * u ^ 10 * (1 - u) ^ 11 + (50075223391 / 15625 : ℝ) * u ^ 11 * (1 - u) ^ 10 + (44024992699 / 15625 : ℝ) * u ^ 12 * (1 - u) ^ 9 + (6263937329 / 3125 : ℝ) * u ^ 13 * (1 - u) ^ 8 + (53430267986 / 46875 : ℝ) * u ^ 14 * (1 - u) ^ 7 + (7973796374 / 15625 : ℝ) * u ^ 15 * (1 - u) ^ 6 + (8280015946 / 46875 : ℝ) * u ^ 16 * (1 - u) ^ 5 + (2168578244 / 46875 : ℝ) * u ^ 17 * (1 - u) ^ 4 + (27889737 / 3125 : ℝ) * u ^ 18 * (1 - u) ^ 3 + (56863207 / 46875 : ℝ) * u ^ 19 * (1 - u) ^ 2 + (104 : ℝ) * u ^ 20 * (1 - u) + (4 : ℝ) * u ^ 21) := by positivity
  have hid : 2 * (1 + u) * ((128814 / 78125 : ℝ) * 1 + (-6116023 / 234375 : ℝ) * u ^ 5 + (20 / 3 : ℝ) * u ^ 8 + (30 : ℝ) * u ^ 9 + (-1770637 / 156250 : ℝ) * u ^ 10 + (-66561 / 78125 : ℝ) * u ^ 15 + (-5687 / 156250 : ℝ) * u ^ 20) + 4 * (238616 / 15625 : ℝ) * (1 - u) * u ^ 5 + 4 * (80 : ℝ) * (1 - u) * u ^ 8 + - ((420948 / 15625 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 9) + - ((20262 / 15625 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 14) + - ((66 / 15625 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 19) = (1 - u) * ((257628 / 78125 : ℝ) * (1 - u) ^ 21 + (5925444 / 78125 : ℝ) * u * (1 - u) ^ 20 + (64922256 / 78125 : ℝ) * u ^ 2 * (1 - u) ^ 19 + (3606792 / 625 : ℝ) * u ^ 3 * (1 - u) ^ 18 + (445438812 / 15625 : ℝ) * u ^ 4 * (1 - u) ^ 17 + (4996184582 / 46875 : ℝ) * u ^ 5 * (1 - u) ^ 16 + (4893566996 / 15625 : ℝ) * u ^ 6 * (1 - u) ^ 15 + (34721854096 / 46875 : ℝ) * u ^ 7 * (1 - u) ^ 14 + (2682608432 / 1875 : ℝ) * u ^ 8 * (1 - u) ^ 13 + (35523093312 / 15625 : ℝ) * u ^ 9 * (1 - u) ^ 12 + (139563312421 / 46875 : ℝ) * u ^ 10 * (1 - u) ^ 11 + (50075223391 / 15625 : ℝ) * u ^ 11 * (1 - u) ^ 10 + (44024992699 / 15625 : ℝ) * u ^ 12 * (1 - u) ^ 9 + (6263937329 / 3125 : ℝ) * u ^ 13 * (1 - u) ^ 8 + (53430267986 / 46875 : ℝ) * u ^ 14 * (1 - u) ^ 7 + (7973796374 / 15625 : ℝ) * u ^ 15 * (1 - u) ^ 6 + (8280015946 / 46875 : ℝ) * u ^ 16 * (1 - u) ^ 5 + (2168578244 / 46875 : ℝ) * u ^ 17 * (1 - u) ^ 4 + (27889737 / 3125 : ℝ) * u ^ 18 * (1 - u) ^ 3 + (56863207 / 46875 : ℝ) * u ^ 19 * (1 - u) ^ 2 + (104 : ℝ) * u ^ 20 * (1 - u) + (4 : ℝ) * u ^ 21) := by ring
  linarith

private lemma gap7_2 (t : ℝ) (ht : 0 ≤ t) :
    (2 : ℝ) * f7_3 t ≤ (1 : ℝ) * U7_3_0 t + U7_2_1 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : (1 : ℝ) * U7_3_0 t + U7_2_1 t - (2 : ℝ) * f7_3 t =
      u ^ 7 * ((15306 / 78125 : ℝ) * 1 + (506744 / 78125 : ℝ) * u ^ 5 + (12 : ℝ) * u ^ 8 + (-48 : ℝ) * t * u ^ 8 + (-24 : ℝ) * u ^ 9 + (696719 / 156250 : ℝ) * u ^ 10 + (277872 / 15625 : ℝ) * t * u ^ 10 + (12144 / 15625 : ℝ) * u ^ 15 + (23756 / 15625 : ℝ) * t * u ^ 15 + (12741 / 156250 : ℝ) * u ^ 20 + (102 / 15625 : ℝ) * t * u ^ 20) := by
    simp only [U7_3_0, U7_2_1, f7_3]
    simp only [show Real.exp (-(7 : ℝ) * t) = u ^ 7 from by simpa [u] using exp_neg_nat_mul 7 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(15 : ℝ) * t) = u ^ 15 from by simpa [u] using exp_neg_nat_mul 15 t, show Real.exp (-(16 : ℝ) * t) = u ^ 16 from by simpa [u] using exp_neg_nat_mul 16 t, show Real.exp (-(17 : ℝ) * t) = u ^ 17 from by simpa [u] using exp_neg_nat_mul 17 t, show Real.exp (-(22 : ℝ) * t) = u ^ 22 from by simpa [u] using exp_neg_nat_mul 22 t, show Real.exp (-(27 : ℝ) * t) = u ^ 27 from by simpa [u] using exp_neg_nat_mul 27 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((15306 / 78125 : ℝ) * 1 + (506744 / 78125 : ℝ) * u ^ 5 + (12 : ℝ) * u ^ 8 + (-48 : ℝ) * t * u ^ 8 + (-24 : ℝ) * u ^ 9 + (696719 / 156250 : ℝ) * u ^ 10 + (277872 / 15625 : ℝ) * t * u ^ 10 + (12144 / 15625 : ℝ) * u ^ 15 + (23756 / 15625 : ℝ) * t * u ^ 15 + (12741 / 156250 : ℝ) * u ^ 20 + (102 / 15625 : ℝ) * t * u ^ 20) by
    have hpos : 0 ≤ ((15306 / 78125 : ℝ) * 1 + (506744 / 78125 : ℝ) * u ^ 5 + (12 : ℝ) * u ^ 8 + (-48 : ℝ) * t * u ^ 8 + (-24 : ℝ) * u ^ 9 + (696719 / 156250 : ℝ) * u ^ 10 + (277872 / 15625 : ℝ) * t * u ^ 10 + (12144 / 15625 : ℝ) * u ^ 15 + (23756 / 15625 : ℝ) * t * u ^ 15 + (12741 / 156250 : ℝ) * u ^ 20 + (102 / 15625 : ℝ) * t * u ^ 20) := by nlinarith
    have hprod : 0 ≤ u ^ 7 * ((15306 / 78125 : ℝ) * 1 + (506744 / 78125 : ℝ) * u ^ 5 + (12 : ℝ) * u ^ 8 + (-48 : ℝ) * t * u ^ 8 + (-24 : ℝ) * u ^ 9 + (696719 / 156250 : ℝ) * u ^ 10 + (277872 / 15625 : ℝ) * t * u ^ 10 + (12144 / 15625 : ℝ) * u ^ 15 + (23756 / 15625 : ℝ) * t * u ^ 15 + (12741 / 156250 : ℝ) * u ^ 20 + (102 / 15625 : ℝ) * t * u ^ 20) := mul_nonneg (by positivity) hpos
    linarith
  have htb0 : (48 : ℝ) * (1 + u) * (2 * u * t) * u ^ 7 ≤ (48 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 7 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (48 : ℝ) * (1 + u) * u ^ 7 := by positivity
    nlinarith
  have htb1 : 4 * (277872 / 15625 : ℝ) * (1 - u) * u ^ 10 ≤ 2 * (277872 / 15625 : ℝ) * (t * (1 + u)) * u ^ 10 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (277872 / 15625 : ℝ) * u ^ 10 := by positivity
    nlinarith
  have htb2 : 4 * (23756 / 15625 : ℝ) * (1 - u) * u ^ 15 ≤ 2 * (23756 / 15625 : ℝ) * (t * (1 + u)) * u ^ 15 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (23756 / 15625 : ℝ) * u ^ 15 := by positivity
    nlinarith
  have htb3 : 4 * (102 / 15625 : ℝ) * (1 - u) * u ^ 20 ≤ 2 * (102 / 15625 : ℝ) * (t * (1 + u)) * u ^ 20 := by
    have h1 : 2 * (1 - u) ≤ t * (1 + u) := ht1
    have h2 : 0 ≤ 2 * (102 / 15625 : ℝ) * u ^ 20 := by positivity
    nlinarith
  have hbern : 0 ≤ (1 - u) * ((30612 / 78125 : ℝ) * (1 - u) ^ 20 + (673464 / 78125 : ℝ) * u * (1 - u) ^ 19 + (1408152 / 15625 : ℝ) * u ^ 2 * (1 - u) ^ 18 + (9306048 / 15625 : ℝ) * u ^ 3 * (1 - u) ^ 17 + (1744884 / 625 : ℝ) * u ^ 4 * (1 - u) ^ 16 + (772252216 / 78125 : ℝ) * u ^ 5 * (1 - u) ^ 15 + (2152967312 / 78125 : ℝ) * u ^ 6 * (1 - u) ^ 14 + (975831072 / 15625 : ℝ) * u ^ 7 * (1 - u) ^ 13 + (1844374528 / 15625 : ℝ) * u ^ 8 * (1 - u) ^ 12 + (118367312 / 625 : ℝ) * u ^ 9 * (1 - u) ^ 11 + (810670583 / 3125 : ℝ) * u ^ 10 * (1 - u) ^ 10 + (4702058852 / 15625 : ℝ) * u ^ 11 * (1 - u) ^ 9 + (181327467 / 625 : ℝ) * u ^ 12 * (1 - u) ^ 8 + (708710766 / 3125 : ℝ) * u ^ 13 * (1 - u) ^ 7 + (437071582 / 3125 : ℝ) * u ^ 14 * (1 - u) ^ 6 + (1031837328 / 15625 : ℝ) * u ^ 15 * (1 - u) ^ 5 + (360014506 / 15625 : ℝ) * u ^ 16 * (1 - u) ^ 4 + (17741532 / 3125 : ℝ) * u ^ 17 * (1 - u) ^ 3 + (2903843 / 3125 : ℝ) * u ^ 18 * (1 - u) ^ 2 + (92 : ℝ) * u ^ 19 * (1 - u) + (4 : ℝ) * u ^ 20) := by positivity
  have hid : 2 * (1 + u) * ((15306 / 78125 : ℝ) * 1 + (506744 / 78125 : ℝ) * u ^ 5 + (12 : ℝ) * u ^ 8 + (-24 : ℝ) * u ^ 9 + (696719 / 156250 : ℝ) * u ^ 10 + (12144 / 15625 : ℝ) * u ^ 15 + (12741 / 156250 : ℝ) * u ^ 20) + - ((48 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 7) + 4 * (277872 / 15625 : ℝ) * (1 - u) * u ^ 10 + 4 * (23756 / 15625 : ℝ) * (1 - u) * u ^ 15 + 4 * (102 / 15625 : ℝ) * (1 - u) * u ^ 20 = (1 - u) * ((30612 / 78125 : ℝ) * (1 - u) ^ 20 + (673464 / 78125 : ℝ) * u * (1 - u) ^ 19 + (1408152 / 15625 : ℝ) * u ^ 2 * (1 - u) ^ 18 + (9306048 / 15625 : ℝ) * u ^ 3 * (1 - u) ^ 17 + (1744884 / 625 : ℝ) * u ^ 4 * (1 - u) ^ 16 + (772252216 / 78125 : ℝ) * u ^ 5 * (1 - u) ^ 15 + (2152967312 / 78125 : ℝ) * u ^ 6 * (1 - u) ^ 14 + (975831072 / 15625 : ℝ) * u ^ 7 * (1 - u) ^ 13 + (1844374528 / 15625 : ℝ) * u ^ 8 * (1 - u) ^ 12 + (118367312 / 625 : ℝ) * u ^ 9 * (1 - u) ^ 11 + (810670583 / 3125 : ℝ) * u ^ 10 * (1 - u) ^ 10 + (4702058852 / 15625 : ℝ) * u ^ 11 * (1 - u) ^ 9 + (181327467 / 625 : ℝ) * u ^ 12 * (1 - u) ^ 8 + (708710766 / 3125 : ℝ) * u ^ 13 * (1 - u) ^ 7 + (437071582 / 3125 : ℝ) * u ^ 14 * (1 - u) ^ 6 + (1031837328 / 15625 : ℝ) * u ^ 15 * (1 - u) ^ 5 + (360014506 / 15625 : ℝ) * u ^ 16 * (1 - u) ^ 4 + (17741532 / 3125 : ℝ) * u ^ 17 * (1 - u) ^ 3 + (2903843 / 3125 : ℝ) * u ^ 18 * (1 - u) ^ 2 + (92 : ℝ) * u ^ 19 * (1 - u) + (4 : ℝ) * u ^ 20) := by ring
  linarith

private lemma gap7_3 (t : ℝ) (ht : 0 ≤ t) :
    (3 : ℝ) * f7_4 t ≤ (2 : ℝ) * U7_4_0 t + U7_3_1 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : (2 : ℝ) * U7_4_0 t + U7_3_1 t - (3 : ℝ) * f7_4 t =
      u ^ 7 * ((1206 / 15625 : ℝ) * 1 + (26062 / 15625 : ℝ) * u ^ 5 + (-6 : ℝ) * u ^ 8 + (3 : ℝ) * u ^ 9 + (22926 / 15625 : ℝ) * u ^ 10 + (-2142 / 15625 : ℝ) * u ^ 15 + (-1708 / 3125 : ℝ) * t * u ^ 15 + (-1177 / 15625 : ℝ) * u ^ 20 + (-12 / 3125 : ℝ) * t * u ^ 20) := by
    simp only [U7_4_0, U7_3_1, f7_4]
    simp only [show Real.exp (-(7 : ℝ) * t) = u ^ 7 from by simpa [u] using exp_neg_nat_mul 7 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(15 : ℝ) * t) = u ^ 15 from by simpa [u] using exp_neg_nat_mul 15 t, show Real.exp (-(16 : ℝ) * t) = u ^ 16 from by simpa [u] using exp_neg_nat_mul 16 t, show Real.exp (-(17 : ℝ) * t) = u ^ 17 from by simpa [u] using exp_neg_nat_mul 17 t, show Real.exp (-(22 : ℝ) * t) = u ^ 22 from by simpa [u] using exp_neg_nat_mul 22 t, show Real.exp (-(27 : ℝ) * t) = u ^ 27 from by simpa [u] using exp_neg_nat_mul 27 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((1206 / 15625 : ℝ) * 1 + (26062 / 15625 : ℝ) * u ^ 5 + (-6 : ℝ) * u ^ 8 + (3 : ℝ) * u ^ 9 + (22926 / 15625 : ℝ) * u ^ 10 + (-2142 / 15625 : ℝ) * u ^ 15 + (-1708 / 3125 : ℝ) * t * u ^ 15 + (-1177 / 15625 : ℝ) * u ^ 20 + (-12 / 3125 : ℝ) * t * u ^ 20) by
    have hpos : 0 ≤ ((1206 / 15625 : ℝ) * 1 + (26062 / 15625 : ℝ) * u ^ 5 + (-6 : ℝ) * u ^ 8 + (3 : ℝ) * u ^ 9 + (22926 / 15625 : ℝ) * u ^ 10 + (-2142 / 15625 : ℝ) * u ^ 15 + (-1708 / 3125 : ℝ) * t * u ^ 15 + (-1177 / 15625 : ℝ) * u ^ 20 + (-12 / 3125 : ℝ) * t * u ^ 20) := by nlinarith
    have hprod : 0 ≤ u ^ 7 * ((1206 / 15625 : ℝ) * 1 + (26062 / 15625 : ℝ) * u ^ 5 + (-6 : ℝ) * u ^ 8 + (3 : ℝ) * u ^ 9 + (22926 / 15625 : ℝ) * u ^ 10 + (-2142 / 15625 : ℝ) * u ^ 15 + (-1708 / 3125 : ℝ) * t * u ^ 15 + (-1177 / 15625 : ℝ) * u ^ 20 + (-12 / 3125 : ℝ) * t * u ^ 20) := mul_nonneg (by positivity) hpos
    linarith
  have htb0 : (1708 / 3125 : ℝ) * (1 + u) * (2 * u * t) * u ^ 14 ≤ (1708 / 3125 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 14 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (1708 / 3125 : ℝ) * (1 + u) * u ^ 14 := by positivity
    nlinarith
  have htb1 : (12 / 3125 : ℝ) * (1 + u) * (2 * u * t) * u ^ 19 ≤ (12 / 3125 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 19 := by
    have h1 : 2 * u * t ≤ 1 - u ^ 2 := ht2
    have h2 : 0 ≤ (12 / 3125 : ℝ) * (1 + u) * u ^ 19 := by positivity
    nlinarith
  have hbern : 0 ≤ (1 - u) * ((2412 / 15625 : ℝ) * (1 - u) ^ 21 + (55476 / 15625 : ℝ) * u * (1 - u) ^ 20 + (607824 / 15625 : ℝ) * u ^ 2 * (1 - u) ^ 19 + (33768 / 125 : ℝ) * u ^ 3 * (1 - u) ^ 18 + (4170348 / 3125 : ℝ) * u ^ 4 * (1 - u) ^ 17 + (78005552 / 15625 : ℝ) * u ^ 5 * (1 - u) ^ 16 + (229986576 / 15625 : ℝ) * u ^ 6 * (1 - u) ^ 15 + (550159744 / 15625 : ℝ) * u ^ 7 * (1 - u) ^ 14 + (43730572 / 625 : ℝ) * u ^ 8 * (1 - u) ^ 13 + (368224146 / 3125 : ℝ) * u ^ 9 * (1 - u) ^ 12 + (2667936656 / 15625 : ℝ) * u ^ 10 * (1 - u) ^ 11 + (3351175808 / 15625 : ℝ) * u ^ 11 * (1 - u) ^ 10 + (3636795792 / 15625 : ℝ) * u ^ 12 * (1 - u) ^ 9 + (26903978 / 125 : ℝ) * u ^ 13 * (1 - u) ^ 8 + (518602944 / 3125 : ℝ) * u ^ 14 * (1 - u) ^ 7 + (64922616 / 625 : ℝ) * u ^ 15 * (1 - u) ^ 6 + (159852136 / 3125 : ℝ) * u ^ 16 * (1 - u) ^ 5 + (59564806 / 3125 : ℝ) * u ^ 17 * (1 - u) ^ 4 + (3183028 / 625 : ℝ) * u ^ 18 * (1 - u) ^ 3 + (560604 / 625 : ℝ) * u ^ 19 * (1 - u) ^ 2 + (90 : ℝ) * u ^ 20 * (1 - u) + (4 : ℝ) * u ^ 21) := by positivity
  have hid : 2 * (1 + u) * ((1206 / 15625 : ℝ) * 1 + (26062 / 15625 : ℝ) * u ^ 5 + (-6 : ℝ) * u ^ 8 + (3 : ℝ) * u ^ 9 + (22926 / 15625 : ℝ) * u ^ 10 + (-2142 / 15625 : ℝ) * u ^ 15 + (-1177 / 15625 : ℝ) * u ^ 20) + - ((1708 / 3125 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 14) + - ((12 / 3125 : ℝ) * (1 + u) * (1 - u ^ 2) * u ^ 19) = (1 - u) * ((2412 / 15625 : ℝ) * (1 - u) ^ 21 + (55476 / 15625 : ℝ) * u * (1 - u) ^ 20 + (607824 / 15625 : ℝ) * u ^ 2 * (1 - u) ^ 19 + (33768 / 125 : ℝ) * u ^ 3 * (1 - u) ^ 18 + (4170348 / 3125 : ℝ) * u ^ 4 * (1 - u) ^ 17 + (78005552 / 15625 : ℝ) * u ^ 5 * (1 - u) ^ 16 + (229986576 / 15625 : ℝ) * u ^ 6 * (1 - u) ^ 15 + (550159744 / 15625 : ℝ) * u ^ 7 * (1 - u) ^ 14 + (43730572 / 625 : ℝ) * u ^ 8 * (1 - u) ^ 13 + (368224146 / 3125 : ℝ) * u ^ 9 * (1 - u) ^ 12 + (2667936656 / 15625 : ℝ) * u ^ 10 * (1 - u) ^ 11 + (3351175808 / 15625 : ℝ) * u ^ 11 * (1 - u) ^ 10 + (3636795792 / 15625 : ℝ) * u ^ 12 * (1 - u) ^ 9 + (26903978 / 125 : ℝ) * u ^ 13 * (1 - u) ^ 8 + (518602944 / 3125 : ℝ) * u ^ 14 * (1 - u) ^ 7 + (64922616 / 625 : ℝ) * u ^ 15 * (1 - u) ^ 6 + (159852136 / 3125 : ℝ) * u ^ 16 * (1 - u) ^ 5 + (59564806 / 3125 : ℝ) * u ^ 17 * (1 - u) ^ 4 + (3183028 / 625 : ℝ) * u ^ 18 * (1 - u) ^ 3 + (560604 / 625 : ℝ) * u ^ 19 * (1 - u) ^ 2 + (90 : ℝ) * u ^ 20 * (1 - u) + (4 : ℝ) * u ^ 21) := by ring
  linarith

private lemma gap7_4 (t : ℝ) (ht : 0 ≤ t) :
    (4 : ℝ) * f7_5 t ≤ (3 : ℝ) * U7_5_0 t + U7_4_1 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : (3 : ℝ) * U7_5_0 t + U7_4_1 t - (4 : ℝ) * f7_5 t =
      u ^ 7 * ((102 / 625 : ℝ) * 1 + (326 / 1875 : ℝ) * u ^ 5 + (-2 / 3 : ℝ) * u ^ 8 + (399 / 1250 : ℝ) * u ^ 10 + (-8 / 625 : ℝ) * u ^ 15 + (29 / 1250 : ℝ) * u ^ 20) := by
    simp only [U7_5_0, U7_4_1, f7_5]
    simp only [show Real.exp (-(7 : ℝ) * t) = u ^ 7 from by simpa [u] using exp_neg_nat_mul 7 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(15 : ℝ) * t) = u ^ 15 from by simpa [u] using exp_neg_nat_mul 15 t, show Real.exp (-(17 : ℝ) * t) = u ^ 17 from by simpa [u] using exp_neg_nat_mul 17 t, show Real.exp (-(22 : ℝ) * t) = u ^ 22 from by simpa [u] using exp_neg_nat_mul 22 t, show Real.exp (-(27 : ℝ) * t) = u ^ 27 from by simpa [u] using exp_neg_nat_mul 27 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((102 / 625 : ℝ) * 1 + (326 / 1875 : ℝ) * u ^ 5 + (-2 / 3 : ℝ) * u ^ 8 + (399 / 1250 : ℝ) * u ^ 10 + (-8 / 625 : ℝ) * u ^ 15 + (29 / 1250 : ℝ) * u ^ 20) by
    have hpos : 0 ≤ ((102 / 625 : ℝ) * 1 + (326 / 1875 : ℝ) * u ^ 5 + (-2 / 3 : ℝ) * u ^ 8 + (399 / 1250 : ℝ) * u ^ 10 + (-8 / 625 : ℝ) * u ^ 15 + (29 / 1250 : ℝ) * u ^ 20) := by nlinarith
    have hprod : 0 ≤ u ^ 7 * ((102 / 625 : ℝ) * 1 + (326 / 1875 : ℝ) * u ^ 5 + (-2 / 3 : ℝ) * u ^ 8 + (399 / 1250 : ℝ) * u ^ 10 + (-8 / 625 : ℝ) * u ^ 15 + (29 / 1250 : ℝ) * u ^ 20) := mul_nonneg (by positivity) hpos
    linarith
  have hbern : 0 ≤ (1 - u) * ((204 / 625 : ℝ) * (1 - u) ^ 20 + (4488 / 625 : ℝ) * u * (1 - u) ^ 19 + (9384 / 125 : ℝ) * u ^ 2 * (1 - u) ^ 18 + (62016 / 125 : ℝ) * u ^ 3 * (1 - u) ^ 17 + (11628 / 5 : ℝ) * u ^ 4 * (1 - u) ^ 16 + (3083876 / 375 : ℝ) * u ^ 5 * (1 - u) ^ 15 + (1708364 / 75 : ℝ) * u ^ 6 * (1 - u) ^ 14 + (50652 : ℝ) * u ^ 7 * (1 - u) ^ 13 + (6896368 / 75 : ℝ) * u ^ 8 * (1 - u) ^ 12 + (10337084 / 75 : ℝ) * u ^ 9 * (1 - u) ^ 11 + (4295571 / 25 : ℝ) * u ^ 10 * (1 - u) ^ 10 + (4469952 / 25 : ℝ) * u ^ 11 * (1 - u) ^ 9 + (776371 / 5 : ℝ) * u ^ 12 * (1 - u) ^ 8 + (560034 / 5 : ℝ) * u ^ 13 * (1 - u) ^ 7 + (199246 / 3 : ℝ) * u ^ 14 * (1 - u) ^ 6 + (476956 / 15 : ℝ) * u ^ 15 * (1 - u) ^ 5 + (59746 / 5 : ℝ) * u ^ 16 * (1 - u) ^ 4 + (10120 / 3 : ℝ) * u ^ 17 * (1 - u) ^ 3 + (1997 / 3 : ℝ) * u ^ 18 * (1 - u) ^ 2 + (80 : ℝ) * u ^ 19 * (1 - u) + (4 : ℝ) * u ^ 20) := by positivity
  have hid : 2 * (1 + u) * ((102 / 625 : ℝ) * 1 + (326 / 1875 : ℝ) * u ^ 5 + (-2 / 3 : ℝ) * u ^ 8 + (399 / 1250 : ℝ) * u ^ 10 + (-8 / 625 : ℝ) * u ^ 15 + (29 / 1250 : ℝ) * u ^ 20) = (1 - u) * ((204 / 625 : ℝ) * (1 - u) ^ 20 + (4488 / 625 : ℝ) * u * (1 - u) ^ 19 + (9384 / 125 : ℝ) * u ^ 2 * (1 - u) ^ 18 + (62016 / 125 : ℝ) * u ^ 3 * (1 - u) ^ 17 + (11628 / 5 : ℝ) * u ^ 4 * (1 - u) ^ 16 + (3083876 / 375 : ℝ) * u ^ 5 * (1 - u) ^ 15 + (1708364 / 75 : ℝ) * u ^ 6 * (1 - u) ^ 14 + (50652 : ℝ) * u ^ 7 * (1 - u) ^ 13 + (6896368 / 75 : ℝ) * u ^ 8 * (1 - u) ^ 12 + (10337084 / 75 : ℝ) * u ^ 9 * (1 - u) ^ 11 + (4295571 / 25 : ℝ) * u ^ 10 * (1 - u) ^ 10 + (4469952 / 25 : ℝ) * u ^ 11 * (1 - u) ^ 9 + (776371 / 5 : ℝ) * u ^ 12 * (1 - u) ^ 8 + (560034 / 5 : ℝ) * u ^ 13 * (1 - u) ^ 7 + (199246 / 3 : ℝ) * u ^ 14 * (1 - u) ^ 6 + (476956 / 15 : ℝ) * u ^ 15 * (1 - u) ^ 5 + (59746 / 5 : ℝ) * u ^ 16 * (1 - u) ^ 4 + (10120 / 3 : ℝ) * u ^ 17 * (1 - u) ^ 3 + (1997 / 3 : ℝ) * u ^ 18 * (1 - u) ^ 2 + (80 : ℝ) * u ^ 19 * (1 - u) + (4 : ℝ) * u ^ 20) := by ring
  linarith

private lemma gap7_5 (t : ℝ) (ht : 0 ≤ t) :
    (5 : ℝ) * f7_6 t ≤ (4 : ℝ) * psi7_6 t + psi7_5 t := by
  set u : ℝ := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := by
    simpa [u] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : 2 * (1 - u) ≤ t * (1 + u) := t_ge_tanh ht
  have ht2 : 2 * u * t ≤ 1 - u ^ 2 := t_le_sinh ht
  have hdiff : (4 : ℝ) * psi7_6 t + psi7_5 t - (5 : ℝ) * f7_6 t =
      u ^ 7 * ((6 / 25 : ℝ) * 1 + (-7 / 25 : ℝ) * u ^ 5 + (1 / 25 : ℝ) * u ^ 10) := by
    simp only [psi7_6, psi7_5, f7_6]
    simp only [show Real.exp (-(7 : ℝ) * t) = u ^ 7 from by simpa [u] using exp_neg_nat_mul 7 t, show Real.exp (-(12 : ℝ) * t) = u ^ 12 from by simpa [u] using exp_neg_nat_mul 12 t, show Real.exp (-(17 : ℝ) * t) = u ^ 17 from by simpa [u] using exp_neg_nat_mul 17 t]
    ring
  suffices hmain : 0 ≤ 2 * (1 + u) * ((6 / 25 : ℝ) * 1 + (-7 / 25 : ℝ) * u ^ 5 + (1 / 25 : ℝ) * u ^ 10) by
    have hpos : 0 ≤ ((6 / 25 : ℝ) * 1 + (-7 / 25 : ℝ) * u ^ 5 + (1 / 25 : ℝ) * u ^ 10) := by nlinarith
    have hprod : 0 ≤ u ^ 7 * ((6 / 25 : ℝ) * 1 + (-7 / 25 : ℝ) * u ^ 5 + (1 / 25 : ℝ) * u ^ 10) := mul_nonneg (by positivity) hpos
    linarith
  have hbern : 0 ≤ (1 - u) * ((12 / 25 : ℝ) * (1 - u) ^ 10 + (144 / 25 : ℝ) * u * (1 - u) ^ 9 + (156 / 5 : ℝ) * u ^ 2 * (1 - u) ^ 8 + (504 / 5 : ℝ) * u ^ 3 * (1 - u) ^ 7 + (216 : ℝ) * u ^ 4 * (1 - u) ^ 6 + (322 : ℝ) * u ^ 5 * (1 - u) ^ 5 + (1694 / 5 : ℝ) * u ^ 6 * (1 - u) ^ 4 + (248 : ℝ) * u ^ 7 * (1 - u) ^ 3 + (120 : ℝ) * u ^ 8 * (1 - u) ^ 2 + (34 : ℝ) * u ^ 9 * (1 - u) + (4 : ℝ) * u ^ 10) := by positivity
  have hid : 2 * (1 + u) * ((6 / 25 : ℝ) * 1 + (-7 / 25 : ℝ) * u ^ 5 + (1 / 25 : ℝ) * u ^ 10) = (1 - u) * ((12 / 25 : ℝ) * (1 - u) ^ 10 + (144 / 25 : ℝ) * u * (1 - u) ^ 9 + (156 / 5 : ℝ) * u ^ 2 * (1 - u) ^ 8 + (504 / 5 : ℝ) * u ^ 3 * (1 - u) ^ 7 + (216 : ℝ) * u ^ 4 * (1 - u) ^ 6 + (322 : ℝ) * u ^ 5 * (1 - u) ^ 5 + (1694 / 5 : ℝ) * u ^ 6 * (1 - u) ^ 4 + (248 : ℝ) * u ^ 7 * (1 - u) ^ 3 + (120 : ℝ) * u ^ 8 * (1 - u) ^ 2 + (34 : ℝ) * u ^ 9 * (1 - u) + (4 : ℝ) * u ^ 10) := by ring
  linarith

lemma case_d7
    (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f 7) (-(7 : ℝ) * f 7 t) t)
    (hfm : ∀ m < 7, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (7 - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (hΨ0 : ∀ m, Ψ m 0 = 1)
    (hΨd : ∀ t, HasDerivAt (Ψ 7) (-(7 : ℝ) * Ψ 7 t) t)
    (hΨm : ∀ m < 7, ∀ t, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((7 - 1) * (7 - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t)
    (hUhi : ∀ m w t, 7 - 1 ≤ m + w ∨ m = 7 → U m w t = Ψ m t)
    (hU0 : ∀ m w, m + w ≤ 7 - 2 → U m w 0 = 1)
    (hUmw : ∀ m w, 1 ≤ m → m + w ≤ 7 - 2 → ∀ t,
      let k : ℕ := m + w
      let rTot : ℕ := k * (7 - 2) + 2 - m
      let r1 : ℕ := min (k * (7 - m)) rTot
      let r0 : ℕ := rTot - r1
      HasDerivAt (U m w)
        (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t)
    (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ 7 - 2) (t : ℝ) (ht : 0 ≤ t) :
    (m : ℝ) * f (m + 1) t ≤ ((m - 1 : ℕ) : ℝ) * U (m + 1) 0 t + U m 1 t := by
  have hfeq_7 : ∀ s, f 7 s = f7_7 s := by
    apply ode_eq_of_deriv (a := (7 : ℝ)) (rhs := fun _ => 0)
    · simp [hf0, f7_7]
    · intro s; simpa using hfd s
    · intro t
      refine ((hd_e (1 : ℝ) 7 t)).congr_deriv ?_
      simp only [f7_7]; ring
  have hfeq_6 : ∀ s, f 6 s = f7_6 s := by
    apply ode_eq_of_deriv (a := (12 : ℝ)) (rhs := fun s => (6 : ℝ) * f7_7 s)
    · simp [hf0, f7_6]; norm_num
    · intro s
      have h := hfm 6 (by omega) s
      rw [hfeq_7 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((hd_e (6 / 5 : ℝ) 7 t).add (hd_e (-1 / 5 : ℝ) 12 t))).congr_deriv ?_
      simp only [f7_6, f7_7]; ring
  have hfeq_5 : ∀ s, f 5 s = f7_5 s := by
    apply ode_eq_of_deriv (a := (15 : ℝ)) (rhs := fun s => (10 : ℝ) * f7_6 s)
    · simp [hf0, f7_5]; norm_num
    · intro s
      have h := hfm 5 (by omega) s
      rw [hfeq_6 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((hd_e (3 / 2 : ℝ) 7 t).add (hd_e (-2 / 3 : ℝ) 12 t)).add (hd_e (1 / 6 : ℝ) 15 t))).congr_deriv ?_
      simp only [f7_5, f7_6]; ring
  have hfeq_4 : ∀ s, f 4 s = f7_4 s := by
    apply ode_eq_of_deriv (a := (16 : ℝ)) (rhs := fun s => (12 : ℝ) * f7_5 s)
    · simp [hf0, f7_4]; norm_num
    · intro s
      have h := hfm 4 (by omega) s
      rw [hfeq_5 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((((hd_e (2 : ℝ) 7 t).add (hd_e (-2 : ℝ) 12 t)).add (hd_e (2 : ℝ) 15 t)).add (hd_e (-1 : ℝ) 16 t))).congr_deriv ?_
      simp only [f7_4, f7_5]; ring
  have hfeq_3 : ∀ s, f 3 s = f7_3 s := by
    apply ode_eq_of_deriv (a := (15 : ℝ)) (rhs := fun s => (12 : ℝ) * f7_4 s)
    · simp [hf0, f7_3]; norm_num
    · intro s
      have h := hfm 3 (by omega) s
      rw [hfeq_4 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((((hd_e (3 : ℝ) 7 t).add (hd_e (-8 : ℝ) 12 t)).add (hd_e (-6 : ℝ) 15 t)).add (hd_te (24 : ℝ) 15 t)).add (hd_e (12 : ℝ) 16 t))).congr_deriv ?_
      simp only [f7_3, f7_4]; ring
  have hfeq_2 : ∀ s, f 2 s = f7_2 s := by
    apply ode_eq_of_deriv (a := (12 : ℝ)) (rhs := fun s => (10 : ℝ) * f7_3 s)
    · simp [hf0, f7_2]; norm_num
    · intro s
      have h := hfm 2 (by omega) s
      rw [hfeq_3 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((((((hd_e (6 : ℝ) 7 t).add (hd_e (95 / 3 : ℝ) 12 t)).add (hd_te (-80 : ℝ) 12 t)).add (hd_e (-20 / 3 : ℝ) 15 t)).add (hd_te (-80 : ℝ) 15 t)).add (hd_e (-30 : ℝ) 16 t))).congr_deriv ?_
      simp only [f7_2, f7_3]; ring
  have hpeq_7 : ∀ s, Ψ 7 s = psi7_7 s := by
    apply ode_eq_of_deriv (a := (7 : ℝ)) (rhs := fun _ => 0)
    · simp [hΨ0, psi7_7]
    · intro s; simpa using hΨd s
    · intro t
      refine ((hd_e (1 : ℝ) 7 t)).congr_deriv ?_
      simp only [psi7_7]; ring
  have hpeq_6 : ∀ s, Ψ 6 s = psi7_6 s := by
    apply ode_eq_of_deriv (a := (12 : ℝ)) (rhs := fun s => (6 : ℝ) * psi7_7 s)
    · simp [hΨ0, psi7_6]; norm_num
    · intro s
      have h := hΨm 6 (by omega) s
      rw [hpeq_7 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((hd_e (6 / 5 : ℝ) 7 t).add (hd_e (-1 / 5 : ℝ) 12 t))).congr_deriv ?_
      simp only [psi7_6, psi7_7]; ring
  have hpeq_5 : ∀ s, Ψ 5 s = psi7_5 s := by
    apply ode_eq_of_deriv (a := (17 : ℝ)) (rhs := fun s => (12 : ℝ) * psi7_6 s)
    · simp [hΨ0, psi7_5]; norm_num
    · intro s
      have h := hΨm 5 (by omega) s
      rw [hpeq_6 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((hd_e (36 / 25 : ℝ) 7 t).add (hd_e (-12 / 25 : ℝ) 12 t)).add (hd_e (1 / 25 : ℝ) 17 t))).congr_deriv ?_
      simp only [psi7_5, psi7_6]; ring
  have hpeq_4 : ∀ s, Ψ 4 s = psi7_4 s := by
    apply ode_eq_of_deriv (a := (22 : ℝ)) (rhs := fun s => (18 : ℝ) * psi7_5 s)
    · simp [hΨ0, psi7_4]; norm_num
    · intro s
      have h := hΨm 4 (by omega) s
      rw [hpeq_5 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((((hd_e (216 / 125 : ℝ) 7 t).add (hd_e (-108 / 125 : ℝ) 12 t)).add (hd_e (18 / 125 : ℝ) 17 t)).add (hd_e (-1 / 125 : ℝ) 22 t))).congr_deriv ?_
      simp only [psi7_4, psi7_5]; ring
  have hpeq_3 : ∀ s, Ψ 3 s = psi7_3 s := by
    apply ode_eq_of_deriv (a := (27 : ℝ)) (rhs := fun s => (24 : ℝ) * psi7_4 s)
    · simp [hΨ0, psi7_3]; norm_num
    · intro s
      have h := hΨm 3 (by omega) s
      rw [hpeq_4 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((((hd_e (1296 / 625 : ℝ) 7 t).add (hd_e (-864 / 625 : ℝ) 12 t)).add (hd_e (216 / 625 : ℝ) 17 t)).add (hd_e (-24 / 625 : ℝ) 22 t)).add (hd_e (1 / 625 : ℝ) 27 t))).congr_deriv ?_
      simp only [psi7_3, psi7_4]; ring
  have hpeq_2 : ∀ s, Ψ 2 s = psi7_2 s := by
    apply ode_eq_of_deriv (a := (32 : ℝ)) (rhs := fun s => (30 : ℝ) * psi7_3 s)
    · simp [hΨ0, psi7_2]; norm_num
    · intro s
      have h := hΨm 2 (by omega) s
      rw [hpeq_3 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine (((((((hd_e (7776 / 3125 : ℝ) 7 t).add (hd_e (-1296 / 625 : ℝ) 12 t)).add (hd_e (432 / 625 : ℝ) 17 t)).add (hd_e (-72 / 625 : ℝ) 22 t)).add (hd_e (6 / 625 : ℝ) 27 t)).add (hd_e (-1 / 3125 : ℝ) 32 t))).congr_deriv ?_
      simp only [psi7_2, psi7_3]; ring
  have hpeq_1 : ∀ s, Ψ 1 s = psi7_1 s := by
    apply ode_eq_of_deriv (a := (37 : ℝ)) (rhs := fun s => (36 : ℝ) * psi7_2 s)
    · simp [hΨ0, psi7_1]; norm_num
    · intro s
      have h := hΨm 1 (by omega) s
      rw [hpeq_2 s] at h
      exact h.congr_deriv (by ring)
    · intro t
      refine ((((((((hd_e (46656 / 15625 : ℝ) 7 t).add (hd_e (-46656 / 15625 : ℝ) 12 t)).add (hd_e (3888 / 3125 : ℝ) 17 t)).add (hd_e (-864 / 3125 : ℝ) 22 t)).add (hd_e (108 / 3125 : ℝ) 27 t)).add (hd_e (-36 / 15625 : ℝ) 32 t)).add (hd_e (1 / 15625 : ℝ) 37 t))).congr_deriv ?_
      simp only [psi7_1, psi7_2]; ring
  have hUeq_3_2 : ∀ s, U 3 2 s = U7_3_2 s := by
    apply ode_eq_of_deriv (a := (27 : ℝ)) (rhs := fun s => (20 : ℝ) * psi7_4 s + (4 : ℝ) * psi7_3 s)
    · simp [hU0 3 2 (by omega), U7_3_2]; norm_num
    · intro s
      have h := hUmw 3 2 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((3 + 2) * (7 - 3)) ((3 + 2) * (7 - 2) + 2 - 3) : ℕ) = 20 := by omega
      have h2 : ((3 + 2) * (7 - 2) + 2 - 3 - 20 : ℕ) = 4 := by omega
      simp only [hUhi 4 2 s (by omega), hpeq_4 s, hUhi 3 3 s (by omega), hpeq_3 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((((hd_e (6696 / 3125 : ℝ) 7 t).add (hd_e (-4752 / 3125 : ℝ) 12 t)).add (hd_e (1332 / 3125 : ℝ) 17 t)).add (hd_e (-196 / 3125 : ℝ) 22 t)).add (hd_e (9 / 625 : ℝ) 27 t)).add (hd_te (4 / 625 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_3_2, psi7_4, psi7_3]; ring
  have hUeq_4_1 : ∀ s, U 4 1 s = U7_4_1 s := by
    apply ode_eq_of_deriv (a := (27 : ℝ)) (rhs := fun s => (15 : ℝ) * psi7_5 s + (8 : ℝ) * psi7_4 s)
    · simp [hU0 4 1 (by omega), U7_4_1]; norm_num
    · intro s
      have h := hUmw 4 1 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((4 + 1) * (7 - 4)) ((4 + 1) * (7 - 2) + 2 - 4) : ℕ) = 15 := by omega
      have h2 : ((4 + 1) * (7 - 2) + 2 - 4 - 15 : ℕ) = 8 := by omega
      simp only [hUhi 5 1 s (by omega), hpeq_5 s, hUhi 4 2 s (by omega), hpeq_4 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine ((((((hd_e (1107 / 625 : ℝ) 7 t).add (hd_e (-588 / 625 : ℝ) 12 t)).add (hd_e (219 / 1250 : ℝ) 17 t)).add (hd_e (-8 / 625 : ℝ) 22 t)).add (hd_e (9 / 1250 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_4_1, psi7_5, psi7_4]; ring
  have hUeq_5_0 : ∀ s, U 5 0 s = U7_5_0 s := by
    apply ode_eq_of_deriv (a := (27 : ℝ)) (rhs := fun s => (10 : ℝ) * psi7_6 s + (12 : ℝ) * psi7_5 s)
    · simp [hU0 5 0 (by omega), U7_5_0]; norm_num
    · intro s
      have h := hUmw 5 0 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((5 + 0) * (7 - 5)) ((5 + 0) * (7 - 2) + 2 - 5) : ℕ) = 10 := by omega
      have h2 : ((5 + 0) * (7 - 2) + 2 - 5 - 10 : ℕ) = 12 := by omega
      simp only [hUhi 6 0 s (by omega), hpeq_6 s, hUhi 5 1 s (by omega), hpeq_5 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((hd_e (183 / 125 : ℝ) 7 t).add (hd_e (-194 / 375 : ℝ) 12 t)).add (hd_e (6 / 125 : ℝ) 17 t)).add (hd_e (2 / 375 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_5_0, psi7_6, psi7_5]; ring
  have hUeq_3_1 : ∀ s, U 3 1 s = U7_3_1 s := by
    apply ode_eq_of_deriv (a := (22 : ℝ)) (rhs := fun s => (16 : ℝ) * U7_4_1 s + (3 : ℝ) * U7_3_2 s)
    · simp [hU0 3 1 (by omega), U7_3_1]; norm_num
    · intro s
      have h := hUmw 3 1 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((3 + 1) * (7 - 3)) ((3 + 1) * (7 - 2) + 2 - 3) : ℕ) = 16 := by omega
      have h2 : ((3 + 1) * (7 - 2) + 2 - 3 - 16 : ℕ) = 3 := by omega
      simp only [hUeq_4_1 s, hUeq_3_2 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine ((((((((hd_e (36216 / 15625 : ℝ) 7 t).add (hd_e (-30648 / 15625 : ℝ) 12 t)).add (hd_e (12756 / 15625 : ℝ) 17 t)).add (hd_e (-2192 / 15625 : ℝ) 22 t)).add (hd_te (-1228 / 3125 : ℝ) 22 t)).add (hd_e (-507 / 15625 : ℝ) 27 t)).add (hd_te (-12 / 3125 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_3_1, U7_4_1, U7_3_2]; ring
  have hUeq_4_0 : ∀ s, U 4 0 s = U7_4_0 s := by
    apply ode_eq_of_deriv (a := (22 : ℝ)) (rhs := fun s => (12 : ℝ) * U7_5_0 s + (6 : ℝ) * U7_4_1 s)
    · simp [hU0 4 0 (by omega), U7_4_0]; norm_num
    · intro s
      have h := hUmw 4 0 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((4 + 0) * (7 - 4)) ((4 + 0) * (7 - 2) + 2 - 4) : ℕ) = 12 := by omega
      have h2 : ((4 + 0) * (7 - 2) + 2 - 4 - 12 : ℕ) = 6 := by omega
      simp only [hUeq_5_0 s, hUeq_4_1 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((((hd_e (5874 / 3125 : ℝ) 7 t).add (hd_e (-3704 / 3125 : ℝ) 12 t)).add (hd_e (1017 / 3125 : ℝ) 17 t)).add (hd_e (1 / 625 : ℝ) 22 t)).add (hd_te (-48 / 625 : ℝ) 22 t)).add (hd_e (-67 / 3125 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_4_0, U7_5_0, U7_4_1]; ring
  have hUeq_2_1 : ∀ s, U 2 1 s = U7_2_1 s := by
    apply ode_eq_of_deriv (a := (17 : ℝ)) (rhs := fun s => (15 : ℝ) * U7_3_1 s)
    · simp [hU0 2 1 (by omega), U7_2_1]; norm_num
    · intro s
      have h := hUmw 2 1 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((2 + 1) * (7 - 2)) ((2 + 1) * (7 - 2) + 2 - 2) : ℕ) = 15 := by omega
      have h2 : ((2 + 1) * (7 - 2) + 2 - 2 - 15 : ℕ) = 0 := by omega
      simp only [hUeq_3_1 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((((((hd_e (54324 / 15625 : ℝ) 7 t).add (hd_e (-91944 / 15625 : ℝ) 12 t)).add (hd_e (84431 / 31250 : ℝ) 17 t)).add (hd_te (38268 / 3125 : ℝ) 17 t)).add (hd_e (2052 / 3125 : ℝ) 22 t)).add (hd_te (3684 / 3125 : ℝ) 22 t)).add (hd_e (1539 / 31250 : ℝ) 27 t)).add (hd_te (18 / 3125 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_2_1, U7_3_1]; ring
  have hUeq_3_0 : ∀ s, U 3 0 s = U7_3_0 s := by
    apply ode_eq_of_deriv (a := (17 : ℝ)) (rhs := fun s => (12 : ℝ) * U7_4_0 s + (2 : ℝ) * U7_3_1 s)
    · simp [hU0 3 0 (by omega), U7_3_0]; norm_num
    · intro s
      have h := hUmw 3 0 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((3 + 0) * (7 - 3)) ((3 + 0) * (7 - 2) + 2 - 3) : ℕ) = 12 := by omega
      have h2 : ((3 + 0) * (7 - 2) + 2 - 3 - 12 : ℕ) = 2 := by omega
      simp only [hUeq_4_0 s, hUeq_3_1 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine (((((((((hd_e (212436 / 78125 : ℝ) 7 t).add (hd_e (-283536 / 78125 : ℝ) 12 t)).add (hd_e (137282 / 78125 : ℝ) 17 t)).add (hd_te (86532 / 15625 : ℝ) 17 t)).add (hd_e (1884 / 15625 : ℝ) 22 t)).add (hd_te (5336 / 15625 : ℝ) 22 t)).add (hd_e (2523 / 78125 : ℝ) 27 t)).add (hd_te (12 / 15625 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_3_0, U7_4_0, U7_3_1]; ring
  have hUeq_1_1 : ∀ s, U 1 1 s = U7_1_1 s := by
    apply ode_eq_of_deriv (a := (12 : ℝ)) (rhs := fun s => (11 : ℝ) * U7_2_1 s)
    · simp [hU0 1 1 (by omega), U7_1_1]; norm_num
    · intro s
      have h := hUmw 1 1 (by omega) (by omega) s
      dsimp only at h
      have h1 : (min ((1 + 1) * (7 - 1)) ((1 + 1) * (7 - 2) + 2 - 1) : ℕ) = 11 := by omega
      have h2 : ((1 + 1) * (7 - 2) + 2 - 1 - 11 : ℕ) = 0 := by omega
      simp only [hUeq_2_1 s] at h
      exact h.congr_deriv (by norm_num [h1, h2]; ring)
    · intro t
      refine ((((((((((hd_e (597564 / 78125 : ℝ) 7 t).add (hd_e (435284 / 78125 : ℝ) 12 t)).add (hd_te (-1011384 / 15625 : ℝ) 12 t)).add (hd_e (-1770637 / 156250 : ℝ) 17 t)).add (hd_te (-420948 / 15625 : ℝ) 17 t)).add (hd_e (-66561 / 78125 : ℝ) 22 t)).add (hd_te (-20262 / 15625 : ℝ) 22 t)).add (hd_e (-5687 / 156250 : ℝ) 27 t)).add (hd_te (-66 / 15625 : ℝ) 27 t))).congr_deriv ?_
      simp only [U7_1_1, U7_2_1]; ring
  interval_cases m
  · simpa [hfeq_2 t, hUeq_1_1 t] using gap7_1 t ht
  · simpa [hfeq_3 t, hUeq_3_0 t, hUeq_2_1 t] using gap7_2 t ht
  · simpa [hfeq_4 t, hUeq_4_0 t, hUeq_3_1 t] using gap7_3 t ht
  · simpa [hfeq_5 t, hUeq_5_0 t, hUeq_4_1 t] using gap7_4 t ht
  · simpa [hfeq_6 t, hUhi 6 0 t (by omega), hpeq_6 t, hUhi 5 1 t (by omega), hpeq_5 t] using gap7_5 t ht

end OMA.P_mo_264127_R1_H1

theorem OMA.solution : OMA.R_mo_264127_R1.H1 := by
  intro d hd f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUhi hU0 hUmw m hm1 hmd t ht
  rcases hd with rfl | rfl
  · exact OMA.P_mo_264127_R1_H1.case_d6 f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUhi hU0 hUmw m hm1 hmd t ht
  · exact OMA.P_mo_264127_R1_H1.case_d7 f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUhi hU0 hUmw m hm1 hmd t ht
