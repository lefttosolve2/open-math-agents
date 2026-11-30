import OMAStatements.S_mo_320947
import Mathlib

open OMA.S_mo_320947
open Set Filter Topology

namespace OMA_mo_320947

private def f (p : Point 3) : Point 3 :=
  ![p 0 * (1 - 5 * p 2 ^ 2) - p 1 * p 2,
    p 1 * (1 - 5 * p 2 ^ 2) + p 0 * p 2,
    p 2]

private def w (p : Point 3) : Point 3 :=
  ![p 0 * (p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2) - p 1 * p 2,
    p 1 * (p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2) + p 0 * p 2,
    p 2]

private lemma analyticAt_coord (j : Fin 3) (p : Point 3) :
    AnalyticAt ℝ (fun q : Point 3 => q j) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).analyticAt p

private lemma f_analytic (p : Point 3) (i : Fin 3) :
    AnalyticAt ℝ (fun q => f q i) p := by
  have h0 := analyticAt_coord 0 p
  have h1 := analyticAt_coord 1 p
  have h2 := analyticAt_coord 2 p
  fin_cases i
  · change AnalyticAt ℝ (fun q : Point 3 => q 0 * (1 - 5 * q 2 ^ 2) - q 1 * q 2) p
    exact (h0.mul (analyticAt_const.sub (analyticAt_const.mul (h2.pow 2)))).sub (h1.mul h2)
  · change AnalyticAt ℝ (fun q : Point 3 => q 1 * (1 - 5 * q 2 ^ 2) + q 0 * q 2) p
    exact (h1.mul (analyticAt_const.sub (analyticAt_const.mul (h2.pow 2)))).add (h0.mul h2)
  · exact h2

private lemma jac_f_det_pos (p : Point 3) : 0 < (jac f p).det := by
  have h00 : partialAt (fun q => f q 0) 0 p = 1 - 5 * p 2 ^ 2 := by
    unfold partialAt f
    have hfun : (fun t : ℝ => (Function.update p 0 t) 0 * (1 - 5 * (Function.update p 0 t) 2 ^ 2) -
        (Function.update p 0 t) 1 * (Function.update p 0 t) 2) =
        (fun t : ℝ => t * (1 - 5 * p 2 ^ 2) - p 1 * p 2) := by
      ext t; simp
    change deriv (fun t : ℝ => (Function.update p 0 t) 0 * (1 - 5 * (Function.update p 0 t) 2 ^ 2) -
        (Function.update p 0 t) 1 * (Function.update p 0 t) 2) (p 0) = 1 - 5 * p 2 ^ 2
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => t * (1 - 5 * p 2 ^ 2) - p 1 * p 2)
        (1 * (1 - 5 * p 2 ^ 2) - 0) (p 0) :=
      ((hasDerivAt_id (p 0)).mul_const _).sub (hasDerivAt_const _ _)
    simpa using hd.deriv
  have h01 : partialAt (fun q => f q 0) 1 p = -p 2 := by
    unfold partialAt f
    have hfun : (fun t : ℝ => (Function.update p 1 t) 0 * (1 - 5 * (Function.update p 1 t) 2 ^ 2) -
        (Function.update p 1 t) 1 * (Function.update p 1 t) 2) =
        (fun t : ℝ => p 0 * (1 - 5 * p 2 ^ 2) - t * p 2) := by
      ext t; simp
    change deriv (fun t : ℝ => (Function.update p 1 t) 0 * (1 - 5 * (Function.update p 1 t) 2 ^ 2) -
        (Function.update p 1 t) 1 * (Function.update p 1 t) 2) (p 1) = -p 2
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => p 0 * (1 - 5 * p 2 ^ 2) - t * p 2)
        (0 - 1 * p 2) (p 1) :=
      (hasDerivAt_const _ _).sub ((hasDerivAt_id (p 1)).mul_const _)
    simpa using hd.deriv
  have h10 : partialAt (fun q => f q 1) 0 p = p 2 := by
    unfold partialAt f
    have hfun : (fun t : ℝ => (Function.update p 0 t) 1 * (1 - 5 * (Function.update p 0 t) 2 ^ 2) +
        (Function.update p 0 t) 0 * (Function.update p 0 t) 2) =
        (fun t : ℝ => p 1 * (1 - 5 * p 2 ^ 2) + t * p 2) := by
      ext t; simp
    change deriv (fun t : ℝ => (Function.update p 0 t) 1 * (1 - 5 * (Function.update p 0 t) 2 ^ 2) +
        (Function.update p 0 t) 0 * (Function.update p 0 t) 2) (p 0) = p 2
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => p 1 * (1 - 5 * p 2 ^ 2) + t * p 2)
        (0 + 1 * p 2) (p 0) :=
      (hasDerivAt_const _ _).add ((hasDerivAt_id (p 0)).mul_const _)
    simpa using hd.deriv
  have h11 : partialAt (fun q => f q 1) 1 p = 1 - 5 * p 2 ^ 2 := by
    unfold partialAt f
    have hfun : (fun t : ℝ => (Function.update p 1 t) 1 * (1 - 5 * (Function.update p 1 t) 2 ^ 2) +
        (Function.update p 1 t) 0 * (Function.update p 1 t) 2) =
        (fun t : ℝ => t * (1 - 5 * p 2 ^ 2) + p 0 * p 2) := by
      ext t; simp
    change deriv (fun t : ℝ => (Function.update p 1 t) 1 * (1 - 5 * (Function.update p 1 t) 2 ^ 2) +
        (Function.update p 1 t) 0 * (Function.update p 1 t) 2) (p 1) = 1 - 5 * p 2 ^ 2
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => t * (1 - 5 * p 2 ^ 2) + p 0 * p 2)
        (1 * (1 - 5 * p 2 ^ 2) + 0) (p 1) :=
      ((hasDerivAt_id (p 1)).mul_const _).add (hasDerivAt_const _ _)
    simpa using hd.deriv
  have h20 : partialAt (fun q => f q 2) 0 p = 0 := by
    unfold partialAt f
    have hfun : (fun t : ℝ => (Function.update p 0 t) 2) = fun _ => p 2 := by ext t; simp
    change deriv (fun t : ℝ => (Function.update p 0 t) 2) (p 0) = 0
    rw [hfun, deriv_const]
  have h21 : partialAt (fun q => f q 2) 1 p = 0 := by
    unfold partialAt f
    have hfun : (fun t : ℝ => (Function.update p 1 t) 2) = fun _ => p 2 := by ext t; simp
    change deriv (fun t : ℝ => (Function.update p 1 t) 2) (p 1) = 0
    rw [hfun, deriv_const]
  have h22 : partialAt (fun q => f q 2) 2 p = 1 := by
    unfold partialAt f
    have hfun : (fun t : ℝ => (Function.update p 2 t) 2) = id := by ext t; simp
    change deriv (fun t : ℝ => (Function.update p 2 t) 2) (p 2) = 1
    rw [hfun]
    exact (hasDerivAt_id (p 2)).deriv
  rw [Matrix.det_fin_three]
  dsimp [jac]
  rw [h00, h01, h10, h11, h20, h21, h22]
  nlinarith [sq_nonneg (5 * p 2 ^ 2 - 9 / 10)]

private lemma w_harmonic (p : Point 3) (i : Fin 3) :
    ∑ j : Fin 3, partialAt (partialAt (fun q => w q i) j) j p = 0 := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · have hw00 : partialAt (fun q => w q 0) 0 = fun q => 3 * q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 0 t) 0 * ((Function.update q 0 t) 0 ^ 2 +
          (Function.update q 0 t) 1 ^ 2 - 4 * (Function.update q 0 t) 2 ^ 2) -
          (Function.update q 0 t) 1 * (Function.update q 0 t) 2) =
          (fun t : ℝ => t ^ 3 + t * (q 1 ^ 2 - 4 * q 2 ^ 2) - q 1 * q 2) := by
        ext t; simp; ring
      change deriv (fun t : ℝ => (Function.update q 0 t) 0 * ((Function.update q 0 t) 0 ^ 2 +
          (Function.update q 0 t) 1 ^ 2 - 4 * (Function.update q 0 t) 2 ^ 2) -
          (Function.update q 0 t) 1 * (Function.update q 0 t) 2) (q 0) = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => t ^ 3 + t * (q 1 ^ 2 - 4 * q 2 ^ 2) - q 1 * q 2)
          ((3 : ℕ) * q 0 ^ 2 + 1 * (q 1 ^ 2 - 4 * q 2 ^ 2) - 0) (q 0) :=
        (((hasDerivAt_pow 3 (q 0)).add ((hasDerivAt_id (q 0)).mul_const _))).sub (hasDerivAt_const _ _)
      rw [hd.deriv]; push_cast; ring
    have hw01 : partialAt (fun q => w q 0) 1 = fun q => 2 * q 0 * q 1 - q 2 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 1 t) 0 * ((Function.update q 1 t) 0 ^ 2 +
          (Function.update q 1 t) 1 ^ 2 - 4 * (Function.update q 1 t) 2 ^ 2) -
          (Function.update q 1 t) 1 * (Function.update q 1 t) 2) =
          (fun t : ℝ => q 0 * (q 0 ^ 2 - 4 * q 2 ^ 2) + q 0 * t ^ 2 - t * q 2) := by
        ext t; simp; ring
      change deriv (fun t : ℝ => (Function.update q 1 t) 0 * ((Function.update q 1 t) 0 ^ 2 +
          (Function.update q 1 t) 1 ^ 2 - 4 * (Function.update q 1 t) 2 ^ 2) -
          (Function.update q 1 t) 1 * (Function.update q 1 t) 2) (q 1) = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => q 0 * (q 0 ^ 2 - 4 * q 2 ^ 2) + q 0 * t ^ 2 - t * q 2)
          (0 + q 0 * ((2 : ℕ) * q 1 ^ 1) - 1 * q 2) (q 1) :=
        ((hasDerivAt_const _ _).add ((hasDerivAt_pow 2 (q 1)).const_mul _)).sub
          ((hasDerivAt_id (q 1)).mul_const _)
      rw [hd.deriv]; push_cast; ring
    have hw02 : partialAt (fun q => w q 0) 2 = fun q => -8 * q 0 * q 2 - q 1 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 2 t) 0 * ((Function.update q 2 t) 0 ^ 2 +
          (Function.update q 2 t) 1 ^ 2 - 4 * (Function.update q 2 t) 2 ^ 2) -
          (Function.update q 2 t) 1 * (Function.update q 2 t) 2) =
          (fun t : ℝ => q 0 * (q 0 ^ 2 + q 1 ^ 2) + (-4 * q 0) * t ^ 2 - q 1 * t) := by
        ext t; simp; ring
      change deriv (fun t : ℝ => (Function.update q 2 t) 0 * ((Function.update q 2 t) 0 ^ 2 +
          (Function.update q 2 t) 1 ^ 2 - 4 * (Function.update q 2 t) 2 ^ 2) -
          (Function.update q 2 t) 1 * (Function.update q 2 t) 2) (q 2) = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => q 0 * (q 0 ^ 2 + q 1 ^ 2) + (-4 * q 0) * t ^ 2 - q 1 * t)
          (0 + (-4 * q 0) * ((2 : ℕ) * q 2 ^ 1) - q 1 * 1) (q 2) :=
        ((hasDerivAt_const _ _).add ((hasDerivAt_pow 2 (q 2)).const_mul _)).sub
          ((hasDerivAt_id (q 2)).const_mul _)
      rw [hd.deriv]; push_cast; ring
    change partialAt (partialAt (fun q => w q 0) 0) 0 p +
      partialAt (partialAt (fun q => w q 0) 1) 1 p +
      partialAt (partialAt (fun q => w q 0) 2) 2 p = 0
    rw [hw00, hw01, hw02]
    have d0 : partialAt (fun q => 3 * q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2) 0 p = 6 * p 0 := by
      unfold partialAt
      have hfun : (fun t : ℝ => 3 * (Function.update p 0 t) 0 ^ 2 + (Function.update p 0 t) 1 ^ 2 -
          4 * (Function.update p 0 t) 2 ^ 2) = (fun t : ℝ => 3 * t ^ 2 + (p 1 ^ 2 - 4 * p 2 ^ 2)) := by
        ext t; simp; ring
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => 3 * t ^ 2 + (p 1 ^ 2 - 4 * p 2 ^ 2))
          (3 * ((2 : ℕ) * p 0 ^ 1) + 0) (p 0) :=
        ((hasDerivAt_pow 2 (p 0)).const_mul 3).add (hasDerivAt_const _ _)
      rw [hd.deriv]; push_cast; ring
    have d1 : partialAt (fun q => 2 * q 0 * q 1 - q 2) 1 p = 2 * p 0 := by
      unfold partialAt
      have hfun : (fun t : ℝ => 2 * (Function.update p 1 t) 0 * (Function.update p 1 t) 1 -
          (Function.update p 1 t) 2) = (fun t : ℝ => (2 * p 0) * t - p 2) := by
        ext t; simp
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => (2 * p 0) * t - p 2) ((2 * p 0) * 1 - 0) (p 1) :=
        ((hasDerivAt_id (p 1)).const_mul _).sub (hasDerivAt_const _ _)
      rw [hd.deriv]; ring
    have d2 : partialAt (fun q => -8 * q 0 * q 2 - q 1) 2 p = -8 * p 0 := by
      unfold partialAt
      have hfun : (fun t : ℝ => -8 * (Function.update p 2 t) 0 * (Function.update p 2 t) 2 -
          (Function.update p 2 t) 1) = (fun t : ℝ => (-8 * p 0) * t - p 1) := by
        ext t; simp
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => (-8 * p 0) * t - p 1) ((-8 * p 0) * 1 - 0) (p 2) :=
        ((hasDerivAt_id (p 2)).const_mul _).sub (hasDerivAt_const _ _)
      rw [hd.deriv]; ring
    rw [d0, d1, d2]; ring
  · have hw10 : partialAt (fun q => w q 1) 0 = fun q => 2 * q 0 * q 1 + q 2 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 0 t) 1 * ((Function.update q 0 t) 0 ^ 2 +
          (Function.update q 0 t) 1 ^ 2 - 4 * (Function.update q 0 t) 2 ^ 2) +
          (Function.update q 0 t) 0 * (Function.update q 0 t) 2) =
          (fun t : ℝ => q 1 * (q 1 ^ 2 - 4 * q 2 ^ 2) + q 1 * t ^ 2 + t * q 2) := by
        ext t; simp; ring
      change deriv (fun t : ℝ => (Function.update q 0 t) 1 * ((Function.update q 0 t) 0 ^ 2 +
          (Function.update q 0 t) 1 ^ 2 - 4 * (Function.update q 0 t) 2 ^ 2) +
          (Function.update q 0 t) 0 * (Function.update q 0 t) 2) (q 0) = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => q 1 * (q 1 ^ 2 - 4 * q 2 ^ 2) + q 1 * t ^ 2 + t * q 2)
          (0 + q 1 * ((2 : ℕ) * q 0 ^ 1) + 1 * q 2) (q 0) :=
        ((hasDerivAt_const _ _).add ((hasDerivAt_pow 2 (q 0)).const_mul _)).add
          ((hasDerivAt_id (q 0)).mul_const _)
      rw [hd.deriv]; push_cast; ring
    have hw11 : partialAt (fun q => w q 1) 1 = fun q => q 0 ^ 2 + 3 * q 1 ^ 2 - 4 * q 2 ^ 2 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 1 t) 1 * ((Function.update q 1 t) 0 ^ 2 +
          (Function.update q 1 t) 1 ^ 2 - 4 * (Function.update q 1 t) 2 ^ 2) +
          (Function.update q 1 t) 0 * (Function.update q 1 t) 2) =
          (fun t : ℝ => t ^ 3 + t * (q 0 ^ 2 - 4 * q 2 ^ 2) + q 0 * q 2) := by
        ext t; simp; ring
      change deriv (fun t : ℝ => (Function.update q 1 t) 1 * ((Function.update q 1 t) 0 ^ 2 +
          (Function.update q 1 t) 1 ^ 2 - 4 * (Function.update q 1 t) 2 ^ 2) +
          (Function.update q 1 t) 0 * (Function.update q 1 t) 2) (q 1) = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => t ^ 3 + t * (q 0 ^ 2 - 4 * q 2 ^ 2) + q 0 * q 2)
          ((3 : ℕ) * q 1 ^ 2 + 1 * (q 0 ^ 2 - 4 * q 2 ^ 2) + 0) (q 1) :=
        ((hasDerivAt_pow 3 (q 1)).add ((hasDerivAt_id (q 1)).mul_const _)).add (hasDerivAt_const _ _)
      rw [hd.deriv]; push_cast; ring
    have hw12 : partialAt (fun q => w q 1) 2 = fun q => -8 * q 1 * q 2 + q 0 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 2 t) 1 * ((Function.update q 2 t) 0 ^ 2 +
          (Function.update q 2 t) 1 ^ 2 - 4 * (Function.update q 2 t) 2 ^ 2) +
          (Function.update q 2 t) 0 * (Function.update q 2 t) 2) =
          (fun t : ℝ => q 1 * (q 0 ^ 2 + q 1 ^ 2) + (-4 * q 1) * t ^ 2 + q 0 * t) := by
        ext t; simp; ring
      change deriv (fun t : ℝ => (Function.update q 2 t) 1 * ((Function.update q 2 t) 0 ^ 2 +
          (Function.update q 2 t) 1 ^ 2 - 4 * (Function.update q 2 t) 2 ^ 2) +
          (Function.update q 2 t) 0 * (Function.update q 2 t) 2) (q 2) = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => q 1 * (q 0 ^ 2 + q 1 ^ 2) + (-4 * q 1) * t ^ 2 + q 0 * t)
          (0 + (-4 * q 1) * ((2 : ℕ) * q 2 ^ 1) + q 0 * 1) (q 2) :=
        ((hasDerivAt_const _ _).add ((hasDerivAt_pow 2 (q 2)).const_mul _)).add
          ((hasDerivAt_id (q 2)).const_mul _)
      rw [hd.deriv]; push_cast; ring
    change partialAt (partialAt (fun q => w q 1) 0) 0 p +
      partialAt (partialAt (fun q => w q 1) 1) 1 p +
      partialAt (partialAt (fun q => w q 1) 2) 2 p = 0
    rw [hw10, hw11, hw12]
    have d0 : partialAt (fun q => 2 * q 0 * q 1 + q 2) 0 p = 2 * p 1 := by
      unfold partialAt
      have hfun : (fun t : ℝ => 2 * (Function.update p 0 t) 0 * (Function.update p 0 t) 1 +
          (Function.update p 0 t) 2) = (fun t : ℝ => (2 * p 1) * t + p 2) := by
        ext t; simp; ring
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => (2 * p 1) * t + p 2) ((2 * p 1) * 1 + 0) (p 0) :=
        ((hasDerivAt_id (p 0)).const_mul _).add (hasDerivAt_const _ _)
      rw [hd.deriv]; ring
    have d1 : partialAt (fun q => q 0 ^ 2 + 3 * q 1 ^ 2 - 4 * q 2 ^ 2) 1 p = 6 * p 1 := by
      unfold partialAt
      have hfun : (fun t : ℝ => (Function.update p 1 t) 0 ^ 2 + 3 * (Function.update p 1 t) 1 ^ 2 -
          4 * (Function.update p 1 t) 2 ^ 2) = (fun t : ℝ => 3 * t ^ 2 + (p 0 ^ 2 - 4 * p 2 ^ 2)) := by
        ext t; simp; ring
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => 3 * t ^ 2 + (p 0 ^ 2 - 4 * p 2 ^ 2))
          (3 * ((2 : ℕ) * p 1 ^ 1) + 0) (p 1) :=
        ((hasDerivAt_pow 2 (p 1)).const_mul 3).add (hasDerivAt_const _ _)
      rw [hd.deriv]; push_cast; ring
    have d2 : partialAt (fun q => -8 * q 1 * q 2 + q 0) 2 p = -8 * p 1 := by
      unfold partialAt
      have hfun : (fun t : ℝ => -8 * (Function.update p 2 t) 1 * (Function.update p 2 t) 2 +
          (Function.update p 2 t) 0) = (fun t : ℝ => (-8 * p 1) * t + p 0) := by
        ext t; simp
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => (-8 * p 1) * t + p 0) ((-8 * p 1) * 1 + 0) (p 2) :=
        ((hasDerivAt_id (p 2)).const_mul _).add (hasDerivAt_const _ _)
      rw [hd.deriv]; ring
    rw [d0, d1, d2]; ring
  · have hw20 : partialAt (fun q => w q 2) 0 = fun _ => 0 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 0 t) 2) = fun _ => q 2 := by ext t; simp
      change deriv (fun t : ℝ => (Function.update q 0 t) 2) (q 0) = 0
      rw [hfun, deriv_const]
    have hw21 : partialAt (fun q => w q 2) 1 = fun _ => 0 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 1 t) 2) = fun _ => q 2 := by ext t; simp
      change deriv (fun t : ℝ => (Function.update q 1 t) 2) (q 1) = 0
      rw [hfun, deriv_const]
    have hw22 : partialAt (fun q => w q 2) 2 = fun _ => 1 := by
      ext q; unfold partialAt w
      have hfun : (fun t : ℝ => (Function.update q 2 t) 2) = id := by ext t; simp
      change deriv (fun t : ℝ => (Function.update q 2 t) 2) (q 2) = 1
      rw [hfun]; exact (hasDerivAt_id (q 2)).deriv
    change partialAt (partialAt (fun q => w q 2) 0) 0 p +
      partialAt (partialAt (fun q => w q 2) 1) 1 p +
      partialAt (partialAt (fun q => w q 2) 2) 2 p = 0
    rw [hw20, hw21, hw22]
    simp [partialAt]

private lemma disk_mem_nhds_zero : disk 3 ∈ 𝓝 (0 : Point 3) := by
  rw [Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun p hp => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hp
  change ∑ j : Fin 3, p j ^ 2 ≤ 1
  rw [Fin.sum_univ_three]
  have h0 : |p 0| < 1 / 2 := by simpa [Real.norm_eq_abs] using hp 0
  have h1 : |p 1| < 1 / 2 := by simpa [Real.norm_eq_abs] using hp 1
  have h2 : |p 2| < 1 / 2 := by simpa [Real.norm_eq_abs] using hp 2
  have s0 : p 0 ^ 2 ≤ 1 / 4 := by nlinarith [abs_lt.mp h0]
  have s1 : p 1 ^ 2 ≤ 1 / 4 := by nlinarith [abs_lt.mp h1]
  have s2 : p 2 ^ 2 ≤ 1 / 4 := by nlinarith [abs_lt.mp h2]
  linarith

private lemma diskJac_w_zero :
    ∀ i j : Fin 3, diskJac w 0 i j = if i = 2 ∧ j = 2 then 1 else 0 := by
  have hproj : ∀ k : Fin 3, HasFDerivAt (fun q : Point 3 => q k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) 0 := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt
  have hsq : HasFDerivAt (fun q : Point 3 => q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2)
      (0 : Point 3 →L[ℝ] ℝ) 0 := by
    have h0 : HasFDerivAt (fun q : Point 3 => q 0 ^ 2) (0 : Point 3 →L[ℝ] ℝ) 0 := by
      simpa using (hproj 0).pow 2
    have h1 : HasFDerivAt (fun q : Point 3 => q 1 ^ 2) (0 : Point 3 →L[ℝ] ℝ) 0 := by
      simpa using (hproj 1).pow 2
    have h2 : HasFDerivAt (fun q : Point 3 => q 2 ^ 2) (0 : Point 3 →L[ℝ] ℝ) 0 := by
      simpa using (hproj 2).pow 2
    have hall : HasFDerivAt (fun q : Point 3 => q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2)
        ((0 + 0) - (4 : ℝ) • (0 : Point 3 →L[ℝ] ℝ)) 0 :=
      (h0.add h1).sub (h2.const_mul 4)
    have hzero : ((0 + 0) - (4 : ℝ) • (0 : Point 3 →L[ℝ] ℝ)) = 0 := by simp
    rwa [hzero] at hall
  have hf0 : fderiv ℝ (fun q => w q 0) 0 = 0 := by
    have hall := ((hproj 0).mul hsq).sub ((hproj 1).mul (hproj 2))
    have hfun : (fun q => w q 0) =
        ((fun q : Point 3 => q 0) * (fun q => q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2)) -
        ((fun q : Point 3 => q 1) * (fun q => q 2)) := by ext q; rfl
    rw [hfun, hall.fderiv]
    ext v; simp
  have hf1 : fderiv ℝ (fun q => w q 1) 0 = 0 := by
    have hall := ((hproj 1).mul hsq).add ((hproj 0).mul (hproj 2))
    have hfun : (fun q => w q 1) =
        ((fun q : Point 3 => q 1) * (fun q => q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2)) +
        ((fun q : Point 3 => q 0) * (fun q => q 2)) := by ext q; rfl
    rw [hfun, hall.fderiv]
    ext v; simp
  have hf2 : fderiv ℝ (fun q => w q 2) 0 =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 := (hproj 2).fderiv
  intro i j
  unfold diskJac
  rw [fderivWithin_of_mem_nhds disk_mem_nhds_zero]
  fin_cases i
  · change (fderiv ℝ (fun q => w q 0) 0) (Pi.single j 1) = _
    rw [hf0]; simp
  · change (fderiv ℝ (fun q => w q 1) 0) (Pi.single j 1) = _
    rw [hf1]; simp
  · change (fderiv ℝ (fun q => w q 2) 0) (Pi.single j 1) = _
    rw [hf2]
    fin_cases j <;> simp

private lemma rank_diskJac_w_zero_le_one : (diskJac w 0).rank ≤ 1 := by
  have hle : LinearMap.range (Matrix.mulVecLin (diskJac w 0)) ≤
      Submodule.span ℝ ({Pi.single (2 : Fin 3) (1 : ℝ)} : Set (Fin 3 → ℝ)) := by
    rintro y ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨v 2, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      diskJac_w_zero, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  calc (diskJac w 0).rank
      = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (diskJac w 0))) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ ({Pi.single (2 : Fin 3) (1 : ℝ)} : Set (Fin 3 → ℝ))) :=
        Submodule.finrank_mono hle
    _ ≤ ({Pi.single (2 : Fin 3) (1 : ℝ)} : Set (Fin 3 → ℝ)).toFinset.card := by
        simpa using finrank_span_le_card ({Pi.single (2 : Fin 3) (1 : ℝ)} : Set (Fin 3 → ℝ))
    _ = 1 := by simp

end OMA_mo_320947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320947.main) := by
  intro hmain
  have hdata : DirichletData OMA_mo_320947.f OMA_mo_320947.w := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p _ i
      exact OMA_mo_320947.f_analytic p i
    · intro p _
      exact OMA_mo_320947.jac_f_det_pos p
    · have hcont : Continuous OMA_mo_320947.w := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · change Continuous (fun p : Point 3 => p 0 * (p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2) - p 1 * p 2)
          fun_prop
        · change Continuous (fun p : Point 3 => p 1 * (p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2) + p 0 * p 2)
          fun_prop
        · change Continuous (fun p : Point 3 => p 2)
          fun_prop
      exact hcont.continuousOn
    · intro p _ i
      refine ⟨?_, OMA_mo_320947.w_harmonic p i⟩
      have hcd : ContDiff ℝ 2 (fun q => OMA_mo_320947.w q i) := by
        fin_cases i
        · change ContDiff ℝ 2 (fun q : Point 3 => q 0 * (q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2) - q 1 * q 2)
          fun_prop
        · change ContDiff ℝ 2 (fun q : Point 3 => q 1 * (q 0 ^ 2 + q 1 ^ 2 - 4 * q 2 ^ 2) + q 0 * q 2)
          fun_prop
        · change ContDiff ℝ 2 (fun q : Point 3 => q 2)
          fun_prop
      exact hcd.contDiffAt
    · intro p hp
      unfold radiusSq at hp
      rw [Fin.sum_univ_three] at hp
      ext i
      fin_cases i
      · change p 0 * (p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2) - p 1 * p 2 =
          p 0 * (1 - 5 * p 2 ^ 2) - p 1 * p 2
        have : p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2 = 1 - 5 * p 2 ^ 2 := by linarith
        rw [this]
      · change p 1 * (p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2) + p 0 * p 2 =
          p 1 * (1 - 5 * p 2 ^ 2) + p 0 * p 2
        have : p 0 ^ 2 + p 1 ^ 2 - 4 * p 2 ^ 2 = 1 - 5 * p 2 ^ 2 := by linarith
        rw [this]
      · rfl
  have h1 := (hmain 3 OMA_mo_320947.f OMA_mo_320947.w hdata).1 0 (by
    unfold disk radiusSq; simp)
  have h2 := OMA_mo_320947.rank_diskJac_w_zero_le_one
  omega
