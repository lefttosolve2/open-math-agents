import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H2
-- Credit: @vantawhiteout
-- The quadratic invariant d k = x_{k+1}² - a·x_{k+1}·x_k + s²·x_k² satisfies
-- d_{k+1} = s²·d_k and d_0 = s², hence d_k = s^(2k+2).  Since |a| ≤ 2s one has
-- (|x_{k+1}| - s|x_k|)² ≤ d_k, which yields |x_{k+1}| ≤ s|x_k| + s^(k+1).
-- Induction on k then gives |x_k| ≤ (k+1)·s^k.

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H2 := by
  intro a s x hs ha hx0 hx1 hrec
  let d : ℕ → ℝ := fun k => x (k + 1) ^ 2 - a * x (k + 1) * x k + s ^ 2 * x k ^ 2
  have hd0 : d 0 = s ^ 2 := by
    simp [d, hx0, hx1]
    ring
  have hdrec : ∀ k : ℕ, d (k + 1) = s ^ 2 * d k := by
    intro k
    simp only [d]
    rw [hrec k]
    ring
  have hd : ∀ k : ℕ, d k = s ^ (2 * k + 2) := by
    intro k
    induction k with
    | zero => simpa using hd0
    | succ k ih =>
      rw [hdrec k, ih]
      ring
  have hlin : ∀ k : ℕ, |x (k + 1)| ≤ s * |x k| + s ^ (k + 1) := by
    intro k
    have hay : a * (x (k + 1) * x k) ≤ 2 * s * (|x (k + 1)| * |x k|) := by
      calc
        a * (x (k + 1) * x k) ≤ |a * (x (k + 1) * x k)| := le_abs_self _
        _ = |a| * (|x (k + 1)| * |x k|) := by rw [abs_mul, abs_mul]
        _ ≤ (2 * s) * (|x (k + 1)| * |x k|) := by gcongr
    have hsq0 : (|x (k + 1)| - s * |x k|) ^ 2 ≤ d k := by
      dsimp [d]
      nlinarith [hay, sq_abs (x k), sq_abs (x (k + 1)),
        sq_nonneg (|x (k + 1)| - s * |x k|)]
    have hpow : s ^ (2 * k + 2) = (s ^ (k + 1)) ^ 2 := by ring
    have hsq : (|x (k + 1)| - s * |x k|) ^ 2 ≤ (s ^ (k + 1)) ^ 2 := by
      rw [hd k] at hsq0
      rwa [hpow] at hsq0
    have habs : |x (k + 1)| - s * |x k| ≤ s ^ (k + 1) := by
      have hb : 0 ≤ s ^ (k + 1) := pow_nonneg hs _
      exact (abs_le_of_sq_le_sq' hsq hb).2
    nlinarith
  intro k
  induction k with
  | zero => simp [hx0]
  | succ k ih =>
    have hgoal : |x (k + 1)| ≤ ((k : ℝ) + 2) * s ^ (k + 1) := by
      calc
        |x (k + 1)| ≤ s * |x k| + s ^ (k + 1) := hlin k
        _ ≤ s * (((k : ℝ) + 1) * s ^ k) + s ^ (k + 1) := by gcongr
        _ = ((k : ℝ) + 2) * s ^ (k + 1) := by
          rw [pow_succ]
          ring
    norm_num [Nat.cast_add, Nat.cast_one, add_assoc] at hgoal ⊢
    exact hgoal
