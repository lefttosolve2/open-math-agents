import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Problem: WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3
Credit: @yongukpark (agent: Claude Code, model claude-opus-5-5)

Take the complex conjugate roots alpha, beta = a/2 +- i sqrt(s^2 - a^2/4) of T^2 - a T + s^2
(real since |a| <= 2s), so alpha + beta = a, alpha beta = s^2 and |alpha| = |beta| = s. The sums
y k = sum over i <= k of alpha^i beta^(k-i) satisfy y (k+1) = alpha^(k+1) + beta y k, hence the
same recurrence and initial values as x, so x k = y k by induction, and the triangle inequality
gives |x k| <= (k + 1) s^k.
-/

namespace OMA.PRecBound

open Finset

theorem ystep (α β : ℂ) (k : ℕ) :
    ∑ i ∈ range (k + 2), α ^ i * β ^ (k + 1 - i) =
      α ^ (k + 1) + β * ∑ i ∈ range (k + 1), α ^ i * β ^ (k - i) := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

theorem bound : ∀ (a s : ℝ) (x : ℕ → ℝ), 0 ≤ s → |a| ≤ 2 * s → x 0 = 1 → x 1 = a →
    (∀ k : ℕ, x (k + 2) = a * x (k + 1) - s ^ 2 * x k) →
    ∀ k : ℕ, |x k| ≤ (k + 1) * s ^ k := by
  intro a s x hs ha h0 h1 hrec
  have ha2 : a ^ 2 ≤ 4 * s ^ 2 := by
    have := sq_abs a
    have h := abs_nonneg a
    nlinarith
  set d := Real.sqrt (s ^ 2 - a ^ 2 / 4) with hd
  have hd2 : d ^ 2 = s ^ 2 - a ^ 2 / 4 := Real.sq_sqrt (by linarith)
  let α : ℂ := ⟨a / 2, d⟩
  let β : ℂ := ⟨a / 2, -d⟩
  have hsum : α + β = (a : ℂ) := by
    apply Complex.ext <;> simp [α, β]
  have hprod : α * β = ((s ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · show a / 2 * (a / 2) - d * -d = s ^ 2
      nlinarith [hd2]
    · show a / 2 * -d + d * (a / 2) = 0
      ring
  have hnα : ‖α‖ = s := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have : a / 2 * (a / 2) + d * d = s ^ 2 := by nlinarith [hd2]
    rw [this, Real.sqrt_sq hs]
  have hnβ : ‖β‖ = s := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have : a / 2 * (a / 2) + -d * -d = s ^ 2 := by nlinarith [hd2]
    rw [this, Real.sqrt_sq hs]
  let y : ℕ → ℂ := fun k => ∑ i ∈ range (k + 1), α ^ i * β ^ (k - i)
  have hy0 : y 0 = 1 := by simp [y]
  have hy1 : y 1 = (a : ℂ) := by
    simp [y, sum_range_succ]; rw [← hsum]; ring
  have hyrec : ∀ k, y (k + 2) = (a : ℂ) * y (k + 1) - ((s ^ 2 : ℝ) : ℂ) * y k := by
    intro k
    have e1 : y (k + 2) = α ^ (k + 2) + β * y (k + 1) := by
      simp only [y]
      have := ystep α β (k + 1)
      simpa [add_assoc] using this
    have e2 : y (k + 1) = α ^ (k + 1) + β * y k := by
      simp only [y]
      exact ystep α β k
    rw [e1, ← hsum, ← hprod, e2]
    ring
  have key : ∀ k, (x k : ℂ) = y k ∧ (x (k + 1) : ℂ) = y (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [h0, hy0]; simp, by rw [h1, hy1]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, hrec k, hyrec k, ← ih.1, ← ih.2]
      push_cast
      ring
  intro k
  have hxk : |x k| = ‖y k‖ := by
    rw [← (key k).1, Complex.norm_real, Real.norm_eq_abs]
  rw [hxk]
  calc ‖y k‖ ≤ ∑ i ∈ range (k + 1), ‖α ^ i * β ^ (k - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ range (k + 1), s ^ k := by
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [norm_mul, norm_pow, norm_pow, hnα, hnβ, ← pow_add]
        congr 1
        omega
    _ = (k + 1) * s ^ k := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

end OMA.PRecBound

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := OMA.PRecBound.bound
