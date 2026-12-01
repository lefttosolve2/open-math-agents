import OMAStatements.S_mo_446017
import Mathlib

/-!
Define `a` by the recursion. With `b n = (-1)^n a n`, `b (n+2) = (K b n + 2 b (n+1)) / ((n+3)(n+2))`,
so `b > 0` by two-step induction, and with `M = K + 2t + 2 ≥ max K 2` the same induction gives
`b n ≤ M^n / (n+1)!`. Then `|a n| < ε^n` once `(M/ε)^n / n! < 1`, so `|a n|^(1/n) → 0`, and
`a 2 = (K + 2t)/6`.
-/

open Filter Topology

namespace PF6_446017

noncomputable def aseq (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -t
  | (n + 2) => (K * aseq K t n - 2 * aseq K t (n + 1)) / (((n : ℝ) + 3) * (n + 2))

theorem seq_rec (K t : ℝ) (n : ℕ) :
    ((n : ℝ) + 3) * (n + 2) * aseq K t (n + 2) + 2 * aseq K t (n + 1) = K * aseq K t n := by
  rw [aseq]
  have : ((n : ℝ) + 3) * (n + 2) ≠ 0 := by positivity
  field_simp
  ring

theorem b_rec (K t : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 2) * aseq K t (n + 2) =
      (K * ((-1) ^ n * aseq K t n) + 2 * ((-1) ^ (n + 1) * aseq K t (n + 1))) /
        (((n : ℝ) + 3) * (n + 2)) := by
  rw [aseq, pow_succ, pow_succ]
  have : ((n : ℝ) + 3) * (n + 2) ≠ 0 := by positivity
  field_simp
  ring

end PF6_446017

open PF6_446017 in
theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  set M := K + 2 * t + 2 with hM
  have hposAll : ∀ n, 0 < (-1 : ℝ) ^ n * aseq K t n := by
    have key : ∀ n, 0 < (-1 : ℝ) ^ n * aseq K t n ∧ 0 < (-1 : ℝ) ^ (n + 1) * aseq K t (n + 1) := by
      intro n
      induction n with
      | zero => refine ⟨by simp [aseq], by simp [aseq]; exact ht⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 by ring, b_rec]
        apply div_pos _ (by positivity)
        nlinarith [ih.1, ih.2]
    exact fun n => (key n).1
  have hboundAll : ∀ n, |aseq K t n| ≤ M ^ n / ((n + 1).factorial : ℝ) := by
    have hpos := hposAll
    have habs : ∀ n, |aseq K t n| = (-1 : ℝ) ^ n * aseq K t n := by
      intro n
      rw [← abs_of_pos (hpos n), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hM2 : 2 ≤ M := by linarith
    have hKM : K ≤ M := by linarith
    have key : ∀ n, (-1 : ℝ) ^ n * aseq K t n ≤ M ^ n / ((n + 1).factorial : ℝ) ∧
        (-1 : ℝ) ^ (n + 1) * aseq K t (n + 1) ≤ M ^ (n + 1) / ((n + 1 + 1).factorial : ℝ) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by simp [aseq], ?_⟩
        simp [aseq, Nat.factorial]
        linarith
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 by ring, b_rec]
        have F0 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        set F : ℝ := ((n + 1).factorial : ℝ) with hF
        have e2 : (((n + 2).factorial : ℕ) : ℝ) = ((n : ℝ) + 2) * F := by
          rw [Nat.factorial_succ]; push_cast; ring
        have e3 : (((n + 2 + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 2) * F := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have h1 := ih.1
        have h2 := ih.2
        rw [show n + 1 + 1 = n + 2 by ring, e2] at h2
        rw [e3]
        set X : ℝ := M ^ n / F with hX
        have X0 : 0 ≤ X := by positivity
        have eX1 : M ^ (n + 1) / (((n : ℝ) + 2) * F) = M * X / ((n : ℝ) + 2) := by
          rw [hX, pow_succ]; field_simp
        have eX2 : M ^ (n + 1 + 1) / (((n : ℝ) + 3) * ((n : ℝ) + 2) * F) =
            M * M * X / (((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
          rw [hX, pow_succ, pow_succ]; field_simp
        rw [eX1] at h2
        rw [eX2]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
        have h2' : 2 * ((-1 : ℝ) ^ (n + 1) * aseq K t (n + 1)) ≤ M * X := by
          have : 2 * (M * X / ((n : ℝ) + 2)) ≤ M * X := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) X0]
          linarith
        have h1' : K * ((-1 : ℝ) ^ n * aseq K t n) ≤ M * X := by
          have := hpos n
          calc K * ((-1 : ℝ) ^ n * aseq K t n) ≤ K * X := mul_le_mul_of_nonneg_left h1 hK
            _ ≤ M * X := mul_le_mul_of_nonneg_right hKM X0
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) X0]
    intro n
    rw [habs]
    exact (key n).1
  refine ⟨aseq K t, rfl, rfl, seq_rec K t, hposAll, hboundAll, ?lim, ?ratio⟩
  case lim =>
    have hM0 : 0 < M := by linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 := (FloorSemiring.tendsto_pow_div_factorial_atTop (M / ε))
    rw [Metric.tendsto_atTop] at ht0
    obtain ⟨N, hN⟩ := ht0 1 one_pos
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have h1 := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have F0 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : M ^ n / (n.factorial : ℝ) < ε ^ n := by
      rw [div_pow, div_div, div_lt_one (by positivity)] at h1
      rw [div_lt_iff₀ F0]; linarith
    have h3 : |aseq K t n| < ε ^ n := by
      refine lt_of_le_of_lt (hboundAll n) (lt_of_le_of_lt ?_ h2)
      apply div_le_div_of_nonneg_left (by positivity) F0
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc |aseq K t n| ^ ((n : ℝ)⁻¹) < (ε ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (abs_nonneg _) h3 (by positivity)
      _ = ε := Real.pow_rpow_inv_natCast hε.le (by omega)
  case ratio =>
    have e2 : aseq K t 2 = (K + 2 * t) / 6 := by
      simp only [aseq]; push_cast; ring
    have e1 : aseq K t 1 = -t := rfl
    rw [e2, e1, abs_neg, abs_of_pos ht, abs_of_pos (by positivity)]
    field_simp
