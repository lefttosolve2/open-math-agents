import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1
import Mathlib

-- READY step Green68.green_68.variants.f_four_polynomial.R1.H1 | PR 115109 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s6c

open Filter

lemma lo_bound (n X : ℝ) (hn : 1 ≤ n) (hX : 0 ≤ X) (j : ℕ) (hj : 0 < j)
    (h : n ^ (2 * j) ≤ X ^ j * n) : n ^ (2 - 1 / (j : ℝ)) ≤ X := by
  have hn0 : 0 < n := by linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have e : (n ^ (2 - 1 / (j : ℝ))) ^ j * n = n ^ (2 * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have : (2 - 1 / (j : ℝ)) * (j : ℝ) = 2 * j - 1 := by field_simp
    rw [this, ← Real.rpow_add_one hn0.ne']
    rw [← Real.rpow_natCast]
    congr 1
    push_cast; ring
  have h1 : (n ^ (2 - 1 / (j : ℝ))) ^ j * n ≤ X ^ j * n := by rw [e]; exact h
  have h2 : (n ^ (2 - 1 / (j : ℝ))) ^ j ≤ X ^ j := le_of_mul_le_mul_right h1 hn0
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hn0.le _) hX hj.ne').1 h2

lemma hi_bound (n X : ℝ) (hn : 1 ≤ n) (hX : 0 ≤ X) (j : ℕ) (hj : 0 < j)
    (h : X ^ j ≤ n ^ (2 * j + 1)) : X ≤ n ^ (2 + 1 / (j : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have e : (n ^ (2 + 1 / (j : ℝ))) ^ j = n ^ (2 * j + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have : (2 + 1 / (j : ℝ)) * (j : ℝ) = 2 * j + 1 := by field_simp
    rw [this, ← Real.rpow_natCast]
    congr 1
    push_cast; ring
  have h2 : X ^ j ≤ (n ^ (2 + 1 / (j : ℝ))) ^ j := by rw [e]; exact h
  exact (pow_le_pow_iff_left₀ hX (Real.rpow_nonneg hn0.le _) hj.ne').1 h2

lemma choose_j (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, 0 < j ∧ 1 / (j : ℝ) ≤ ε := by
  refine ⟨⌈1 / ε⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have h1 : 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
  have hpos : (0 : ℝ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  push_cast
  have : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  nlinarith

lemma rpow_mono_exp (n : ℝ) (hn : 1 ≤ n) (j : ℕ) (ε : ℝ) (hj : 1 / (j : ℝ) ≤ ε) :
    n ^ (2 - ε) ≤ n ^ (2 - 1 / (j : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le hn (by linarith)

lemma rpow_mono_exp' (n : ℝ) (hn : 1 ≤ n) (j : ℕ) (ε : ℝ) (hj : 1 / (j : ℝ) ≤ ε) :
    n ^ (2 + 1 / (j : ℝ)) ≤ n ^ (2 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end LB3s6c

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1.H1 := by
  intro h ε hε
  obtain ⟨j, hj, hjε⟩ := LB3s6c.choose_j ε hε
  obtain ⟨C, hC⟩ := h j hj
  refine ⟨C, fun p _ => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hC' := hC p
  have hle : ((Green68.maxNoThreeCollinear 4 p : ℕ) : ℝ) ^ j ≤ ((C : ℝ) * (p : ℝ) ^ (2 + 1 / (j : ℝ))) ^ j := by
    rw [mul_pow]
    have e : ((p : ℝ) ^ (2 + 1 / (j : ℝ))) ^ j = (p : ℝ) ^ (2 * j + 1) := by
      have hjr : (0 : ℝ) < j := by exact_mod_cast hj
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      have : (2 + 1 / (j : ℝ)) * (j : ℝ) = 2 * j + 1 := by field_simp
      rw [this, ← Real.rpow_natCast]
      congr 1
      push_cast; ring
    rw [e]
    exact_mod_cast hC'
  have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hj.ne').1 hle
  refine h2.trans ?_
  exact mul_le_mul_of_nonneg_left (LB3s6c.rpow_mono_exp' p hp1 j ε hjε) (by positivity)
