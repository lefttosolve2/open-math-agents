import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R2
import Mathlib

-- READY step Erdos824.erdos_824.variants.squarefree.R2.H1 | PR 115363 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s6d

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

end LB3s6d

lemma LB3s6d.lo_lt (n X : ℝ) (hn : 1 ≤ n) (hX : 0 ≤ X) (j : ℕ) (hj : 0 < j)
    (h : n ^ (2 * j) < X ^ j * n) : n ^ (2 - 1 / (j : ℝ)) < X := by
  have hn0 : 0 < n := by linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have e : (n ^ (2 - 1 / (j : ℝ))) ^ j * n = n ^ (2 * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have : (2 - 1 / (j : ℝ)) * (j : ℝ) = 2 * j - 1 := by field_simp
    rw [this, ← Real.rpow_add_one hn0.ne']
    rw [← Real.rpow_natCast]
    congr 1
    push_cast; ring
  have h1 : (n ^ (2 - 1 / (j : ℝ))) ^ j * n < X ^ j * n := by rw [e]; exact h
  have h2 : (n ^ (2 - 1 / (j : ℝ))) ^ j < X ^ j := lt_of_mul_lt_mul_right h1 hn0.le
  exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hn0.le _) hX hj.ne').1 h2

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_squarefree_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj, hjε⟩ := LB3s6d.choose_j ε hε
  refine ((h j hj).and (Filter.eventually_ge_atTop 1)).mono ?_
  rintro x ⟨hx, hx1⟩
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have h' : (x : ℝ) ^ (2 * j) < ((Erdos824.hSquarefree x : ℕ) : ℝ) ^ j * x := by exact_mod_cast hx
  exact lt_of_le_of_lt (LB3s6d.rpow_mono_exp x hx1' j ε hjε) (LB3s6d.lo_lt x _ hx1' (by positivity) j hj h')
