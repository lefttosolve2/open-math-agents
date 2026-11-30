import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2
import Mathlib

-- READY step Erdos929.erdos_929.parts.ii.R2.H1 | PR 115785 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s9x

lemma key (k S : ℝ) (hk : 1 ≤ k) (hS : 0 ≤ S) (m : ℕ) (hm : 0 < m)
    (h : k ^ (m - 1) ≤ S ^ m) : k ^ (1 - 1 / (m : ℝ)) ≤ S := by
  have hk0 : 0 < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (k ^ (1 - 1 / (m : ℝ))) ^ m = k ^ (m - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    have : (1 - 1 / (m : ℝ)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]; push_cast; field_simp
    rw [this, Real.rpow_natCast]
  have h2 : (k ^ (1 - 1 / (m : ℝ))) ^ m ≤ S ^ m := by rw [e]; exact h
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hk0.le _) hS hm.ne').1 h2

lemma choose_m (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, 0 < m ∧ 1 / (m : ℝ) ≤ ε := by
  refine ⟨⌈1 / ε⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have h1 : 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
  have hpos : (0 : ℝ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  push_cast
  have : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  nlinarith

end LB3s9x

open Filter in
theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hm, hmε⟩ := LB3s9x.choose_m ε hε
  refine (Filter.Eventually.and (p := fun k : ℕ => k ^ (m - 1) ≤ Erdos929.S k ^ m) (h m hm) (eventually_ge_atTop 1)).mono ?_
  rintro k ⟨hk, hk1⟩
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  refine (Real.rpow_le_rpow_of_exponent_le hk1' (by linarith : 1 - ε ≤ 1 - 1 / (m : ℝ))).trans ?_
  exact LB3s9x.key k _ hk1' (by positivity) m hm (by exact_mod_cast hk)
