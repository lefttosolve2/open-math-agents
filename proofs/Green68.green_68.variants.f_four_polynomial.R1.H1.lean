import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1
import Mathlib

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨C, hC⟩ := hcore (m + 1) (Nat.succ_pos m)
  have hjR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hjR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  refine ⟨C, fun p hpf => ?_⟩
  have hp2 : 2 ≤ p := hpf.out.two_le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hpp : (0 : ℝ) < p := by linarith
  have hb' : (Green68.maxNoThreeCollinear 4 p : ℝ) ^ (m + 1) ≤
      (C : ℝ) ^ (m + 1) * (p : ℝ) ^ (2 * (m + 1) + 1) := by exact_mod_cast hC p
  set a : ℝ := 2 + 1 / ((m + 1 : ℕ) : ℝ) with ha
  have e : ((C : ℝ) * (p : ℝ) ^ a) ^ (m + 1) = (C : ℝ) ^ (m + 1) * (p : ℝ) ^ (2 * (m + 1) + 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ a), ← Real.rpow_mul hpp.le,
      ← Real.rpow_natCast (p : ℝ) (2 * (m + 1) + 1)]
    congr 2
    rw [ha]; push_cast; field_simp; try ring
  have hroot : (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (C : ℝ) * (p : ℝ) ^ a := by
    by_contra h
    push_neg at h
    have h2 := pow_lt_pow_left₀ h (by positivity) (by omega : m + 1 ≠ 0)
    rw [e] at h2
    linarith
  have hmono : (p : ℝ) ^ a ≤ (p : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by rw [ha]; linarith)
  calc (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (C : ℝ) * (p : ℝ) ^ a := hroot
    _ ≤ (C : ℝ) * (p : ℝ) ^ (2 + ε) := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
