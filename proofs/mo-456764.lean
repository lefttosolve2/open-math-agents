import OMAStatements.S_mo_456764
import Mathlib

theorem P456764.d12 : ∀ x : ZMod 12, x ^ 2 * (x ^ 2 - 1) = 0 := by decide +kernel
theorem P456764.d120 : ∀ x : ZMod 120, x ^ 3 * (x ^ 4 - 1) = 0 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · have h : ((a ^ 2 * (a ^ 2 - 1) : ℤ) : ZMod 12) = 0 := by
      push_cast; exact P456764.d12 _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [bernoulli_two]
    have hq : ((a ^ 2 * (a ^ 2 - 1) : ℤ) : ℚ) = ((12 * m : ℤ) : ℚ) := by rw [hm]; push_cast; ring
    push_cast at hq
    norm_num
    linarith
  · have h : ((a ^ 3 * (a ^ 4 - 1) : ℤ) : ZMod 120) = 0 := by
      push_cast; exact P456764.d120 _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨-m, ?_⟩
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    have hq : ((a ^ 3 * (a ^ 4 - 1) : ℤ) : ℚ) = ((120 * m : ℤ) : ℚ) := by rw [hm]; push_cast; ring
    push_cast at hq ⊢
    norm_num
    linarith
