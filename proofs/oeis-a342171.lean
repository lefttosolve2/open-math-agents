import OMAStatements.S_oeis_a342171
import Mathlib

-- Problem: A342171: Nonnegative integers k such that k < sec(k)*csc(k).
-- Upstream: formal-conjectures statements/oeis-a342171.lean:0 (declaration OMA.S_oeis_a342171.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! sec(k)*csc(k) = 1/(cos k * sin k), so k < sec(k)*csc(k) forces cos k * sin k > 0 and
k * sin(2k) < 2 with sin(2k) > 0. Reduce 2k modulo 2*Pi to y in [0, 2*Pi); then sin y = sin(2k) > 0
gives 0 < y < Pi. By Jordan's inequality (2/Pi)*t ≤ sin t on [0, Pi/2), applied to t = y or
t = Pi - y, we get t < Pi/k, that is 2k/Pi - 2m < 1/k or 2m + 1 - 2k/Pi < 1/k. -/

namespace OMA.P_oeis_a342171

open OMA.S_oeis_a342171 Real

theorem key (k : ℕ) (hk : (k : ℝ) < sec k * csc k) :
    ∃ m : ℤ, (2 * (m : ℝ) < 2 * k / π ∧ 2 * k / π < 2 * m + 1 / k) ∨
      (2 * (m : ℝ) + 1 - 1 / k < 2 * k / π ∧ 2 * k / π < 2 * m + 1) := by
  have hpi := Real.pi_pos
  have hprod : sec k * csc k = 1 / (cos k * sin k) := by
    rw [sec, csc, one_div_mul_one_div]
  rw [hprod] at hk
  have hk0 : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp at hk
    · exact_mod_cast h
  have hcs : 0 < cos k * sin k := by
    by_contra h
    push_neg at h
    have : 1 / (cos k * sin k) ≤ 0 := one_div_nonpos.mpr h
    linarith
  have hks : (k : ℝ) * (cos k * sin k) < 1 := by
    rw [lt_div_iff₀ hcs] at hk
    linarith
  -- x = 2k, with sin x = 2 sin k cos k
  have hsx : sin (2 * (k : ℝ)) = 2 * (cos k * sin k) := by
    rw [sin_two_mul]; ring
  set m : ℤ := ⌊2 * (k : ℝ) / (2 * π)⌋ with hm
  set y : ℝ := 2 * (k : ℝ) - m * (2 * π) with hy
  have h2pi : 0 < 2 * π := by linarith
  have hm1 : (m : ℝ) ≤ 2 * (k : ℝ) / (2 * π) := Int.floor_le _
  have hm2 : 2 * (k : ℝ) / (2 * π) < m + 1 := Int.lt_floor_add_one _
  have hy0 : 0 ≤ y := by
    have := (le_div_iff₀ h2pi).mp hm1
    rw [hy]; linarith
  have hy2 : y < 2 * π := by
    have := (div_lt_iff₀ h2pi).mp hm2
    rw [hy]; nlinarith
  have hsy : sin y = 2 * (cos k * sin k) := by
    rw [hy, sin_sub_int_mul_two_pi, hsx]
  have hsy0 : 0 < sin y := by rw [hsy]; linarith
  have hyk : (k : ℝ) * sin y < 2 := by rw [hsy]; linarith
  have hypi : y < π := by
    by_contra h
    push_neg at h
    have h1 : 0 ≤ sin (y - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub_pi] at h1
    linarith
  have hypos : 0 < y := by
    rcases eq_or_lt_of_le hy0 with h | h
    · rw [← h, sin_zero] at hsy0
      exact absurd hsy0 (lt_irrefl 0)
    · exact h
  have hx : 2 * (k : ℝ) / π = 2 * m + y / π := by
    rw [hy]; field_simp; ring
  -- Jordan's inequality gives t * k < π for t = y or t = π - y
  have jordan : ∀ t : ℝ, 0 ≤ t → t ≤ π / 2 → sin t = sin y → t * k < π := by
    intro t ht0 ht1 hst
    have hj := mul_le_sin ht0 ht1
    rw [hst] at hj
    have h3 : (k : ℝ) * (2 / π * t) ≤ k * sin y := mul_le_mul_of_nonneg_left hj hk0.le
    have h4 : (k : ℝ) * (2 / π * t) = 2 * (t * k) / π := by ring
    rw [h4] at h3
    have h5 : 2 * (t * k) / π < 2 := lt_of_le_of_lt h3 hyk
    rw [div_lt_iff₀ hpi] at h5
    linarith
  have hinv : ∀ t : ℝ, t * k < π → t / π < 1 / k := by
    intro t ht
    rw [div_lt_div_iff₀ hpi hk0]
    linarith
  refine ⟨m, ?_⟩
  rcases le_or_gt y (π / 2) with hle | hgt
  · left
    have h1 := hinv y (jordan y hy0 hle rfl)
    rw [hx]
    constructor
    · have : 0 < y / π := div_pos hypos hpi
      linarith
    · linarith
  · right
    have hw := jordan (π - y) (by linarith) (by linarith) (sin_pi_sub y)
    have h1 := hinv (π - y) hw
    have h2 : (π - y) / π = 1 - y / π := by field_simp
    rw [h2] at h1
    rw [hx]
    constructor
    · linarith
    · have : y / π < 1 := (div_lt_one hpi).mpr hypi
      linarith

end OMA.P_oeis_a342171

theorem OMA.solution : type_of% @OMA.S_oeis_a342171.main := OMA.P_oeis_a342171.key
