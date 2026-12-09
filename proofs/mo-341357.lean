import OMAStatements.S_mo_341357
import Mathlib

-- Problem: mo-341357
-- Upstream: https://mathoverflow.net/questions/341357
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_341357.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro c N hN hc ⟨k, rfl⟩ hc0
    have hk : k ≠ 0 := by rintro rfl; simp at hc0
    have hk1 : 1 ≤ k ^ 2 := by
      have := sq_pos_of_ne_zero hk; omega
    have h1 : N * (N * k ^ 2) ≤ N * 4 := by nlinarith
    have h2 : N * k ^ 2 ≤ 4 := le_of_mul_le_mul_left h1 (by omega)
    nlinarith
  · intro p c hp hp2 hc hc4 ⟨k, hk⟩
    have hp3 : 3 ≤ p := by
      have := hp.two_le; omega
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hk1 : 1 ≤ k ^ 2 := by
      have := sq_pos_of_ne_zero hk0; omega
    have hpz : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    have h1 : (p : ℤ) ^ 2 * k ^ 2 ≤ 4 * p := by rw [hk] at hc; nlinarith
    have h2 : (p : ℤ) ≤ 4 := by nlinarith
    have hp3' : p = 3 := by
      have : p ≤ 4 := by exact_mod_cast h2
      interval_cases p
      · rfl
      · exact absurd hp (by norm_num)
    subst hp3'
    have : k ^ 2 ≤ 1 := by push_cast at h1; nlinarith
    have hk' : k = 1 ∨ k = -1 := by
      have : k ≤ 1 := by nlinarith
      have : -1 ≤ k := by nlinarith
      omega
    rcases hk' with rfl | rfl <;> simp at hk <;> omega
  · intro p c hp hp2 hc hc4 ⟨k, hk⟩
    have hodd : (p : ℤ) % 2 = 1 := by
      have := hp.eq_one_or_self_of_dvd 2
      have : p % 2 = 1 := by
        rcases Nat.Prime.eq_two_or_odd hp with h | h
        · exact absurd h hp2
        · exact h
      omega
    have hp3 : (3 : ℤ) ≤ p := by
      have := hp.two_le
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have h1 : (p : ℤ) ^ 2 * k ^ 2 ≤ 4 * (p : ℤ) ^ 2 := by rw [hk] at hc; nlinarith
    have h2 : k ^ 2 ≤ 4 := by
      have hp2' : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      nlinarith
    have hkr : -2 ≤ k ∧ k ≤ 2 := by constructor <;> nlinarith
    obtain ⟨hkl, hku⟩ := hkr
    interval_cases k
    · right; rw [hk]; ring
    · exfalso; rw [hk] at hc4; omega
    · exfalso; rw [hk] at hc4; omega
    · exfalso; rw [hk] at hc4; omega
    · left; rw [hk]; ring
