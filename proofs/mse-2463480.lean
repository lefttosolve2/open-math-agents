import OMAStatements.S_mse_2463480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2463480.main := by
  intro n hn
  haveI : NeZero (9 * n) := ⟨by omega⟩
  have key : ∀ a b : ℕ, a < b →
      ((10 ^ (a + 1) : ℕ) : ZMod (9 * n)) = ((10 ^ (b + 1) : ℕ) : ZMod (9 * n)) →
      ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ n ∣ 7 * ((10 ^ k - 1) / 9) * 10 ^ j := by
    intro a b hab h
    rw [ZMod.natCast_eq_natCast_iff] at h
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hle : 10 ^ (a + 1) ≤ 10 ^ (a + d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := (Nat.modEq_iff_dvd' hle).mp h
    have e : 10 ^ (a + d + 1) - 10 ^ (a + 1) = 10 ^ (a + 1) * (10 ^ d - 1) := by
      rw [show a + d + 1 = (a + 1) + d by omega, pow_add, Nat.mul_sub, mul_one]
    have h9 : 9 ∣ 10 ^ d - 1 := by
      have := Nat.sub_dvd_pow_sub_pow 10 1 d
      simpa using this
    obtain ⟨q, hq⟩ := h9
    rw [e, hq] at h2
    refine ⟨d, a + 1, by omega, by omega, ?_⟩
    rw [hq, Nat.mul_div_cancel_left q (by norm_num)]
    have h3 : 9 * n ∣ 9 * (10 ^ (a + 1) * q) := by
      have e2 : 10 ^ (a + 1) * (9 * q) = 9 * (10 ^ (a + 1) * q) := by ring
      rw [← e2]
      exact h2
    have h4 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9) h3
    have e3 : 7 * q * 10 ^ (a + 1) = 7 * (10 ^ (a + 1) * q) := by ring
    rw [e3]
    exact Dvd.dvd.mul_left h4 7
  obtain ⟨x, y, hxy, hf⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => ((10 ^ (i + 1) : ℕ) : ZMod (9 * n)))
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact key x y h hf
  · exact key y x h hf.symm
