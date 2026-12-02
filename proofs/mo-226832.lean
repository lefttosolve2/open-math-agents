import OMAStatements.S_mo_226832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226832.main := by
  intro a b c ha hb hc hab h2c
  obtain ⟨j, hj⟩ := ha
  obtain ⟨l, hl⟩ := hb
  obtain ⟨t, ht⟩ := hc
  have hk : a - 2 * c = 2 * (j - 2 * t) + 1 := by omega
  have hn : b - c - 1 = 2 * (l - t) := by omega
  rw [hk, hn]
  generalize j - 2 * t = i
  rcases Nat.eq_zero_or_pos (l - t) with h0 | hp
  · rw [h0]; simp
  · obtain ⟨m, hm⟩ : ∃ m, l - t = m + 1 := ⟨l - t - 1, by omega⟩
    rw [hm]
    have key := Nat.add_one_mul_choose_eq (2 * m + 1) (2 * i)
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e]
    have hd : 2 ∣ (2 * m + 1 + 1).choose (2 * i + 1) * (2 * i + 1) := by
      rw [← key]; exact ⟨(m + 1) * (2 * m + 1).choose (2 * i), by ring⟩
    have hc2 : Nat.Coprime 2 (2 * i + 1) := by simp [Nat.coprime_comm, Nat.coprime_mul_left_add_right]
    exact hc2.dvd_of_dvd_mul_right hd
