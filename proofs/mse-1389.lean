import OMAStatements.S_mse_1389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1389.main := by
  refine ⟨fun k => by ring, ?_⟩
  intro n a b c hn h
  wlog hab : a ≤ b generalizing a b with H
  · exact H b a (by rw [add_comm]; exact h) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hpos : 0 < n ^ a := by positivity
  have hca : a < c := by
    by_contra hc
    push_neg at hc
    have h1 : n ^ c ≤ n ^ a := Nat.pow_le_pow_right (by omega) hc
    have h2 : 0 < n ^ (a + d) := by positivity
    omega
  obtain ⟨e, rfl⟩ : ∃ e, c = a + e + 1 := ⟨c - a - 1, by omega⟩
  have h' : n ^ a * (1 + n ^ d) = n ^ a * (n ^ e * n) := by
    have e1 : n ^ a * (1 + n ^ d) = n ^ a + n ^ (a + d) := by ring
    have e2 : n ^ a * (n ^ e * n) = n ^ (a + e + 1) := by ring
    rw [e1, e2, h]
  have h'' := Nat.eq_of_mul_eq_mul_left hpos h'
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h1 : 1 ≤ n ^ e := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 hn
    simp at h''
    omega
  · have h1 : n ∣ n ^ d := dvd_pow_self n (by omega)
    have h2 : n ∣ n ^ d + 1 := by rw [add_comm, h'']; exact dvd_mul_left n _
    have h3 : n ∣ 1 := (Nat.dvd_add_right h1).mp h2
    have := Nat.le_of_dvd one_pos h3
    omega
