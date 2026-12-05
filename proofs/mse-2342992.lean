import OMAStatements.S_mse_2342992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2342992.main := by
  intro n hn
  obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  subst hnm
  by_cases h1 : m = 1
  · subst h1
    left
    have hk : 2 ≤ k := by
      by_contra hk
      push_neg at hk
      interval_cases k <;> simp at hn
    have := pow_dvd_pow 2 hk
    simpa using this
  · right
    refine ⟨m.minFac, Nat.minFac_prime h1, ?_, ?_⟩
    · intro h2
      have hd := Nat.minFac_dvd m
      rw [h2] at hd
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hd)
    · exact (Nat.minFac_dvd m).trans (dvd_mul_left m _)
