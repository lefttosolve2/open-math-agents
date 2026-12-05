import OMAStatements.S_mse_4248132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4248132.main := by
  intro P h0 h1 n hn
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h := Polynomial.sub_dvd_eval_sub n 0 P
    rw [hn] at h
    obtain ⟨m, hm⟩ := dvd_trans (⟨k, by omega⟩ : (2 : ℤ) ∣ n - 0) h
    obtain ⟨j, hj⟩ := h0
    omega
  · have h := Polynomial.sub_dvd_eval_sub n 1 P
    rw [hn] at h
    obtain ⟨m, hm⟩ := dvd_trans (⟨k, by omega⟩ : (2 : ℤ) ∣ n - 1) h
    obtain ⟨j, hj⟩ := h1
    omega
