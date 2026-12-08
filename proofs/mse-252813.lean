import OMAStatements.S_mse_252813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_252813.main := by
  refine ⟨ℤ, inferInstance, inferInstance, Ideal.span {6}, ?_, ?_⟩
  · rintro x ⟨n, hn⟩
    rw [Ideal.mem_span_singleton] at hn ⊢
    have h2 : (2 : ℤ) ∣ x := Int.prime_two.dvd_of_dvd_pow (dvd_trans ⟨3, by norm_num⟩ hn)
    have h3 : (3 : ℤ) ∣ x := Int.prime_three.dvd_of_dvd_pow (dvd_trans ⟨2, by norm_num⟩ hn)
    omega
  · intro hp
    have h6 : (2 : ℤ) * 3 ∈ Ideal.span ({6} : Set ℤ) := by
      rw [Ideal.mem_span_singleton]
      norm_num
    rcases hp.mem_or_mem h6 with h | h <;> rw [Ideal.mem_span_singleton] at h <;> omega
