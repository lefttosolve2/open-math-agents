import OMAStatements.S_mse_835086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_835086.main := by
  intro f h
  have hk : Ideal.comap f ⊥ = ⊥ := by
    ext x
    simp [Ideal.mem_comap, eq_intCast]
  rw [hk] at h
  have h2 : (⊥ : Ideal ℤ) = Ideal.span {2} := by
    apply h.eq_of_le
    · rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
      omega
    · exact bot_le
  have h3 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [h2]
    exact Ideal.mem_span_singleton_self 2
  simp at h3
