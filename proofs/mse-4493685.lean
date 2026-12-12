import OMAStatements.S_mse_4493685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4493685.main := by
  intro G G' _ _ p hp hG φ
  haveI : Fact (Nat.card G).Prime := ⟨by rw [hG]; exact hp⟩
  rcases φ.ker.eq_bot_or_eq_top_of_prime_card with h | h
  · left
    exact (MonoidHom.ker_eq_bot_iff φ).mp h
  · right
    intro g
    have hg : g ∈ φ.ker := by
      rw [h]
      exact Subgroup.mem_top g
    exact (MonoidHom.mem_ker).mp hg
