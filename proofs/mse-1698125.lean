import OMAStatements.S_mse_1698125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1698125.main := by
  refine ⟨fun m => ?_, ?_, fun m hm => ?_⟩
  · have g1 : Nat.gcd (30 * m + 5) (11 * m + 4) ∣ 30 * (11 * m + 4) :=
      Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 30
    have g2 : Nat.gcd (30 * m + 5) (11 * m + 4) ∣ 11 * (30 * m + 5) :=
      Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) 11
    have g3 : Nat.gcd (30 * m + 5) (11 * m + 4) ∣ 11 * (30 * m + 5) + 65 := by
      rw [show 11 * (30 * m + 5) + 65 = 30 * (11 * m + 4) by ring]
      exact g1
    exact (Nat.dvd_add_right g2).mp g3
  · simp only [Set.mem_setOf_eq]
    norm_num
  · simp only [Set.mem_setOf_eq] at hm
    by_contra hlt
    push_neg at hlt
    interval_cases m <;> norm_num at hm
