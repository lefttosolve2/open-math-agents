import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1
import Mathlib.Tactic

-- Step PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H1: hypothesis H1 of reduction PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1.H1 := by
  intro h N hN
  by_contra hlt
  obtain ⟨a, b, c, d, -, -, -, heq⟩ := h N (not_le.mp hlt)
  have key : ∀ x : ℕ, 6 * (x * (x + 1) * (x + 2) / 6) = x * (x + 1) * (x + 2) := by
    intro x
    apply Nat.mul_div_cancel'
    apply Nat.dvd_of_mod_eq_zero
    have hx : x % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : x % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hr]
  apply hN ![a, b, c, d]
  have hs : (∑ i, PollocksConjecture.tetrahedral (![a, b, c, d] i)) =
      PollocksConjecture.tetrahedral a + PollocksConjecture.tetrahedral b +
        PollocksConjecture.tetrahedral c + PollocksConjecture.tetrahedral d := by
    rw [Fin.sum_univ_four]
    rfl
  rw [hs]
  unfold PollocksConjecture.tetrahedral
  have ka := key a
  have kb := key b
  have kc := key c
  have kd := key d
  generalize a * (a + 1) * (a + 2) = pa at *
  generalize b * (b + 1) * (b + 2) = pb at *
  generalize c * (c + 1) * (c + 2) = pc at *
  generalize d * (d + 1) * (d + 2) = pd at *
  omega
