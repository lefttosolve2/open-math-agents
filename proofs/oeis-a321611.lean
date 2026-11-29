import OMAStatements.S_oeis_a321611
import Mathlib

open OMA.S_oeis_a321611

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321611.main) := by
  intro h
  have hempty : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 12) =>
      ∀ k : Fin 12, Nat.Prime (((k : ℕ) + 1) ^ 4 + ((τ k : ℕ) + 1) ^ 4))) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro τ hτ hprime
    have hb := hprime ⟨11, by decide⟩
    have hl := (τ ⟨11, by decide⟩).isLt
    generalize hh : (τ ⟨11, by decide⟩).val = j at hb hl
    interval_cases j <;> norm_num at hb
  have hz : a 12 = 0 := by simp [a, hempty]
  obtain ⟨m, hm, he⟩ := h 12 (by omega)
  rw [hz] at he
  nlinarith