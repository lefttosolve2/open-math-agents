import OMAStatements.S_mse_1554573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1554573.main := by
  intro a
  have key : ∀ b : Fin 5 → ZMod 3, ∃ i j k : Fin 5, i < j ∧ j < k ∧ b i + b j + b k = 0 := by decide +kernel
  obtain ⟨i, j, k, hij, hjk, h⟩ := key (fun i => (a i : ZMod 3))
  refine ⟨i, j, k, hij, hjk, ?_⟩
  have h0 : ((a i + a j + a k : ℤ) : ZMod 3) = 0 := by
    push_cast
    exact h
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
  exact_mod_cast h3
