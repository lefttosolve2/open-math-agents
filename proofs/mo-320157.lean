import OMAStatements.S_mo_320157
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hperm he
  have hfix : ∀ n : ℕ, T^[n] (e, e) = (e, e) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (he e).1
  obtain ⟨n, r, hn⟩ := hperm.2.2 e e
  rw [hfix n] at hn
  exact congrArg Prod.fst hn
