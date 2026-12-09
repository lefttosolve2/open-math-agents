import OMAStatements.S_mo_417212
import Mathlib

/-!
Every natural number other than 1 is a nonnegative combination of 2 and 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩ h
    omega
  · intro h
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => exact ⟨0, 0, by norm_num⟩
      | 1 => exact absurd rfl h
      | 2 => exact ⟨1, 0, by norm_num⟩
      | 3 => exact ⟨0, 1, by norm_num⟩
      | (k + 4) =>
        obtain ⟨a, b, hab⟩ := ih (k + 2) (by omega) (by omega)
        exact ⟨a + 1, b, by omega⟩
