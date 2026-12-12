import OMAStatements.S_mse_2337995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2337995.main := by
  intro n hn
  have h : Nat.gcd n (n + 2) = Nat.gcd n 2 := by
    first
    | simp
    | exact Nat.gcd_self_add_right n 2
  rw [h]
  constructor
  · intro h2
    have h3 : 2 ∣ n := by
      have := Nat.gcd_dvd_left n 2
      rwa [h2] at this
    exact even_iff_two_dvd.2 h3
  · intro he
    obtain ⟨k, hk⟩ := he
    have h3 : 2 ∣ n := ⟨k, by omega⟩
    exact Nat.dvd_antisymm (Nat.gcd_dvd_right n 2) (Nat.dvd_gcd h3 (dvd_refl 2))
