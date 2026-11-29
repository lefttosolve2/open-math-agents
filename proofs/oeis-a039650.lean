import OMAStatements.S_oeis_a039650
import Mathlib

open OMA.S_oeis_a039650

theorem OMA.solution : type_of% @OMA.S_oeis_a039650.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hp : n.Prime
    · exact ⟨0, hp⟩
    rcases Nat.lt_or_ge n 2 with h1 | h1
    · have : n = 1 := by omega
      subst this
      exact ⟨1, by simp [phiPlusOne]; norm_num⟩
    have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
    have hne : Nat.totient n ≠ n - 1 := fun h => hp ((Nat.totient_eq_iff_prime (by omega)).mp h)
    have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
    obtain ⟨k, hk⟩ := ih (phiPlusOne n) (by unfold phiPlusOne; omega) (by unfold phiPlusOne; omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
