import OMAStatements.S_mo_428267
import Mathlib

open OMA.S_mo_428267

theorem OMA.solution : type_of% @OMA.S_mo_428267.main := by
  intro G inst a b ha h
  let c := b⁻¹*a*b
  have hc : c⁻¹*a*c = a^2 := by
    calc
      c⁻¹*a*c = a*(a⁻¹*c⁻¹*a*c) := by group
      _ = a*a := by rw [← h]
      _ = a^2 := by simp [pow_two]
  have hs : SemiconjBy c (a^2) a := by
    dsimp [SemiconjBy]
    rw [← hc]
    simp [mul_assoc]
  have heq : orderOf (a^2) = orderOf a := SemiconjBy.orderOf_eq c hs
  by_contra hn
  have hd : 2 ∣ orderOf a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
  have hm := orderOf_pow_of_dvd (x := a) (by decide : (2 : ℕ) ≠ 0) hd
  have hp := ha.orderOf_pos
  omega