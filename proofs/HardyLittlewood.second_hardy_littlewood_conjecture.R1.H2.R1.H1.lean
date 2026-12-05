import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1
import Mathlib

namespace OMAFaddatHL2

theorem split (a b : ℕ) :
    Nat.primeCounting (a + b) = Nat.primeCounting a +
      ∑ k ∈ Finset.Ioc a (a + b), if k.Prime then 1 else 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ← add_assoc, ← ih]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

theorem card_eq (a b : ℕ) :
    ((Finset.Ioc a b).filter Nat.Prime).card = ∑ k ∈ Finset.Ioc a b, if k.Prime then 1 else 0 :=
  Finset.card_filter _ _

theorem pc (x : ℕ) : ∑ k ∈ Finset.Ioc 0 x, (if k.Prime then 1 else 0) = Nat.primeCounting x := by
  have := split 0 x
  simp only [zero_add, Nat.primeCounting_zero] at this
  omega

end OMAFaddatHL2

open OMAFaddatHL2 in
theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro hyp x y hx hy
  show Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
  rcases le_total x y with h | h
  · have h1 := hyp x y hx h
    rw [card_eq, card_eq, pc] at h1
    rw [add_comm x y, split y x]
    omega
  · have h1 := hyp y x hy h
    rw [card_eq, card_eq, pc] at h1
    rw [split x y]
    omega
