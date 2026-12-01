import OMAStatements.S_mo_42981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G inst fin r refl anti trans left a b hab
  let x := a⁻¹ * b
  have hx : r 1 x := by simpa [x] using left a⁻¹ a b hab
  have chain (n : ℕ) : r x (x ^ (n+1)) := by
    induction n with
    | zero => simpa using refl x
    | succ n ih =>
      apply trans _ _ _ ih
      simpa only [mul_one, pow_succ (x) (n+1)] using left (x^(n+1)) 1 x hx
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (fin x)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hback : r x 1 := he ▸ chain k
  have h := anti _ _ hx hback
  simpa [x] using congrArg (fun z : G => a * z) h
