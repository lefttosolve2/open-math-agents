import OMAStatements.S_mse_712454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_712454.main := by
  have key : ∀ L : List ℕ, L ≠ [] → (∀ d ∈ L, d < 10) → L.prod ≤ Nat.ofDigits 10 L := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons d L ih =>
      intro _ hd
      rw [List.prod_cons, Nat.ofDigits_cons]
      have hd0 : d < 10 := hd d (by simp)
      by_cases hL : L = []
      · subst hL
        simp
      · have hP := ih hL (fun e he => hd e (List.mem_cons_of_mem d he))
        have h1 := Nat.mul_le_mul_left d hP
        have h2 := Nat.mul_le_mul_right (Nat.ofDigits 10 L) (show d ≤ 9 by omega)
        exact le_trans h1 (le_trans h2 (by omega))
  intro n hn
  have := key (Nat.digits 10 n) (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)) (fun d hd => Nat.digits_lt_base (by norm_num) hd)
  rwa [Nat.ofDigits_digits] at this
