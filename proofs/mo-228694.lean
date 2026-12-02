import OMAStatements.S_mo_228694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228694.main := by
  intro n hn
  set f : (Fin n → Fin n → Bool) → ℤ := fun M => ∏ i : Fin n, ∏ j : Fin n,
        ((∑ k : Fin n, if M i k then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M k j then (1 : ℤ) else 0) with hf
  have key : ∀ M, f (fun i k => M k i) = - f M := by
    intro M
    simp only [hf]
    have h1 : ∀ i j : Fin n, ((∑ k : Fin n, if M k i then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M j k then (1 : ℤ) else 0) =
          (-1) * ((∑ k : Fin n, if M j k then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M k i then (1 : ℤ) else 0) := by intro i j; ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_comm]
    have : ((-1 : ℤ) ^ n) ^ n = -1 := by
      rw [← pow_mul]; exact (Odd.mul hn hn).neg_one_pow
    rw [this]; ring
  have hs : ∑ M, f M = ∑ M : Fin n → Fin n → Bool, f (fun i k => M k i) := by
    refine (Fintype.sum_equiv
      { toFun := fun (M : Fin n → Fin n → Bool) i k => M k i, invFun := fun (M : Fin n → Fin n → Bool) i k => M k i,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ (fun _ => rfl)).symm
  rw [Finset.sum_congr rfl (fun M _ => key M), Finset.sum_neg_distrib] at hs
  show ∑ M, f M = 0
  linarith
