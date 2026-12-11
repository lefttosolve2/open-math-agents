import OMAStatements.S_mo_379144
import Mathlib

namespace OMA.Sol379144

open OMA.S_mo_379144

theorem sign_neg_mul_self (n : ℤ) : sign (-n * n) = sign n := by
  unfold sign
  simp [Int.even_mul]

theorem sol : type_of% @OMA.S_mo_379144.main := by
  intro K _ S b w x
  dsimp only
  simp only [cap, braid, weighted, cup, if_true, sign_neg_mul_self]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_coe_sort S (fun n : ℤ => (b n : K) * ((sign n : K) * ((w n : K) * x)))]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  ring

end OMA.Sol379144

theorem OMA.solution : type_of% @OMA.S_mo_379144.main := OMA.Sol379144.sol
