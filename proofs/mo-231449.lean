import OMAStatements.S_mo_231449
import Mathlib

open Equiv Finset

namespace OMA.X_mo_231449

private theorem reg_swap {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Perm.sign (Equiv.mulLeft (swap i j)) = (-1)^(n.factorial/2) := by
  classical
  have hpow : (Equiv.mulLeft (swap i j)) ^ 2 = 1 := by
    rw [pow_two,← Equiv.mulLeft_mul]
    simp
  have hne : swap i j ≠ 1 := by
    intro h
    have hh := congrArg (fun p : Perm (Fin n) => p i) h
    simp at hh
    exact hij hh.symm
  haveI : IsEmpty (Function.fixedPoints (Equiv.mulLeft (swap i j))) := by
    constructor
    rintro ⟨g,hg⟩
    change swap i j * g = g at hg
    exact hne (mul_right_cancel (hg.trans (one_mul g).symm))
  have hz : Fintype.card (Function.fixedPoints (Equiv.mulLeft (swap i j))) = 0 :=
    Fintype.card_eq_zero
  rw [Perm.sign_of_pow_two_eq_one hpow,hz,Nat.sub_zero,Fintype.card_perm,Fintype.card_fin]

end OMA.X_mo_231449

open OMA.X_mo_231449

theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  constructor
  · intro n hn g
    have h24 : 24 ∣ n.factorial := (show (4:ℕ).factorial ∣ n.factorial from Nat.factorial_dvd_factorial hn)
    obtain ⟨k,hk⟩ := h24
    have he : Even (n.factorial/2) := ⟨6*k,by omega⟩
    induction g using Perm.swap_induction_on with
    | one => simp
    | swap_mul _ i j hij ih =>
      rw [Equiv.mulLeft_mul,map_mul,reg_swap i j hij,he.neg_one_pow,ih,mul_one]
  · constructor
    · rw [reg_swap (0 : Fin 2) 1 (by decide)]
      rfl
    · rw [reg_swap (0 : Fin 3) 1 (by decide)]
      decide
