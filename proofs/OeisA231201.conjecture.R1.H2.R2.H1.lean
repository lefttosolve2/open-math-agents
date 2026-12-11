import OMAReductions.R_OeisA231201_conjecture_R1_H2_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The odd part of the modulus supplies the shift in the Dirichlet residue. -/
theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1_H2_R2.H1 := by
  intro a q hq
  obtain ⟨j,d,hd,fac⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  let x := a+d
  have hx : 0 < x := Nat.add_pos_right _ hd.pos
  have bound : d ≤ 2^x := le_trans (Nat.le_add_left _ _) (Nat.lt_two_pow_self (n := x)).le
  have cop : (2^x-d).Coprime q := by
    rw [fac,Nat.coprime_mul_iff_right]
    have odd := Nat.Even.sub_odd bound (even_two.pow_of_ne_zero hx.ne') hd
    exact ⟨odd.coprime_two_right.pow_right j,
      (Nat.coprime_sub_self_left bound).mpr (hd.coprime_two_left.pow_left x)⟩
  refine ⟨x,hx,fun L => ?_⟩
  obtain ⟨p,large,hp,congr⟩ := Nat.forall_exists_prime_gt_and_modEq (L+2^x) hq.ne' cop
  refine ⟨p-2^x,by omega,by omega,?_,by rwa [Nat.add_sub_of_le (by omega)]⟩
  apply Nat.ModEq.add_left_cancel' (2^x-d)
  convert congr.add_left a using 1 <;> dsimp [x] at * <;> omega
