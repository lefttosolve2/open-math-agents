import OMAStatements.S_arxiv_2010_09708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  open Finset in
  intro n _ q hq A m hm hA
  have hp (a : ZMod n) : q ^ (a+m).val = q^a.val * q^m.val := by
    rw [ZMod.val_add,← pow_eq_pow_mod (a.val + m.val) hq.pow_eq_one,pow_add]
  have he : (∑ a ∈ A, q ^ (a+m).val) = ∑ a ∈ A, q ^ a.val := by
    apply sum_bij (fun a _ => a+m)
    · intro a ha
      exact (hA a).2 ha
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro a ha
      refine ⟨a-m,(hA (a-m)).1 ?_,sub_add_cancel _ _⟩
      simpa using ha
    · intros
      rfl
  have hn : q ^ m.val ≠ 1 := by
    intro h
    have hd : n ∣ m.val := hq.dvd_of_pow_eq_one _ h
    have hz : m.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt m)
    exact hm ((m.val_eq_zero).1 hz)
  simp_rw [hp,← sum_mul] at he
  have hh : (∑ a ∈ A, q^a.val) * (q^m.val - 1) = 0 := by
    rw [mul_sub,mul_one,he,sub_self]
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn)
