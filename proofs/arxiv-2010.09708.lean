import OMAStatements.S_arxiv_2010_09708
import Mathlib

/-!
Since q is a primitive n-th root of unity, a ↦ q ^ a.val turns addition in ZMod n
into multiplication. Translation by m permutes A, so the sum S satisfies
S = q ^ m.val * S, and q ^ m.val ≠ 1 because 0 < m.val < n. Hence S = 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hA
  have hpow : ∀ k : ℕ, q ^ (k % n) = q ^ k := fun k => by
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  have hadd : ∀ a b : ZMod n, q ^ (a + b).val = q ^ a.val * q ^ b.val := by
    intro a b
    rw [ZMod.val_add, hpow, pow_add]
  have hS : ∑ a ∈ A, q ^ a.val = ∑ a ∈ A, q ^ (a + m).val := by
    refine Finset.sum_nbij' (fun a => a - m) (fun a => a + m) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact (hA (a - m)).1 (by rwa [sub_add_cancel])
    · intro a ha
      exact (hA a).2 ha
    · intro a _
      exact sub_add_cancel a m
    · intro a _
      exact add_sub_cancel_right a m
    · intro a _
      rw [sub_add_cancel]
  have hS2 : ∑ a ∈ A, q ^ (a + m).val = q ^ m.val * ∑ a ∈ A, q ^ a.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hadd, mul_comm]
  have hne : q ^ m.val ≠ 1 :=
    hq.pow_ne_one_of_pos_of_lt ((ZMod.val_ne_zero m).2 hm) (ZMod.val_lt m)
  have key : (1 - q ^ m.val) * ∑ a ∈ A, q ^ a.val = 0 := by
    rw [sub_mul, one_mul, ← hS2, ← hS, sub_self]
  rcases mul_eq_zero.1 key with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h
