import OMAStatements.S_mo_358318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358318.main := by
  intro n hn hpow A _ _ H hmul htrunc ev hev sq hsq dual hd hadj hPD
  refine hPD _ (hd _) fun x hx => ?_
  have hp : ∀ m ≥ 1, x ^ m ∈ H m := Nat.le_induction (by simpa) fun m _ ih => by rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have h2 : (2 : A) = 0 := by rw [← map_ofNat (algebraMap (ZMod 2) A) 2]; exact map_zero _
  have fr : ∀ m (a b : A), (a + b) ^ 2 ^ m = a ^ 2 ^ m + b ^ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro a b; rw [pow_succ, pow_mul, ih]; linear_combination a ^ 2 ^ m * b ^ 2 ^ m * h2
  have hs : ∀ m, sq (∑ k ∈ Finset.range m, x ^ 2 ^ k) = x + x ^ 2 ^ m := fun m => by
    induction m with
    | zero => simp [← two_mul, h2]
    | succ m ih => rw [Finset.sum_range_succ, map_add, ih, map_pow, hsq x hx, fr]; linear_combination x ^ 2 ^ m * h2
  have h := hadj (∑ k ∈ Finset.range n, x ^ 2 ^ k)
  rwa [hs, (by simpa [htrunc _ Nat.lt_two_pow_self] using hp (2 ^ n) Nat.one_le_two_pow : x ^ 2 ^ n = 0), add_zero, map_sum, map_sum,
    Finset.sum_eq_zero fun k _ => hev _ _ (hpow k).symm (hp _ Nat.one_le_two_pow),
    Finset.sum_eq_single (n - 1) (fun i _ _ => hev (i + 1) _ (by omega) (hmul _ _ _ _ (hd i) hx)) (by simp)] at h
