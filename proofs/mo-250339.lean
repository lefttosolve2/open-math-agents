import OMAStatements.S_mo_250339
import Mathlib

/-!
# Proof of MO 250339: Summability of a doubly exponentially decaying series

For `a, b > 1`, pick `K` with `2 * a < b ^ K`. Since `i ^ 2 ≤ 2 ^ i` for all `i ≥ 4`,
every `i ≥ max K 4` satisfies `K * i ≤ 2 ^ i`, hence
`a ^ i * (1 / b) ^ (2 ^ i) ≤ (a / b ^ K) ^ i < (1 / 2) ^ i`, giving summability by
comparison with the convergent geometric series.
-/

namespace OMA.Mse250339

private lemma sq_le_two_pow : ∀ m : ℕ, (m + 4) ^ 2 ≤ 2 ^ (m + 4) := by
  intro m
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hstep : (k + 5) ^ 2 ≤ 2 * (k + 4) ^ 2 := by
      calc
        (k + 5) ^ 2 ≤ (k + 5) ^ 2 + (k ^ 2 + 6 * k + 7) := Nat.le_add_right _ _
        _ = 2 * (k + 4) ^ 2 := by ring
    rw [show k + 1 + 4 = (k + 4) + 1 by omega]
    calc
      ((k + 4) + 1) ^ 2 = (k + 5) ^ 2 := by ring
      _ ≤ 2 * (k + 4) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (k + 4) := by gcongr
      _ = 2 ^ ((k + 4) + 1) := (pow_succ' _ _).symm

end OMA.Mse250339

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * a) hb
  let N : ℕ := max K 4
  rw [← summable_nat_add_iff N]
  let r : ℝ := a / b ^ K
  have hbK_pos : 0 < b ^ K := pow_pos (by linarith) K
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by
    dsimp [r]
    rw [div_lt_one hbK_pos]
    linarith
  have hgeom : Summable (fun k : ℕ => r ^ (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hr_nonneg hr_lt)
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hgeom
  intro k
  have hk4 : 4 ≤ k + N := le_trans (le_max_right K 4) (Nat.le_add_left N k)
  have hkK : K ≤ k + N := le_trans (le_max_left K 4) (Nat.le_add_left N k)
  have hsq : (k + N) ^ 2 ≤ 2 ^ (k + N) := by
    have := OMA.Mse250339.sq_le_two_pow (k + N - 4)
    rwa [Nat.sub_add_cancel hk4] at this
  have hKi : K * (k + N) ≤ 2 ^ (k + N) := by
    calc
      K * (k + N) ≤ (k + N) * (k + N) := Nat.mul_le_mul_right _ hkK
      _ = (k + N) ^ 2 := (sq _).symm
      _ ≤ 2 ^ (k + N) := hsq
  have hb1 : 1 / b ≤ 1 := div_le_one (by linarith) |>.mpr hb.le
  have hb0 : 0 ≤ 1 / b := by positivity
  have hpow_le : (1 / b) ^ (2 ^ (k + N)) ≤ (1 / b) ^ (K * (k + N)) :=
    pow_le_pow_of_le_one hb0 hb1 hKi
  have ha0 : 0 ≤ a ^ (k + N) := by positivity
  calc
    a ^ (k + N) * (1 / b) ^ (2 ^ (k + N)) ≤ a ^ (k + N) * (1 / b) ^ (K * (k + N)) :=
      mul_le_mul_of_nonneg_left hpow_le ha0
    _ = r ^ (k + N) := by
      dsimp [r]
      rw [pow_mul, one_div, inv_pow, ← mul_pow, div_eq_mul_inv]
