import OMAReductions.R_oeis_a250362_R1
import Mathlib

/-!
# OEIS A250362, step R1.H1: the generating function

For `n ≥ 1`, `a n` counts the maps `w : Fin 4 → Fin (n + 1)` that are not
diagonal, where diagonal means `w i + i = w 0` for every `i`.

* A diagonal map is fixed by its first value `w 0`, and that value can be any
  number in the interval `[3, n]`.  So there are `n + 1 - 3` diagonal maps
  (`diagEquiv`, `card_diag`).
* Splitting all `(n + 1) ^ 4` maps into diagonal and non-diagonal ones gives
  `a n + (n + 1 - 3) = (n + 1) ^ 4` (`card_split`, `a_add`), hence over `ℤ`
  `a n = (n + 1) ^ 4 - (n - 2)` for `n ≥ 2`, together with `a 0 = 0` and
  `a 1 = 16`.
* The series identity is checked coefficientwise.  Multiplying by
  `(1 - X) ^ 5` takes a fifth difference.  For indices up to `6` both sides
  are evaluated numerically; from index `7` on, every term uses the quartic
  closed form, whose fifth difference is zero, and the right side is a
  polynomial of degree `6`.
-/

namespace OMA.P9_oeis_a250362_R1_H1

open OMA.S_oeis_a250362 PowerSeries

/-- Diagonal maps correspond to their first value, which lies in `[3, n]`. -/
private def diagEquiv (n : ℕ) :
    {w : ArrayChoice n // constantArray w} ≃ Set.Icc 3 n where
  toFun w := ⟨(w.1 0).val, by
    have h3 : (w.1 3).val + 3 = (w.1 0).val := w.2 3
    have hlt := (w.1 0).isLt
    exact Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun m := ⟨fun i => ⟨m.1 - i.val, by
      have hm := (Set.mem_Icc.mp m.2).2
      omega⟩, by
    intro i
    have hm := (Set.mem_Icc.mp m.2).1
    have hi := i.isLt
    show m.1 - i.val + i.val = m.1 - 0
    omega⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h3 : (w.1 3).val + 3 = (w.1 0).val := w.2 3
    have hi : (w.1 i).val + i.val = (w.1 0).val := w.2 i
    show (w.1 0).val - i.val = (w.1 i).val
    omega
  right_inv m := by
    apply Subtype.ext
    show m.1 - 0 = m.1
    omega

/-- There are `n + 1 - 3` diagonal maps. -/
private theorem card_diag (n : ℕ) :
    Nat.card {w : ArrayChoice n // constantArray w} = n + 1 - 3 := by
  rw [Nat.card_congr (diagEquiv n), Nat.card_coe_set_eq, Set.ncard_Icc_nat]

/-- Diagonal and non-diagonal maps together are all `(n + 1) ^ 4` maps. -/
private theorem card_split (n : ℕ) :
    Nat.card {w : ArrayChoice n // constantArray w} +
      Nat.card {w : ArrayChoice n // ¬ constantArray w} = (n + 1) ^ 4 := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (@constantArray n)), Nat.card_fun,
    Nat.card_fin, Nat.card_fin]

private theorem a_add (n : ℕ) (hn : n ≠ 0) : a n + (n + 1 - 3) = (n + 1) ^ 4 := by
  rw [a, if_neg hn, ← card_diag n]
  exact (Nat.add_comm _ _).trans (card_split n)

private theorem a_zero : a 0 = 0 := by
  rw [a, if_pos rfl]

private theorem a_one : a 1 = 16 := by
  have h := a_add 1 one_ne_zero
  simpa using h

/-- The quartic closed form, valid from `n = 2` on. -/
private theorem a_closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - ((n : ℤ) - 2) := by
  have h := a_add n (by omega)
  have hz : ((a n + (n + 1 - 3) : ℕ) : ℤ) = (((n + 1) ^ 4 : ℕ) : ℤ) := by rw [h]
  rw [Nat.cast_add, Nat.cast_sub (show 3 ≤ n + 1 by omega), Nat.cast_pow] at hz
  push_cast at hz
  linear_combination hz

theorem series_identity : OMA.R_oeis_a250362_R1.H1 := by
  unfold OMA.R_oeis_a250362_R1.H1
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ)) with hA
  have hL : (1 - X) ^ 5 * A = A - C (5 : ℤ) * (X ^ 1 * A) + C (10 : ℤ) * (X ^ 2 * A) -
      C (10 : ℤ) * (X ^ 3 * A) + C (5 : ℤ) * (X ^ 4 * A) - X ^ 5 * A := by
    simp only [map_ofNat]
    ring
  have hR : (X : PowerSeries ℤ) * (16 + X + 10 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + X ^ 5) =
      C (16 : ℤ) * X ^ 1 + X ^ 2 + C (10 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 4 -
        C (2 : ℤ) * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, hA, coeff_mk]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> norm_num [a_zero, a_one, a_closed]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [if_pos (show 1 ≤ m + 7 by omega), if_pos (show 2 ≤ m + 7 by omega),
      if_pos (show 3 ≤ m + 7 by omega), if_pos (show 4 ≤ m + 7 by omega),
      if_pos (show 5 ≤ m + 7 by omega), if_neg (show ¬ (m + 7 = 1) by omega),
      if_neg (show ¬ (m + 7 = 2) by omega), if_neg (show ¬ (m + 7 = 3) by omega),
      if_neg (show ¬ (m + 7 = 4) by omega), if_neg (show ¬ (m + 7 = 5) by omega),
      if_neg (show ¬ (m + 7 = 6) by omega), show m + 7 - 1 = m + 6 by omega,
      show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega,
      a_closed (m + 7) (by omega), a_closed (m + 6) (by omega), a_closed (m + 5) (by omega),
      a_closed (m + 4) (by omega), a_closed (m + 3) (by omega), a_closed (m + 2) (by omega)]
    push_cast
    ring

end OMA.P9_oeis_a250362_R1_H1

theorem OMA.solution : OMA.R_oeis_a250362_R1.H1 := OMA.P9_oeis_a250362_R1_H1.series_identity
