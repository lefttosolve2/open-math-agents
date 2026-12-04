import OMAReductions.R_oeis_a250362_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
For `n ≠ 0`, the non-constant arrays `Fin 4 → Fin (n+1)` number `(n+1)^4 - (n-2)`.
That is a degree-4 polynomial, so its fifth backward difference vanishes for `n > 6`.
-/

open OMA.S_oeis_a250362

namespace A250362Count

/-- A constant array is determined by the entry at index 0, which is at least 3. -/
def constEquiv (n : ℕ) :
    {w : ArrayChoice n // constantArray w} ≃ {k : Fin (n + 1) // 3 ≤ k.val} where
  toFun w :=
    ⟨w.1 0, by
      have h := w.2 (⟨3, by decide⟩ : Fin 4)
      have h3 : ((⟨3, by decide⟩ : Fin 4).val) = 3 := rfl
      omega⟩
  invFun k :=
    ⟨fun i => ⟨k.1.val - i.val, by
        have hi : i.val ≤ 3 := Nat.le_of_lt_succ i.isLt
        have hk : k.1.val < n + 1 := k.1.isLt
        omega⟩,
      by
        intro i
        have hi : i.val ≤ 3 := Nat.le_of_lt_succ i.isLt
        have hle : i.val ≤ k.1.val := le_trans hi k.2
        have h0 : (0 : Fin 4).val = 0 := Fin.val_zero (n := 4)
        show (k.1.val - i.val) + i.val = k.1.val - (0 : Fin 4).val
        rw [h0, Nat.sub_zero, Nat.sub_add_cancel hle]⟩
  left_inv w := by
    refine Subtype.ext ?_
    funext i
    refine Fin.ext ?_
    show (w.1 0).val - i.val = (w.1 i).val
    have h := w.2 i
    have hi : i.val ≤ 3 := Nat.le_of_lt_succ i.isLt
    have h3 := w.2 (⟨3, by decide⟩ : Fin 4)
    have hv : ((⟨3, by decide⟩ : Fin 4).val) = 3 := rfl
    omega
  right_inv k := by
    refine Subtype.ext ?_
    refine Fin.ext ?_
    show k.1.val - (0 : Fin 4).val = k.1.val
    rw [Fin.val_zero (n := 4), Nat.sub_zero]

/-- Values `3, …, n` are a copy of `Fin (n - 2)`. -/
def ge3Equiv (n : ℕ) : {k : Fin (n + 1) // 3 ≤ k.val} ≃ Fin (n - 2) where
  toFun k :=
    ⟨k.1.val - 3, by
      have hk : k.1.val < n + 1 := k.1.isLt
      have h3 : 3 ≤ k.1.val := k.2
      omega⟩
  invFun i :=
    ⟨⟨i.val + 3, by
        have hi : i.val < n - 2 := i.isLt
        omega⟩,
      by
        exact Nat.le_add_left 3 i.val⟩
  left_inv k := by
    refine Subtype.ext ?_
    refine Fin.ext ?_
    show (k.1.val - 3) + 3 = k.1.val
    omega
  right_inv i := by
    refine Fin.ext ?_
    show (i.val + 3) - 3 = i.val
    omega

lemma card_const (n : ℕ) : Nat.card {w : ArrayChoice n // constantArray w} = n - 2 := by
  rw [Nat.card_congr ((constEquiv n).trans (ge3Equiv n)), Nat.card_fin]

lemma a_eq (n : ℕ) (hn : n ≠ 0) : a n = (n + 1) ^ 4 - (n - 2) := by
  unfold a
  rw [if_neg hn]
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have htot : Fintype.card (ArrayChoice n) = (n + 1) ^ 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  have hsub : Fintype.card {w : ArrayChoice n // constantArray w} = n - 2 := by
    rw [← Nat.card_eq_fintype_card, card_const]
  rw [htot, hsub]

lemma cast_a (m : ℕ) (hm : 2 ≤ m) :
    (a m : ℤ) = ((m : ℤ) + 1) ^ 4 - ((m : ℤ) - 2) := by
  have hm0 : m ≠ 0 := by omega
  rw [a_eq m hm0]
  have hle : m - 2 ≤ (m + 1) ^ 4 := by
    have h1 : m - 2 ≤ m + 1 := by omega
    have hpow : m + 1 ≤ (m + 1) ^ 4 := by
      simpa [Nat.pow_one] using
        Nat.pow_le_pow_right (n := m + 1) (Nat.succ_pos m) (show 1 ≤ 4 by decide)
    exact le_trans h1 hpow
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_add_one]
  simp only [Nat.cast_ofNat]

lemma cast_shift (n k : ℕ) (hk : k ≤ n) (hm : 2 ≤ n - k) :
    (a (n - k) : ℤ) = ((n : ℤ) - k + 1) ^ 4 - ((n : ℤ) - k - 2) := by
  rw [cast_a (n - k) hm, Nat.cast_sub hk]

end A250362Count

theorem OMA.solution : OMA.R_oeis_a250362_R1.H2 := by
  intro n hn
  rw [A250362Count.cast_a n (by omega : 2 ≤ n)]
  rw [A250362Count.cast_shift n 1 (by omega) (by omega)]
  rw [A250362Count.cast_shift n 2 (by omega) (by omega)]
  rw [A250362Count.cast_shift n 3 (by omega) (by omega)]
  rw [A250362Count.cast_shift n 4 (by omega) (by omega)]
  rw [A250362Count.cast_shift n 5 (by omega) (by omega)]
  ring

