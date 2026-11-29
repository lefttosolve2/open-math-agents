import OMAStatements.S_mo_435104
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of mo-435104: A positive closed sum for the extended Stirling array

We establish recurrences for `wordSum` when prepending a bit to a binary word,
translate them to `H (Nat.bit b n) k`, and prove the main formula for `entries n k`
by binary induction (`Nat.binaryRec`). The Stirling number identity for `2^r - 1`
then follows by induction on `r`.
-/

namespace OMA.S_mo_435104

private lemma wordSum_nil (k : ℕ) : wordSum [] k = if k = 1 then 1 else 0 := by
  unfold wordSum marks pathWeight
  by_cases hk : k = 1
  · simp [hk]
  · simp [hk]
    omega

private lemma wordSum_zero (w : List Bool) : wordSum w 0 = 0 := by
  unfold wordSum
  simp

private lemma marks_cons {t : ℕ} (c : Bool) (u : Fin t → Bool) :
    marks (Fin.cons c u) = c.toNat + marks u := by
  unfold marks
  rw [Fin.sum_univ_succ]
  simp

private lemma pathWeight_cons (b : Bool) (w : List Bool) (c : Bool) (u : Fin w.length → Bool) :
    pathWeight (b :: w).get (Fin.cons c u) =
      (if c then b.toNat else 1 + marks u) * pathWeight w.get u := by
  unfold pathWeight
  dsimp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.cons_zero, List.get_eq_getElem, List.length_cons, Fin.val_zero,
      List.getElem_cons_zero]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Fin.sum_univ_succ]
      simp [marks, Fin.succ_pos]
    · simp
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.cons_succ, List.get_eq_getElem, List.length_cons, Fin.val_succ,
      List.getElem_cons_succ]
    cases u i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    · simp

private lemma wordSum_cons_false (w : List Bool) (k : ℕ) :
    wordSum (false :: w) k = k * wordSum w k := by
  unfold wordSum
  dsimp only [List.length_cons]
  rw [← (Fin.consEquiv (fun _ : Fin (w.length + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
  simp only [marks_cons, pathWeight_cons, Bool.toNat_true, Bool.toNat_false,
    ↓reduceIte, Bool.false_eq_true, zero_mul, ite_self, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs with h
  · rw [← h, add_comm]
  · simp

private lemma wordSum_cons_true (w : List Bool) (k : ℕ) :
    wordSum (true :: w) k = k * wordSum w k + wordSum w (k - 1) := by
  unfold wordSum
  dsimp only [List.length_cons]
  rw [← (Fin.consEquiv (fun _ : Fin (w.length + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
  simp only [marks_cons, pathWeight_cons, Bool.toNat_true, Bool.toNat_false,
    ↓reduceIte, Bool.false_eq_true, one_mul, zero_add]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs with h
    · rw [← h, add_comm]
    · simp
  · cases k with
    | zero =>
      simp
    | succ k' =>
      apply Finset.sum_congr rfl
      intro u _
      have hiff : 1 + marks u + 1 = k' + 1 ↔ marks u + 1 = k' := by omega
      simp only [Nat.add_sub_cancel, hiff]

private lemma wordSum_one (w : List Bool) : wordSum w 1 = 1 := by
  induction w with
  | nil => simp [wordSum_nil]
  | cons b w ih =>
    cases b
    · rw [wordSum_cons_false, one_mul, ih]
    · rw [wordSum_cons_true, one_mul, Nat.sub_self, wordSum_zero, add_zero, ih]

private lemma H_zero (k : ℕ) : H 0 k = if k = 1 then 1 else 0 := by
  simp [H, wordSum_nil]

private lemma H_k_zero (n : ℕ) : H n 0 = 0 :=
  wordSum_zero n.bits

private lemma H_k_one (n : ℕ) : H n 1 = 1 :=
  wordSum_one n.bits

private lemma H_bit_true (n k : ℕ) :
    H (Nat.bit true n) k = k * H n k + H n (k - 1) := by
  unfold H
  rw [Nat.bits_append_bit _ _ (fun _ => rfl), wordSum_cons_true]

private lemma H_bit_false {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    H (Nat.bit false n) k = k * H n k := by
  unfold H
  rw [Nat.bits_append_bit _ _ (fun h => (hn h).elim), wordSum_cons_false]

private lemma evenRow_zero_row :
    evenRow (fun k => if k = 1 ∨ k = 2 then (1 : ℚ) else 0) =
      fun k => if k = 1 ∨ k = 2 then 1 else 0 := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [evenRow]
    | 1 => simp [evenRow]
    | 2 => norm_num [evenRow]
    | 3 => norm_num [evenRow]
    | k + 4 =>
      rw [evenRow, ih (k + 3) (by omega)]
      simp

private lemma entries_zero (k : ℕ) :
    entries 0 k = if k = 1 ∨ k = 2 then 1 else 0 := by
  simp [entries]

private lemma entries_bit_true (n k : ℕ) :
    entries (Nat.bit true n) k = (k : ℚ) * entries n k + entries n (k - 1) := by
  have h := Nat.binaryRec_eq (motive := fun _ => ℕ → ℚ)
    (zero := fun k => if k = 1 ∨ k = 2 then 1 else 0)
    (bit := fun b _ v => if b then fun k => (k : ℚ) * v k + v (k - 1) else evenRow v)
    (b := true) (n := n) (Or.inl (by simpa using evenRow_zero_row))
  exact congr_fun h k

private lemma entries_bit_false (n k : ℕ) :
    entries (Nat.bit false n) k = evenRow (entries n) k := by
  have h := Nat.binaryRec_eq (motive := fun _ => ℕ → ℚ)
    (zero := fun k => if k = 1 ∨ k = 2 then 1 else 0)
    (bit := fun b _ v => if b then fun k => (k : ℚ) * v k + v (k - 1) else evenRow v)
    (b := false) (n := n) (Or.inl (by simpa using evenRow_zero_row))
  exact congr_fun h k

private lemma evenRow_formula (n : ℕ) (v : ℕ → ℚ)
    (hv : ∀ k, v k = ((k * H n k + H n (k - 1) : ℕ) : ℚ)) :
    ∀ k, evenRow v k = ((k * (k * H n k) + (k - 1) * H n (k - 1) : ℕ) : ℚ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [evenRow, H_k_zero]
    | 1 => simp [evenRow, H_k_one]
    | k + 2 =>
      rw [evenRow, hv (k + 2), hv (k + 1), ih (k + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      push_cast
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hne]
      ring

private lemma entries_eq_formula (n : ℕ) :
    ∀ k, entries n k = ((k * H n k + H n (k - 1) : ℕ) : ℚ) := by
  induction n using Nat.binaryRec with
  | zero =>
    intro k
    rw [entries_zero, H_zero, H_zero]
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => norm_num
    | k + 3 => simp
  | bit b n ih =>
    intro k
    cases b
    · by_cases hn : n = 0
      · subst hn
        have h0 : Nat.bit false 0 = 0 := rfl
        rw [h0]
        exact ih k
      · rw [entries_bit_false, evenRow_formula n (entries n) ih k, H_bit_false hn, H_bit_false hn]
    · rw [entries_bit_true, ih k, ih (k - 1), H_bit_true, H_bit_true]
      push_cast
      ring

private lemma entries_pow_two_sub_one (r : ℕ) :
    ∀ k, entries (2 ^ r - 1) k = Nat.stirlingSecond (r + 2) k := by
  induction r with
  | zero =>
    intro k
    simp only [pow_zero, Nat.sub_self, zero_add, entries_zero]
    match k with
    | 0 => simp
    | 1 => simp [Nat.stirlingSecond]
    | 2 => simp [Nat.stirlingSecond]
    | k + 3 =>
      simp only [Nat.reduceEqDiff, or_self, ↓reduceIte]
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp
  | succ r ih =>
    intro k
    have hbit : 2 ^ (r + 1) - 1 = Nat.bit true (2 ^ r - 1) := by
      simp only [Nat.bit_true, pow_succ]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    rw [hbit, entries_bit_true, ih k, ih (k - 1)]
    cases k with
    | zero =>
      simp
    | succ k' =>
      simp only [Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ]
      push_cast
      ring

end OMA.S_mo_435104

theorem OMA.solution : type_of% @OMA.S_mo_435104.main := by
  constructor
  · intro n k _
    exact OMA.S_mo_435104.entries_eq_formula n k
  · intro r k _
    exact OMA.S_mo_435104.entries_pow_two_sub_one r k
