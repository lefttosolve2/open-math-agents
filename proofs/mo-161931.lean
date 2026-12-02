import OMAStatements.S_mo_161931
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  classical
  intro q _ hq
  dsimp only
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hv : (2 : ℕ) = 0 := calc
      2 = ((2 : ℕ) : ZMod q).val :=
        (ZMod.val_natCast_of_lt (show (2 : ℕ) < q by omega)).symm
      _ = (0 : ZMod q).val := congrArg ZMod.val h
      _ = 0 := ZMod.val_zero
    exact (by decide : (2 : ℕ) ≠ 0) hv
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have hv : (3 : ℕ) = 0 := calc
      3 = ((3 : ℕ) : ZMod q).val :=
        (ZMod.val_natCast_of_lt (show (3 : ℕ) < q by omega)).symm
      _ = (0 : ZMod q).val := congrArg ZMod.val h
      _ = 0 := ZMod.val_zero
    exact (by decide : (3 : ℕ) ≠ 0) hv
  let r : ZMod q := -(2 : ZMod q)⁻¹
  have hr : 2 * r + 1 = 0 := by simp [r, h2]
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_add] at hr
    exact one_ne_zero hr
  have hr2 : r ≠ -2 := by
    intro h
    rw [h, show (2 : ZMod q) * (-2) + 1 = -3 by ring] at hr
    exact h3 (neg_eq_zero.mp hr)
  have hriff (x : ZMod q) : 2*x + 1 = 0 ↔ x = r := by
    constructor
    · intro hx
      exact mul_left_cancel₀ h2 (add_right_cancel (hx.trans hr.symm))
    · rintro rfl
      exact hr
  let A : Finset (ZMod q) := univ.erase 0
  have hbase : univ.filter (fun x : ZMod q => x ≠ 0) = A := by
    ext x
    simp [A]
  have htwins : A.filter (fun x => x + 2 ≠ 0) = A.erase (-2) := by
    ext x
    have h : x + 2 = 0 ↔ x = -2 := ⟨eq_neg_of_add_eq_zero_left, fun hx => by simp [hx]⟩
    simp [h, and_comm]
  have hgermain (B : Finset (ZMod q)) : B.filter (fun x => 2*x + 1 ≠ 0) = B.erase r := by
    ext x
    simp [hriff, and_comm]
  have hA : A.card = q - 1 := by
    simp [A, ZMod.card]
  have hT : (A.erase (-2)).card = q - 2 := by
    have hmem : (-2 : ZMod q) ∈ A := by simp [A, h2]
    rw [card_erase_of_mem hmem, hA]
    omega
  have hG : (A.erase r).card = q - 2 := by
    have hmem : r ∈ A := by simp [A, hr0]
    rw [card_erase_of_mem hmem, hA]
    omega
  have hB : ((A.erase (-2)).erase r).card = q - 3 := by
    have hmem : r ∈ A.erase (-2) := by simp [A, hr0, hr2]
    rw [card_erase_of_mem hmem, hT]
    omega
  rw [hbase, htwins, hgermain, hgermain, hA, hT, hG, hB]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q),
    Nat.cast_sub (by omega : 3 ≤ q)]
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : 0 < (q : ℝ) - 1 := by linarith
  have hQ2 : 0 < (q : ℝ) - 2 := by linarith
  constructor
  · field_simp
    <;> ring
  · rw [div_lt_div_iff₀ hQ2 hQ1]
    nlinarith
