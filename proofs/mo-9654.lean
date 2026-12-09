import OMAStatements.S_mo_9654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_9654.main := by
  refine ⟨8 ^ 8, fun z hz => ?_⟩
  have hex : ∃ k, z + 52 ≤ (8 + k + 1) ^ (8 + k + 1) :=
    ⟨z + 52, le_trans (show z + 52 ≤ 8 + (z + 52) + 1 by omega) (Nat.le_self_pow (by omega) _)⟩
  have hx := Nat.find_spec hex
  have hw : (8 + Nat.find hex) ^ (8 + Nat.find hex) < z + 52 := by
    cases h : Nat.find hex with
    | zero => exact lt_trans hz (by omega)
    | succ m => exact lt_of_not_ge (Nat.find_min hex (show m < _ by omega))
  set n := 8 + Nat.find hex
  have hn : 8 ≤ n := Nat.le_add_right 8 _
  have h2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hkey : 3 * (n + 1) ^ (n + 1) ≤ n ^ n * n ^ n :=
    calc 3 * (n + 1) ^ (n + 1) = 3 * (n + 1) * (n + 1) ^ n := by ring
      _ ≤ 2 ^ n * 2 ^ n * (2 * n) ^ n := by gcongr <;> omega
      _ = (2 * 2 * 2) ^ n * n ^ n := by simp only [Nat.mul_pow]; ring
      _ ≤ n ^ n * n ^ n := by gcongr
  have hW : 8 ^ 8 ≤ n ^ n :=
    le_trans (Nat.pow_le_pow_right (by omega) hn) (Nat.pow_le_pow_left hn n)
  norm_num at hW
  refine ⟨n + 1, by omega, ?_⟩
  set W := n ^ n
  set X := (n + 1) ^ (n + 1)
  let q := (X - z - 52) / (W - 1)
  let r := (X - z - 52) % (W - 1)
  have hdm : (W - 1) * q + r = X - z - 52 := Nat.div_add_mod _ _
  have hrlt : r < W - 1 := Nat.mod_lt _ (by omega)
  have hWq : (W - 1) * q + q = q * W := by
    rw [show (W - 1) * q + q = q * (W - 1 + 1) by ring, Nat.sub_add_cancel]; omega
  have hq3 : q * 3 ≤ q * W := Nat.mul_le_mul_left q (by omega)
  have hq2 : 2 * q ≤ W := Nat.le_of_mul_le_mul_right
    (show 2 * q * W ≤ W * W by rw [mul_assoc]; omega) (by omega)
  set b := 2 * (52 + r) % 3 with hb
  set a := (52 + r - 26 * b) / 3 with ha
  have hR : 52 + r = 3 * a + 26 * b := by omega
  set o := z - (q + a + b) with ho
  have hval : X = q * W + a * 4 + b * 27 + o := by omega
  rw [show z = q + a + b + o by omega]
  refine ⟨Fin.append (Fin.append (Fin.append (fun _ => n) (fun _ => 2)) (fun _ => 3)) (fun _ => 1), ?_, ?_⟩
  · intro i
    repeat' (induction i using Fin.addCases <;> rename_i i <;> simp)
    all_goals omega
  · rw [hval]
    simp [Fin.sum_univ_add, smul_eq_mul, W] <;> norm_num
