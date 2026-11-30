import OMAStatements.S_mo_105657
import Mathlib

open Finset OMA.S_mo_105657

private lemma first (r n : ℕ) : rBell r n =
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) * rBell (r + 1) k := by
  unfold rBell
  simp only [Nat.cast_add, Nat.cast_one, mul_sum]
  have inner (j : ℕ) (hj : j ≤ n) :
      (n.choose j : ℤ) * (r : ℤ) ^ (n - j) =
      ∑ k ∈ Ico j (n + 1), (n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) * ((r : ℤ) + 1) ^ (k - j) := by
    rw [sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]
    have hb := add_pow ((r : ℤ) + 1) (-1 : ℤ) (n - j)
    rw [show (r : ℤ) + 1 + -1 = r by ring] at hb
    rw [hb, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have hc : (n.choose (j + k) : ℤ) * ((j + k).choose j : ℤ) = (n.choose j : ℤ) * ((n - j).choose k : ℤ) := by
      exact_mod_cast (by simpa using Nat.choose_mul (n := n) (k := j + k) (s := j) (by omega))
    simp only [Nat.add_sub_cancel_left, show n - (j + k) = n - j - k by omega]
    linear_combination ((r : ℤ) + 1) ^ k * (-1 : ℤ) ^ (n - j - k) * hc.symm
  calc ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (r : ℤ) ^ (n - j) * j.bell
      = ∑ j ∈ Ico 0 (n + 1), ∑ k ∈ Ico j (n + 1),
          ((n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) * ((r : ℤ) + 1) ^ (k - j)) * j.bell := by
        rw [Nat.Ico_zero_eq_range]
        exact sum_congr rfl fun j hj => by rw [inner j (Nat.lt_succ_iff.mp (mem_range.mp hj)), sum_mul]
    _ = ∑ k ∈ Ico 0 (n + 1), ∑ j ∈ Ico 0 (k + 1),
          ((n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) * ((r : ℤ) + 1) ^ (k - j)) * j.bell :=
        sum_Ico_Ico_comm 0 (n + 1) _
    _ = _ := by simp only [Nat.Ico_zero_eq_range]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_105657.main := by
  refine ⟨first, fun n => ?_⟩
  have h0 : rBell 0 n = n.bell := by
    rw [rBell, sum_eq_single n]
    · simp
    · exact fun k hk hkn => by simp [show n - k ≠ 0 by have := mem_range.mp hk; omega]
    · simp
  have h1 (m : ℕ) : rBell 1 m = (m + 1).bell := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← sum_range_reflect]; push_cast
    simp only [rBell, Nat.cast_one, one_pow, mul_one]
    exact sum_congr rfl fun k hk => by
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Nat.sub_sub_self hk', Nat.choose_symm hk']
  simpa only [h0, zero_add, h1] using first 0 n
