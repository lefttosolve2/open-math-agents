import OMAStatements.S_mse_962573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_962573.main := by
  intro a hg
  have nd : ∀ c : ℕ, c ∣ 42 → 1 < c → ¬ (c : ℤ) ∣ a := by
    intro c hc h1 h
    have h42 : (c : ℤ) ∣ 42 := by exact_mod_cast hc
    have := Int.dvd_gcd h h42
    rw [hg] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have n2 : ¬ (2 : ℤ) ∣ a := by exact_mod_cast nd 2 (by norm_num) (by norm_num)
  have n3 : ¬ (3 : ℤ) ∣ a := by exact_mod_cast nd 3 (by norm_num) (by norm_num)
  have n7 : ¬ (7 : ℤ) ∣ a := by exact_mod_cast nd 7 (by norm_num) (by norm_num)
  have h8 : a ^ 6 ≡ 1 [ZMOD 8] := by
    have hr : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hm : a ≡ a % 8 [ZMOD 8] := (Int.mod_modEq a 8).symm
    rcases hr with hr | hr | hr | hr <;> rw [hr] at hm <;> exact (hm.pow 6).trans (by norm_num [Int.ModEq])
  have h3 : a ^ 6 ≡ 1 [ZMOD 3] := by
    have hr : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hm : a ≡ a % 3 [ZMOD 3] := (Int.mod_modEq a 3).symm
    rcases hr with hr | hr <;> rw [hr] at hm <;> exact (hm.pow 6).trans (by norm_num [Int.ModEq])
  have h7 : a ^ 6 ≡ 1 [ZMOD 7] := by
    have hr : a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by omega
    have hm : a ≡ a % 7 [ZMOD 7] := (Int.mod_modEq a 7).symm
    rcases hr with hr | hr | hr | hr | hr | hr <;> rw [hr] at hm <;> exact (hm.pow 6).trans (by norm_num [Int.ModEq])
  unfold Int.ModEq at h8 h3 h7 ⊢
  generalize a ^ 6 = X at h8 h3 h7 ⊢
  omega
