import OMAReductions.R_LychrelNumbers_isLychrel10_196_R1

-- Proof of LychrelNumbers.isLychrel10_196.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `LychrelNumbers.isLychrel10_196.R1.H1`

Proves:
1. For every `n > 0`, `0 < rev10 n` (the leading digit of `n` is nonzero, so it becomes the
   nonzero constant term of `Nat.ofDigits 10 (Nat.digits 10 n).reverse`) and hence `n < lychrelStep n`.
2. Explicit verification that `lychrelStep^[k] 196` is not a base-10 palindrome for all `k < 15`.
-/

namespace OMA.P_LychrelNumbers_isLychrel10_196_R1_H1

open LychrelNumbers

lemma rev10_pos (n : ℕ) (hn : 0 < n) : 0 < rev10 n := by
  unfold rev10
  have hne : (Nat.digits 10 n) ≠ [] := by
    intro h
    have := Nat.ofDigits_digits 10 n
    rw [h] at this
    simp at this
    omega
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (by omega)
  cases hrev : (Nat.digits 10 n).reverse with
  | nil =>
    have : Nat.digits 10 n = [] := by
      have := congrArg List.reverse hrev
      simpa using this
    exact absurd this hne
  | cons d ds =>
    have hd_eq : d = (Nat.digits 10 n).getLast hne := by
      have h1 : (Nat.digits 10 n).reverse.head (List.reverse_ne_nil_iff.mpr hne) =
          (Nat.digits 10 n).getLast hne :=
        List.head_reverse (List.reverse_ne_nil_iff.mpr hne)
      simpa [hrev] using h1
    simp only [Nat.ofDigits_cons]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (hd_eq ▸ hlast)
    omega

lemma step_gt (n : ℕ) (hn : 0 < n) : n < lychrelStep n := by
  unfold lychrelStep
  have := rev10_pos n hn
  omega

lemma first_fifteen (k : ℕ) (hk : k < 15) : ¬ IsPalindrome10 (lychrelStep^[k] 196) := by
  dsimp only [IsPalindrome10]
  interval_cases k <;> decide

end OMA.P_LychrelNumbers_isLychrel10_196_R1_H1

theorem OMA.solution : OMA.R_LychrelNumbers_isLychrel10_196_R1.H1 :=
  ⟨OMA.P_LychrelNumbers_isLychrel10_196_R1_H1.step_gt,
   OMA.P_LychrelNumbers_isLychrel10_196_R1_H1.first_fifteen⟩
