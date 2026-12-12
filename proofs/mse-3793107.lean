import OMAStatements.S_mse_3793107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3793107.main := by
  intro f
  constructor
  · rintro ⟨h2, hmul, hmono⟩
    have h1 : f 1 = 1 := by
      have := hmul 1 2
      rw [one_mul, h2] at this
      omega
    have hpow : ∀ k : ℕ, f (2 ^ k) = 2 ^ k := by
      intro k
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [pow_succ, hmul, ih, h2]
    have hgap : ∀ d n : ℕ, f n + d ≤ f (n + d) := by
      intro d
      induction d with
      | zero => intro n; simp
      | succ d ih =>
        intro n
        have h := hmono (show n + d < n + (d + 1) by omega)
        have h' := ih n
        omega
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := hmul 0 2
      rw [zero_mul, h2] at this
      show f 0 = 0
      omega
    · have hlt : n < 2 ^ n := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow n | exact Nat.lt_two_pow_self n
      have a := hgap (2 ^ n - n) n
      rw [show n + (2 ^ n - n) = 2 ^ n by omega, hpow] at a
      have b := hgap (n - 1) 1
      rw [show 1 + (n - 1) = n by omega, h1] at b
      show f n = n
      omega
  · rintro rfl
    exact ⟨rfl, fun m n => rfl, strictMono_id⟩
