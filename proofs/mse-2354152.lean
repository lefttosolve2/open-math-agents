import OMAStatements.S_mse_2354152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2354152.main := by
  intro x _ hx3 a h0 hs
  by_contra hne
  have hodd : ∀ n, Odd (a n) := fun n => Nat.not_even_iff_odd.mp (fun he => hne ⟨n, he⟩)
  have key : ∀ n, 2 ^ n * (a n - 1) = 3 ^ n * (x - 1) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ m ih =>
      obtain ⟨k, hk⟩ := hodd m
      have e : a (m + 1) = 3 * k + 1 := by
        rw [hs, hk]
        omega
      have ih' : 2 ^ m * (2 * k) = 3 ^ m * (x - 1) := by
        rw [← ih, hk, Nat.add_sub_cancel]
      rw [e, Nat.add_sub_cancel]
      calc 2 ^ (m + 1) * (3 * k) = 3 * (2 ^ m * (2 * k)) := by ring
        _ = 3 * (3 ^ m * (x - 1)) := by rw [ih']
        _ = 3 ^ (m + 1) * (x - 1) := by ring
  have hd : 2 ^ x ∣ (x - 1) * 3 ^ x := ⟨a x - 1, by rw [key x]; ring⟩
  have h2 := Nat.le_of_dvd (by omega) ((Nat.Coprime.pow x x (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_right hd)
  have h3 : x < 2 ^ x := Nat.lt_two_pow_self
  omega
