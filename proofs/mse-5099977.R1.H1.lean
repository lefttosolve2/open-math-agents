import OMAReductions.R_mse_5099977_R1
import Mathlib

namespace OMA.MSE5099977H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def pt (n : ℕ) : Bool := 2 ≤ n && go n 2 1100

lemma pt_prime (n : ℕ) (hn : n < 1102 * 1102) (h : pt n = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [go_spec n 1100 2 (by norm_num) (by omega)] at h2
  exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩

set_option maxRecDepth 100000 in
def W : List ℕ := [0, 0, 1, 2, 1, 2, 1, 4, 5, 2, 1, 2, 1, 4, 3, 2, 1, 6, 1, 10, 3, 2, 1, 6, 13, 4, 3, 4, 1, 2, 1, 10, 11, 10, 3, 2, 1, 4, 5, 2, 1, 2, 1, 4, 9, 14, 1, 6, 5, 4, 3, 2, 1, 14, 5, 6, 5, 4, 1, 12, 1, 6, 5, 10, 3, 2, 1, 4, 15, 2, 1, 8, 1, 6, 27, 8, 3, 6, 1, 4, 3, 2, 1, 6, 5, 12, 11, 20, 1, 12, 7, 6, 5, 4, 3, 2, 1, 4, 5, 2, 1, 6, 1, 6, 3, 2, 1, 6, 1, 22, 3, 2, 1, 14, 13, 12, 11, 10, 9, 8, 11, 6, 15, 14, 3, 2, 1, 4, 9, 8, 1, 6, 5, 16, 15, 2, 1, 20, 1, 12, 17, 8, 9, 6, 7, 12, 3, 10, 1, 8, 1, 6, 5, 4, 3, 2, 1, 10, 9, 20, 13, 6, 1, 4, 17, 2, 1, 14, 25, 4, 9, 26, 1, 6, 19, 4, 5, 4, 1, 2, 1, 10, 11, 10, 7, 8, 7, 6, 5, 2, 1, 2, 1, 4, 5, 16, 1, 44, 1, 12, 29, 10, 21, 26, 7, 6, 5, 4, 15, 2, 1, 22, 11, 10, 25, 8, 11, 6, 5, 4, 3, 2, 1, 34, 3, 8, 1, 24, 1, 12, 3, 2, 1, 6, 5, 4, 3, 14, 1, 2, 1, 10, 9, 20, 7, 6, 5, 30, 21, 2, 1, 18, 19, 4, 9, 14, 1, 6, 5, 10, 9, 2, 1, 6, 5, 4, 11, 4, 1, 8, 1, 6, 5, 4, 3, 18, 1, 4, 69, 4, 1, 2, 1, 24, 9, 8, 7, 6, 29, 22, 17, 16, 1, 20, 13, 12, 11, 10, 9, 8, 11, 10, 5, 4, 7, 6, 1, 4, 29, 2, 1, 6, 1, 54, 65, 2, 1, 30, 19, 18, 17, 32, 15, 14, 7, 6, 23, 10, 9, 2, 1, 6, 35, 14, 15, 12, 1, 10, 11, 8, 7, 8, 91, 4, 3, 2, 1, 6, 1, 10, 3, 22, 1, 14, 13, 12, 3, 10, 1, 30, 7, 58, 5, 4, 3, 18, 1, 6, 11, 10, 9, 2, 1, 6, 5, 8, 3, 20, 1, 18, 39, 8, 1, 36, 13, 12, 15, 14, 1, 42, 7, 6, 9, 64, 25, 6, 1, 34, 35, 22, 1, 8, 19, 16, 17, 4, 13, 24, 1, 10, 9, 10, 9, 26, 17, 28, 3, 4, 1, 2, 1, 10, 11, 10, 7, 6, 5, 4, 5, 2, 1, 2, 1, 34, 9, 4, 13, 20, 1, 10, 3, 2, 1, 6, 5, 16, 15, 20, 1, 8, 11, 6, 11, 14, 13, 2, 1, 30, 21, 2, 1, 6, 1, 24, 15, 56, 1, 20, 19, 10, 9, 8, 19, 36, 5, 4, 3, 14, 1, 8, 7, 6, 5, 4, 3, 2, 1, 4, 15, 20, 1, 8, 11, 10, 9, 52, 3, 26, 1, 4, 21, 56, 1, 6, 5, 16, 15, 34, 1, 14, 47, 12, 35, 34, 27, 32, 7, 4, 5, 2, 1, 36, 1, 24, 33, 22, 21, 36, 29, 28, 17, 26, 9, 30, 7, 12, 11, 26, 19, 38, 1, 22, 5, 14, 19, 2, 1, 10, 9, 14, 7, 6, 11, 4, 3, 8, 1, 6, 5, 4, 17, 2, 1, 14, 13, 6, 3, 4, 1, 18, 1, 16, 5, 4, 3, 2, 1, 36, 29, 22, 13, 18, 19, 4, 3, 2, 1, 14, 11, 4, 11, 8, 1, 6, 5, 4, 3, 4, 1, 8, 1, 6, 5, 14, 9, 26, 1, 6, 5, 4, 3, 2, 1, 60, 29, 2, 1, 60, 1, 22, 27, 10, 21, 30, 29, 18, 15, 14, 15, 2, 1, 10, 9, 14, 13, 8, 5, 4, 5, 2, 1, 2, 1, 16, 3, 2, 1, 14, 11, 10, 3, 2, 1, 6, 5, 4, 27, 16, 1, 2, 1, 12, 11, 14, 27, 18, 7, 6, 75, 4, 3, 6, 1, 4, 9, 26, 1, 14, 5, 22, 11, 28, 1, 74, 7, 6, 33, 4, 21, 12, 1, 10, 9, 34, 25, 56, 13, 4, 41, 2, 1, 18, 25, 6, 23, 14, 21, 36, 1, 18, 17, 8, 31, 26, 5, 4, 11, 34, 1, 14, 19, 6, 29, 20, 15, 2, 1, 6, 11, 4, 9, 8, 1, 10, 5, 8, 7, 6, 1, 4, 3, 2, 1, 26, 7, 12, 23, 14, 9, 2, 1, 6, 5, 16, 7, 2, 1, 16, 71, 10, 1, 8, 25, 24, 5, 4, 21, 6, 1, 42, 3, 2, 1, 24, 35, 36, 11, 20, 19, 30, 29, 16, 5, 26, 13, 2, 1, 34, 35, 22, 7, 36, 61, 16, 3, 14, 1, 14, 11, 22, 23, 10, 9, 20, 5, 4, 21, 4, 1, 2, 1, 10, 9, 14, 15, 8, 41, 6, 5, 8, 1, 8, 1, 30, 3, 4, 1, 26, 1, 10, 29, 28, 31, 6, 23, 18, 27, 20, 1, 38, 17, 12, 21, 10, 13, 8, 7, 16, 5, 8, 3, 6, 1, 4, 5, 8, 1, 26, 1, 22, 17, 2, 1, 74, 19, 16, 17, 16, 19, 12, 7, 6, 65, 10, 9, 8, 1, 34, 5, 2, 1, 26, 1, 4, 23, 22, 1, 50, 31, 22, 17, 62, 15, 14, 17, 16, 11, 10, 21, 8, 7, 6, 45, 4, 3, 2, 1, 30, 21, 10, 1, 26, 29, 6, 15, 52, 3, 20, 1, 22, 17, 8, 15, 14, 5, 4, 21, 14, 1, 8, 23, 10, 9, 4, 3, 2, 1, 10, 9, 2, 1, 6, 35, 10, 3, 8, 1, 6, 19, 4, 3, 16, 1, 30, 23, 22, 15, 14, 9, 8, 31, 16, 15, 4, 27, 2, 1, 16, 9, 8, 1, 6, 5, 40, 39, 2, 1, 14, 19, 4, 11, 10, 1, 14, 29, 12, 5, 10, 9, 2, 1, 18, 69, 16, 25, 14, 1, 24, 11, 34, 9]

def ok (n : ℕ) : Bool :=
  n < 2 || (1 ≤ W.getD n 0 && W.getD n 0 ≤ n && pt (n + W.getD n 0) && pt (n * W.getD n 0 + 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk : (List.range 1001).all ok = true := by decide +kernel

end OMA.MSE5099977H1

open OMA.MSE5099977H1 in
theorem OMA.solution : OMA.R_mse_5099977_R1.H1 := by
  intro n h2 h1000
  have h := List.all_eq_true.mp chk n (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨hk1, hkn⟩, hp1⟩, hp2⟩
  · omega
  · have hk : W.getD n 0 ≤ 1000 := by omega
    refine ⟨W.getD n 0, hk1, hkn, pt_prime _ (by omega) hp1, pt_prime _ ?_ hp2⟩
    have : n * W.getD n 0 ≤ 1000 * 1000 := Nat.mul_le_mul (by omega) hk
    omega
