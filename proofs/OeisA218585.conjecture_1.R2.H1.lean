import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib

-- Step OeisA218585.conjecture_1.R2.H1: an explicit x for each n (table), with x ^ 2 + x y + y ^ 2 prime checked by kernel trial division.

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np
namespace OMAHelp_np
def XX : List ℕ := [0, 0, 1, 1, 1, 2, 1, 1, 0, 1, 3, 2, 5, 1, 3, 1, 1, 5, 1, 3, 3, 1, 1, 2, 7, 1, 3, 5, 1, 2, 7, 3, 3, 7, 1, 3, 7, 4, 5, 1, 3, 3, 1, 4, 5, 4, 3, 5, 5, 4, 9, 1, 3, 2, 5, 1, 9, 4, 1, 3, 1, 3, 5, 1, 7, 2, 5, 1, 9, 5, 1, 2, 1, 3, 11, 2, 1, 2, 1, 1, 11, 1, 7, 6, 5, 7, 5, 4, 3, 12, 1, 1, 9, 2, 3, 2, 5, 3, 3, 4, 1]
lemma pos_of (n x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ n / 2) (hp : Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2)) : 0 < OeisA218585.a n := by
  unfold OeisA218585.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
  show 0 < (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0)
  rw [if_pos hp]; exact Nat.one_pos
end OMAHelp_np

open OMAHelp_np in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  have key : ∀ n < 101, 2 ≤ n → n ≠ 8 → 1 ≤ XX.getD n 0 ∧ XX.getD n 0 ≤ n / 2 ∧ isP (XX.getD n 0 ^ 2 + XX.getD n 0 * (n - XX.getD n 0) + (n - XX.getD n 0) ^ 2) = true := by decide +kernel
  intro n h1 h2 h3
  obtain ⟨a, b, c⟩ := key n (by omega) h1 h3
  exact pos_of n _ a b (prime_of_isP c)
