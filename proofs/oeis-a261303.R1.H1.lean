import OMAReductions.R_oeis_a261303_R1
import Mathlib

-- Step oeis-a261303.R1.H1: the recurrence is walked in the kernel in chunks of 500 steps, checking primality at every zero.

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

namespace OMAHelp_walk
def walk (step : ℕ → ℕ → ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, x, y => x == y
  | k + 1, n, x, y => P n x && walk step P k (n + 1) (step n x) y
lemma walk_spec (step : ℕ → ℕ → ℕ) (P : ℕ → ℕ → Bool) (f : ℕ → ℕ)
    (hs : ∀ n, f (n + 1) = step n (f n)) : ∀ k n y, walk step P k n (f n) y = true →
    (∀ j < k, P (n + j) (f (n + j)) = true) ∧ f (n + k) = y := by
  intro k
  induction k with
  | zero => intro n y h; simp only [walk, beq_iff_eq] at h; exact ⟨fun j hj => absurd hj (by omega), h⟩
  | succ k ih =>
    intro n y h
    simp only [walk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [← hs] at h2
    obtain ⟨a, b⟩ := ih (n + 1) y h2
    refine ⟨fun j hj => ?_, by rw [show n + (k + 1) = n + 1 + k by omega]; exact b⟩
    rcases j with _ | j
    · simpa using h1
    · have := a j (by omega); rwa [show n + 1 + j = n + (j + 1) by omega] at this
end OMAHelp_walk

open OMAHelp_np OMAHelp_walk OMA.S_oeis_a261303 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := by
  have e0 : a 0 = 1 := rfl
  have w0 := walk_spec (fun m x => if m = 0 then 1 else Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * m + 2) : ℤ))) (fun n x => decide (n ≤ 3000 → 3 ≤ n → x = 0 → isP (3 * n + 2) = true)) a (fun n => rfl) 500 0 835 (by rw [e0]; decide +kernel)
  have e1 : a 500 = 835 := w0.2
  have w1 := walk_spec (fun m x => if m = 0 then 1 else Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * m + 2) : ℤ))) (fun n x => decide (n ≤ 3000 → 3 ≤ n → x = 0 → isP (3 * n + 2) = true)) a (fun n => rfl) 500 500 335 (by rw [e1]; decide +kernel)
  have e2 : a 1000 = 335 := w1.2
  have w2 := walk_spec (fun m x => if m = 0 then 1 else Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * m + 2) : ℤ))) (fun n x => decide (n ≤ 3000 → 3 ≤ n → x = 0 → isP (3 * n + 2) = true)) a (fun n => rfl) 500 1000 3807 (by rw [e2]; decide +kernel)
  have e3 : a 1500 = 3807 := w2.2
  have w3 := walk_spec (fun m x => if m = 0 then 1 else Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * m + 2) : ℤ))) (fun n x => decide (n ≤ 3000 → 3 ≤ n → x = 0 → isP (3 * n + 2) = true)) a (fun n => rfl) 500 1500 3307 (by rw [e3]; decide +kernel)
  have e4 : a 2000 = 3307 := w3.2
  have w4 := walk_spec (fun m x => if m = 0 then 1 else Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * m + 2) : ℤ))) (fun n x => decide (n ≤ 3000 → 3 ≤ n → x = 0 → isP (3 * n + 2) = true)) a (fun n => rfl) 500 2000 2807 (by rw [e4]; decide +kernel)
  have e5 : a 2500 = 2807 := w4.2
  have w5 := walk_spec (fun m x => if m = 0 then 1 else Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * m + 2) : ℤ))) (fun n x => decide (n ≤ 3000 → 3 ≤ n → x = 0 → isP (3 * n + 2) = true)) a (fun n => rfl) 500 2500 2307 (by rw [e5]; decide +kernel)
  have e6 : a 3000 = 2307 := w5.2
  have w6 := walk_spec (fun m x => if m = 0 then 1 else Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * m + 2) : ℤ))) (fun n x => decide (n ≤ 3000 → 3 ≤ n → x = 0 → isP (3 * n + 2) = true)) a (fun n => rfl) 1 3000 2306 (by rw [e6]; decide +kernel)
  have e7 : a 3001 = 2306 := w6.2
  intro n hlo hn h0
  have key : ∀ n ≤ 3000, (decide (n ≤ 3000 → 3 ≤ n → a n = 0 → isP (3 * n + 2) = true)) = true := by
    intro n hn
    by_cases h0 : n < 500
    · have := (w0.1 (n - 0) (by omega)); rwa [show 0 + (n - 0) = n by omega] at this
    by_cases h1 : n < 1000
    · have := (w1.1 (n - 500) (by omega)); rwa [show 500 + (n - 500) = n by omega] at this
    by_cases h2 : n < 1500
    · have := (w2.1 (n - 1000) (by omega)); rwa [show 1000 + (n - 1000) = n by omega] at this
    by_cases h3 : n < 2000
    · have := (w3.1 (n - 1500) (by omega)); rwa [show 1500 + (n - 1500) = n by omega] at this
    by_cases h4 : n < 2500
    · have := (w4.1 (n - 2000) (by omega)); rwa [show 2000 + (n - 2000) = n by omega] at this
    by_cases h5 : n < 3000
    · have := (w5.1 (n - 2500) (by omega)); rwa [show 2500 + (n - 2500) = n by omega] at this
    · have := (w6.1 (n - 3000) (by omega)); rwa [show 3000 + (n - 3000) = n by omega] at this
  have := key n hn
  simp only [decide_eq_true_eq] at this
  exact prime_of_isP (this hn (by omega) h0)
