import OMAReductions.R_oeis_a282410_R1_H1_R1
import Mathlib

-- Step oeis-a282410.R1.H1.R1.H2: the binomial coefficient is rewritten by the factorial formula and the kernel evaluates it modulo p^5 for every prime 5 <= p <= 1000. Checked in 13 kernel chunks.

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

namespace OMAHelp_af
def allFrom {α : Type} (P : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | n, a :: l => P n a && allFrom P (n + 1) l
lemma allFrom_spec {α : Type} (P : ℕ → α → Bool) : ∀ (l : List α) (n : ℕ),
    allFrom P n l = true → ∀ i < l.length, ∃ a, P (n + i) a = true
  | [], n, _, i, hi => absurd hi (by simp)
  | a :: l, n, h, i, hi => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨a, by simpa using h.1⟩
    · obtain ⟨b, hb⟩ := allFrom_spec P l (n + 1) h.2 i (by simpa using hi)
      exact ⟨b, by rwa [show n + (i + 1) = n + 1 + i by omega]⟩
end OMAHelp_af

namespace OMAHelp_lem
lemma tri_le (z : ℕ) : z ≤ z * (z + 1) / 2 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · nlinarith
lemma tet_le (z : ℕ) : z ≤ z * (z + 1) * (z + 2) / 6 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · have : 6 ≤ (z + 1) * (z + 2) := by nlinarith
    nlinarith
lemma hex_le (x : ℕ) (hx : 0 < x) : x ≤ x * (2 * x - 1) := by
  have : 1 ≤ 2 * x - 1 := by omega
  nlinarith
lemma tot_sq (y : ℕ) : y ≤ Nat.totient (y ^ 2) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  have e : Nat.totient (y * y) = Nat.totient y * y := by
    rw [mul_assoc] at h; exact Nat.eq_of_mul_eq_mul_left hp h
  rw [sq, e]; nlinarith
def tf (x : ℕ) : ℕ := if x = 1 then 1 else x * (x - 1)
lemma tot_tf (x : ℕ) (h : x = 1 ∨ x.Prime) : Nat.totient (x ^ 2) = tf x := by
  rcases h with rfl | hp
  · simp [tf]
  · rw [Nat.totient_prime_pow hp (by norm_num), tf, if_neg hp.one_lt.ne']
    simp
end OMAHelp_lem
namespace OMAHelp_lem
lemma tot_sq_eq (y : ℕ) : Nat.totient (y ^ 2) = y * Nat.totient y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  rw [mul_assoc] at h
  rw [sq, Nat.eq_of_mul_eq_mul_left hp h, mul_comm]
end OMAHelp_lem


namespace OMAHelp_w
open OMAHelp_np OMAHelp_af OMAHelp_lem
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
def PP : ℕ → ℕ → Bool := fun p _ => decide (isP p = true → 5 ≤ p → (2 * p - 1).factorial / ((p - 1).factorial * (2 * p - 1 - (p - 1)).factorial) % p ^ 5 ≠ 1)
def L0 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L1 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L2 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L3 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L4 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L5 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L6 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L7 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L8 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L9 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L10 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L11 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L12 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok0 : allFrom PP 0 L0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok1 : allFrom PP 257 L1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok2 : allFrom PP 379 L2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok3 : allFrom PP 463 L3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok4 : allFrom PP 557 L4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok5 : allFrom PP 617 L5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok6 : allFrom PP 677 L6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok7 : allFrom PP 743 L7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok8 : allFrom PP 809 L8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok9 : allFrom PP 853 L9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok10 : allFrom PP 887 L10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok11 : allFrom PP 947 L11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ok12 : allFrom PP 991 L12 = true := by decide +kernel
end OMAHelp_w

open OMAHelp_np OMAHelp_af OMAHelp_lem OMAHelp_w in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H2 := by
  have c0 := allFrom_spec PP L0 0 ok0
  have c1 := allFrom_spec PP L1 257 ok1
  have c2 := allFrom_spec PP L2 379 ok2
  have c3 := allFrom_spec PP L3 463 ok3
  have c4 := allFrom_spec PP L4 557 ok4
  have c5 := allFrom_spec PP L5 617 ok5
  have c6 := allFrom_spec PP L6 677 ok6
  have c7 := allFrom_spec PP L7 743 ok7
  have c8 := allFrom_spec PP L8 809 ok8
  have c9 := allFrom_spec PP L9 853 ok9
  have c10 := allFrom_spec PP L10 887 ok10
  have c11 := allFrom_spec PP L11 947 ok11
  have c12 := allFrom_spec PP L12 991 ok12
  have key : ∀ n < 1001, ∃ w : ℕ, PP n w = true := by
    intro n hn
    by_cases h0 : n < 257
    · obtain ⟨w, hw⟩ := c0 (n - 0) (by rw [show L0.length = 257 from rfl]; omega)
      rw [show 0 + (n - 0) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h1 : n < 379
    · obtain ⟨w, hw⟩ := c1 (n - 257) (by rw [show L1.length = 122 from rfl]; omega)
      rw [show 257 + (n - 257) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h2 : n < 463
    · obtain ⟨w, hw⟩ := c2 (n - 379) (by rw [show L2.length = 84 from rfl]; omega)
      rw [show 379 + (n - 379) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h3 : n < 557
    · obtain ⟨w, hw⟩ := c3 (n - 463) (by rw [show L3.length = 94 from rfl]; omega)
      rw [show 463 + (n - 463) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h4 : n < 617
    · obtain ⟨w, hw⟩ := c4 (n - 557) (by rw [show L4.length = 60 from rfl]; omega)
      rw [show 557 + (n - 557) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h5 : n < 677
    · obtain ⟨w, hw⟩ := c5 (n - 617) (by rw [show L5.length = 60 from rfl]; omega)
      rw [show 617 + (n - 617) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h6 : n < 743
    · obtain ⟨w, hw⟩ := c6 (n - 677) (by rw [show L6.length = 66 from rfl]; omega)
      rw [show 677 + (n - 677) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h7 : n < 809
    · obtain ⟨w, hw⟩ := c7 (n - 743) (by rw [show L7.length = 66 from rfl]; omega)
      rw [show 743 + (n - 743) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h8 : n < 853
    · obtain ⟨w, hw⟩ := c8 (n - 809) (by rw [show L8.length = 44 from rfl]; omega)
      rw [show 809 + (n - 809) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h9 : n < 887
    · obtain ⟨w, hw⟩ := c9 (n - 853) (by rw [show L9.length = 34 from rfl]; omega)
      rw [show 853 + (n - 853) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h10 : n < 947
    · obtain ⟨w, hw⟩ := c10 (n - 887) (by rw [show L10.length = 60 from rfl]; omega)
      rw [show 887 + (n - 887) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h11 : n < 991
    · obtain ⟨w, hw⟩ := c11 (n - 947) (by rw [show L11.length = 44 from rfl]; omega)
      rw [show 947 + (n - 947) = n by omega] at hw
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := c12 (n - 991) (by rw [show L12.length = 10 from rfl]; omega)
      rw [show 991 + (n - 991) = n by omega] at hw
      exact ⟨w, hw⟩
  intro p hp h5 h1000
  obtain ⟨w, hw⟩ := key p (by omega)
  simp only [PP, decide_eq_true_eq] at hw
  rw [Nat.choose_eq_factorial_div_factorial (by omega)]
  exact hw (isP_of_prime hp) h5
