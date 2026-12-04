import OMAReductions.R_oeis_a228428_R1
import Mathlib

-- Step oeis-a228428.R1.H1: for 1 < n <= 300 the kernel finds 0 < x < n with p_99(x) + p_100(n-x) prime. Checked in 22 kernel chunks.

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

namespace OMAHelp_ck

open OMAHelp_np

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck1 : ∀ i < 69, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (0 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck2 : ∀ i < 25, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (69 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck3 : ∀ i < 25, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (94 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck4 : ∀ i < 17, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (119 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck5 : ∀ i < 15, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (136 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck6 : ∀ i < 11, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (151 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck7 : ∀ i < 14, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (162 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck8 : ∀ i < 11, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (176 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck9 : ∀ i < 9, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (187 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck10 : ∀ i < 9, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (196 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck11 : ∀ i < 11, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (205 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck12 : ∀ i < 9, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (216 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck13 : ∀ i < 10, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (225 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck14 : ∀ i < 8, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (235 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck15 : ∀ i < 7, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (243 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck16 : ∀ i < 9, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (250 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck17 : ∀ i < 8, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (259 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck18 : ∀ i < 8, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (267 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck19 : ∀ i < 9, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (275 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck20 : ∀ i < 8, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (284 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck21 : ∀ i < 7, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (292 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck22 : ∀ i < 2, ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) (299 + i) := by decide +kernel

end OMAHelp_ck

open OMAHelp_np in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a228428_R1.H1 := by
  have r0 : ∀ n < 0, (fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 0 69 r0 OMAHelp_ck.ck1
  have r2 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 69 25 r1 OMAHelp_ck.ck2
  have r3 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 94 25 r2 OMAHelp_ck.ck3
  have r4 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 119 17 r3 OMAHelp_ck.ck4
  have r5 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 136 15 r4 OMAHelp_ck.ck5
  have r6 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 151 11 r5 OMAHelp_ck.ck6
  have r7 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 162 14 r6 OMAHelp_ck.ck7
  have r8 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 176 11 r7 OMAHelp_ck.ck8
  have r9 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 187 9 r8 OMAHelp_ck.ck9
  have r10 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 196 9 r9 OMAHelp_ck.ck10
  have r11 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 205 11 r10 OMAHelp_ck.ck11
  have r12 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 216 9 r11 OMAHelp_ck.ck12
  have r13 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 225 10 r12 OMAHelp_ck.ck13
  have r14 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 235 8 r13 OMAHelp_ck.ck14
  have r15 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 243 7 r14 OMAHelp_ck.ck15
  have r16 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 250 9 r15 OMAHelp_ck.ck16
  have r17 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 259 8 r16 OMAHelp_ck.ck17
  have r18 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 267 8 r17 OMAHelp_ck.ck18
  have r19 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 275 9 r18 OMAHelp_ck.ck19
  have r20 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 284 8 r19 OMAHelp_ck.ck20
  have r21 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 292 7 r20 OMAHelp_ck.ck21
  have r22 := ext_range ((fun n => 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true)) 299 2 r21 OMAHelp_ck.ck22
  have key : ∀ n < 301, 1 < n → ∃ x < n, 0 < x ∧ isP (OMA.S_oeis_a228428.polygonal 99 x + OMA.S_oeis_a228428.polygonal 100 (n - x)) = true := fun n hn => r22 n (by omega)
  intro n hn h1
  obtain ⟨x, hx, a, b⟩ := key n (by omega) h1
  exact ⟨x, n - x, a, by omega, by omega, prime_of_isP b⟩
