import OMAReductions.R_oeis_a069803_R1

/-!
# Step H1 of oeis-a069803.R1: no five-digit palindromic prime is followed by a palindromic prime

A five-digit palindrome is `10001 * a + 1010 * b + 100 * c`. For each of the 900 digit choices
the kernel checks: either the number has a divisor between 2 and 316, or the first prime `r`
after it (found by trial division, valid below 316 ^ 2) is below `10 ^ 5` and no five-digit
palindrome lies in `(p, r]`. The next prime `q` after `p` satisfies `q ≤ r`, so it is not a
palindrome.
-/

namespace OMA.A069803H1

open OMA.S_oeis_a069803

def pal5 (n : ℕ) : Bool := n % 10 == n / 10000 && n / 10 % 10 == n / 1000 % 10

def isPrimeB (r : ℕ) : Bool := (List.range' 2 315).all (fun d => r % d != 0)

def hasFac (p : ℕ) : Bool := (List.range' 2 315).any (fun d => p % d == 0)

def chk (p : ℕ) : Bool :=
  hasFac p ||
    (match (List.range' (p + 1) 400).find? isPrimeB with
      | some r => decide (r < 100000) && (List.range' (p + 1) (r - p)).all (fun q => !pal5 q)
      | none => false)

theorem all_ok : ∀ a < 10, ∀ b < 10, ∀ c < 10, 1 ≤ a →
    chk (10001 * a + 1010 * b + 100 * c) = true := by
  decide +kernel

theorem prime_of_B (r : ℕ) (h2 : 2 ≤ r) (hr : r < 100489) (hb : isPrimeB r = true) :
    r.Prime := by
  by_contra hn
  have hm := Nat.minFac_prime (show r ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < r by omega) hn
  have hdvd := Nat.minFac_dvd r
  have h2m := hm.two_le
  have hsq' : r.minFac * r.minFac ≤ r := by rw [← sq]; exact hsq
  have hm316 : r.minFac ≤ 316 := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul hc hc
    linarith
  unfold isPrimeB at hb
  rw [List.all_eq_true] at hb
  have := hb r.minFac (by simp [List.mem_range'_1]; omega)
  simp only [bne_iff_ne, ne_eq] at this
  exact this (Nat.mod_eq_zero_of_dvd hdvd)

theorem pal5_of (n : ℕ) (h1 : 10 ^ 4 ≤ n) (h2 : n < 10 ^ 5)
    (h : (Nat.digits 10 n).reverse = Nat.digits 10 n) : pal5 n = true := by
  norm_num at h1 h2
  have hd : Nat.digits 10 n =
      [n % 10, n / 10 % 10, n / 100 % 10, n / 1000 % 10, n / 10000 % 10] := by
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega)]
    simp only [Nat.div_div_eq_div_mul]
    have h0 : n / (10 * 10 * 10 * 10 * 10) = 0 := by omega
    rw [h0, Nat.digits_zero]
  rw [hd] at h
  simp at h
  unfold pal5
  simp only [Bool.and_eq_true, beq_iff_eq]
  omega

end OMA.A069803H1

open OMA.S_oeis_a069803 OMA.A069803H1 in
theorem OMA.solution : OMA.R_oeis_a069803_R1.H1 := by
  intro p q h1 h2 hp hpal hnext hqpal
  norm_num at h1 h2
  have hp5 := pal5_of p h1 h2 hpal
  unfold pal5 at hp5
  simp only [Bool.and_eq_true, beq_iff_eq] at hp5
  have e1 := Nat.div_add_mod p 10
  have e2 := Nat.div_add_mod (p / 10) 10
  have e3 := Nat.div_add_mod (p / 100) 10
  have e4 := Nat.div_add_mod (p / 1000) 10
  have f1 : p / 10 / 10 = p / 100 := by rw [Nat.div_div_eq_div_mul]
  have f2 : p / 100 / 10 = p / 1000 := by rw [Nat.div_div_eq_div_mul]
  have f3 : p / 1000 / 10 = p / 10000 := by rw [Nat.div_div_eq_div_mul]
  have f4 : p / 10000 < 10 := by omega
  rw [f1] at e2
  rw [f2] at e3
  rw [f3] at e4
  have hpe : p = 10001 * (p / 10000) + 1010 * (p / 1000 % 10) + 100 * (p / 100 % 10) := by omega
  have hok := all_ok (p / 10000) (by omega) (p / 1000 % 10) (by omega) (p / 100 % 10) (by omega)
    (by omega)
  rw [← hpe] at hok
  unfold chk at hok
  cases hf : hasFac p with
  | true =>
    unfold hasFac at hf
    rw [List.any_eq_true] at hf
    obtain ⟨d, hd, hpd⟩ := hf
    simp [List.mem_range'_1] at hd
    simp only [beq_iff_eq] at hpd
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hpd
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
  | false =>
    rw [hf, Bool.false_or] at hok
    cases hfind : (List.range' (p + 1) 400).find? isPrimeB with
    | none => rw [hfind] at hok; exact absurd hok (by simp)
    | some r =>
      rw [hfind] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hr5, hall⟩ := hok
      have hrB : isPrimeB r = true := List.find?_some hfind
      have hrmem := List.mem_of_find?_eq_some hfind
      simp [List.mem_range'_1] at hrmem
      have hrP : r.Prime := prime_of_B r (by omega) (by omega) hrB
      have hqr : q ≤ r := by
        by_contra hc
        exact hnext.2.2 r (by omega) (by omega) hrP
      have hpq := hnext.2.1
      rw [List.all_eq_true] at hall
      have hq := hall q (by simp [List.mem_range'_1]; omega)
      have hq5 := pal5_of q (by omega) (by omega) hqpal
      rw [hq5] at hq
      simp at hq
