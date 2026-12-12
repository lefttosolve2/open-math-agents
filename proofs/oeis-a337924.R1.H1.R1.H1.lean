import OMAReductions.R_oeis_a337924_R1_H1_R1

-- Credit: @billylubanski
-- For the odd numbers from 7 through 1999 the tables store q, in order.
-- The checker uses trial division through the square root and verifies each
-- proposed triple. Only 59 and 151 are skipped. At 11 the second branch works.
namespace A337924Certificate

def trial (n d : ℕ) : ℕ → Bool
  | 0 => decide (n < d*d)
  | fuel+1 => if n < d*d then true else
      decide (n % d ≠ 0) && trial n (d+1) fuel

def passes (n : ℕ) : Bool := decide (2 ≤ n) && trial n 2 80

lemma trial_sound {n d fuel : ℕ} (h : trial n d fuel = true) :
    ∀ m : ℕ, d ≤ m → m*m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [trial, decide_eq_true_eq] at h
    intro m hm hsq
    have := Nat.mul_le_mul hm hm
    omega
  | succ fuel ih =>
    rw [trial] at h
    intro m hm hsq
    have hdd := (Nat.mul_le_mul hm hm).trans hsq
    rw [if_neg hdd.not_gt, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hm.eq_or_lt with rfl | hlt
    · exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 m hlt hsq

lemma passes_sound {n : ℕ} (h : passes n = true) : n.Prime := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hn
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hn
  rw [sq] at hs
  exact trial_sound h.2 _ hm.two_le hs (Nat.minFac_dvd n)

def valid (x q : ℕ) : Bool :=
  decide (x = 59) || decide (x = 151) ||
    (decide (2*q+2 ≤ x) && passes q && passes (x-2*q) &&
      (passes (x+2*(x-2*q)) || passes (x+2*q)))

def verify (x : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => valid x q && verify (x+2) qs

lemma covered {a : ℕ} {qs : List ℕ} (h : verify a qs = true)
    {x : ℕ} (ha : Odd a) (hx : Odd x) (hlo : a ≤ x) (hhi : x < a + 2*qs.length)
    (h59 : x ≠ 59) (h151 : x ≠ 151) :
    ∃ q : ℕ, 2*q+2 ≤ x ∧ q.Prime ∧ (x-2*q).Prime ∧
      ((x + 2*(x-2*q)).Prime ∨ (x + 2*q).Prime) := by
  induction qs generalizing a with
  | nil => simp at hhi; omega
  | cons q qs ih =>
    rw [verify, Bool.and_eq_true] at h
    by_cases he : a = x
    · subst a
      have hv := h.1
      simp only [valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        h59, h151, false_or] at hv
      exact ⟨q, hv.1.1.1, passes_sound hv.1.1.2, passes_sound hv.1.2,
        hv.2.imp passes_sound passes_sound⟩
    · simp only [List.length_cons] at hhi
      obtain ⟨b, hb⟩ := ha
      obtain ⟨c, hc⟩ := hx
      exact ih h.2 ⟨b+1, by omega⟩ (by omega) (by omega)

end A337924Certificate

open A337924Certificate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_oeis_a337924_R1_H1_R1.H1 := by
  intro x hx hlo hhi h59 h151
  by_cases h7 : x < 207
  · have hv : verify 7 [2, 2, 3, 3, 2, 2, 7, 5, 2, 3, 2, 5, 13, 2, 2, 3, 5, 5, 7, 2, 3, 19, 5, 3, 7, 2, 0, 19, 2, 3, 3, 5, 5, 3, 2, 2, 31, 5, 2, 7, 7, 11, 19, 2, 3, 7, 5, 41, 3, 2, 2, 19, 5, 2, 7, 5, 5, 31, 5, 11, 7, 11, 11, 3, 2, 47, 61, 5, 2, 3, 5, 41, 0, 2, 2, 3, 5, 5, 7, 7, 47, 19, 11, 3, 19, 2, 41, 79, 2, 2, 3, 5, 41, 67, 2, 17, 79, 5, 2, 3] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h7) h59 h151
  by_cases h207 : x < 407
  · have hv : verify 207 [5, 5, 19, 7, 11, 3, 11, 5, 13, 7, 2, 31, 19, 2, 3, 2, 29, 31, 5, 2, 37, 5, 5, 43, 2, 3, 31, 5, 3, 13, 2, 29, 61, 2, 3, 3, 19, 5, 7, 7, 2, 31, 5, 5, 7, 2, 11, 19, 5, 41, 37, 19, 41, 73, 2, 17, 19, 5, 23, 7, 5, 59, 79, 13, 2, 37, 29, 29, 3, 7, 5, 19, 19, 2, 31, 2, 11, 61, 2, 47, 37, 5, 11, 3, 11, 2, 31, 59, 5, 13, 2, 11, 19, 2, 3, 7, 5, 59, 3, 2] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h207) h59 h151
  by_cases h407 : x < 607
  · have hv : verify 407 [5, 31, 5, 2, 3, 43, 5, 19, 13, 3, 3, 5, 11, 37, 2, 2, 199, 5, 2, 7, 7, 5, 31, 2, 3, 13, 19, 131, 7, 11, 5, 61, 19, 3, 13, 5, 29, 19, 2, 3, 13, 5, 59, 3, 2, 3, 109, 5, 47, 7, 23, 11, 31, 2, 3, 7, 29, 29, 67, 2, 107, 19, 5, 5, 13, 7, 41, 31, 17, 2, 157, 29, 89, 37, 7, 47, 19, 19, 3, 31, 2, 11, 109, 2, 17, 37, 11, 5, 7, 7, 5, 61, 11, 3, 13, 2, 11, 61, 2, 17] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h407) h59 h151
  by_cases h607 : x < 807
  · have hv : verify 607 [3, 5, 101, 3, 11, 5, 31, 11, 2, 3, 5, 5, 199, 7, 11, 3, 11, 11, 13, 7, 2, 31, 5, 3, 19, 2, 29, 79, 5, 2, 3, 5, 5, 37, 7, 227, 31, 11, 5, 13, 2, 29, 19, 17, 17, 7, 11, 5, 97, 2, 17, 31, 5, 2, 19, 13, 5, 19, 2, 41, 13, 5, 149, 3, 13, 2, 19, 11, 2, 3, 2, 11, 241, 5, 11, 7, 29, 11, 3, 2, 3, 61, 5, 2, 7, 17, 11, 19, 7, 17, 7, 19, 59, 67, 11, 5, 61, 29, 3, 43] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h607) h59 h151
  by_cases h807 : x < 1007
  · have hv : verify 807 [23, 11, 19, 13, 2, 3, 5, 149, 7, 2, 2, 241, 5, 3, 7, 13, 89, 79, 2, 17, 37, 5, 41, 7, 13, 17, 109, 11, 17, 13, 2, 59, 181, 5, 59, 97, 11, 191, 43, 2, 17, 31, 19, 5, 7, 5, 239, 31, 13, 11, 43, 11, 29, 3, 2, 5, 31, 19, 23, 19, 23, 5, 61, 2, 3, 37, 5, 29, 7, 13, 3, 151, 5, 17, 7, 5, 11, 109, 13, 23, 43, 11, 59, 127, 2, 3, 19, 5, 23, 7, 2, 41, 19, 13, 59, 7, 11, 59, 3, 7] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h807) h59 h151
  by_cases h1007 : x < 1207
  · have hv : verify 1007 [5, 31, 29, 47, 3, 2, 5, 151, 2, 2, 3, 5, 11, 43, 2, 23, 79, 5, 2, 3, 7, 149, 61, 17, 3, 3, 5, 5, 103, 2, 23, 61, 11, 83, 67, 7, 5, 31, 7, 17, 13, 19, 11, 313, 17, 3, 19, 31, 3, 37, 2, 149, 31, 2, 11, 7, 5, 149, 3, 11, 2, 241, 11, 2, 19, 7, 11, 19, 17, 11, 163, 29, 59, 67, 2, 2, 109, 5, 5, 7, 2, 41, 31, 5, 2, 43, 31, 59, 103, 2, 3, 19, 5, 227, 7, 2, 41, 19, 5, 2] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h1007) h59 h151
  by_cases h1207 : x < 1407
  · have hv : verify 1207 [3, 11, 5, 97, 7, 2, 19, 29, 3, 37, 2, 29, 19, 2, 2, 43, 5, 101, 3, 7, 17, 31, 11, 107, 37, 13, 11, 79, 7, 17, 103, 5, 11, 163, 13, 23, 199, 11, 3, 3, 2, 5, 241, 2, 2, 3, 5, 89, 7, 2, 47, 109, 5, 3, 7, 5, 41, 109, 2, 2, 13, 5, 89, 13, 19, 17, 79, 19, 167, 31, 13, 11, 31, 13, 53, 37, 19, 29, 43, 19, 3, 109, 5, 23, 73, 2, 29, 31, 5, 47, 7, 31, 5, 13, 7, 47, 109, 41, 2, 19] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h1207) h59 h151
  by_cases h1407 : x < 1607
  · have hv : verify 1407 [13, 179, 19, 2, 17, 97, 5, 11, 7, 13, 2, 199, 11, 3, 13, 5, 5, 61, 2, 3, 73, 5, 179, 3, 2, 2, 139, 5, 83, 3, 7, 11, 19, 7, 137, 3, 59, 5, 193, 2, 3, 19, 19, 3, 7, 2, 59, 139, 7, 3, 7, 5, 191, 37, 13, 3, 19, 5, 137, 7, 2, 41, 19, 5, 2, 3, 29, 5, 157, 7, 197, 31, 29, 2, 37, 2, 5, 139, 2, 3, 7, 5, 41, 3, 2, 3, 151, 5, 47, 13, 17, 11, 79, 5, 107, 37, 59, 11, 3, 2] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h1407) h59 h151
  by_cases h1607 : x < 1807
  · have hv : verify 1607 [3, 19, 5, 2, 3, 2, 11, 19, 2, 23, 37, 59, 41, 7, 7, 47, 211, 11, 17, 37, 5, 11, 19, 23, 101, 43, 11, 191, 3, 19, 2, 79, 31, 2, 37, 5, 11, 31, 7, 11, 43, 11, 41, 37, 13, 17, 31, 41, 2, 19, 5, 5, 79, 23, 3, 283, 11, 11, 313, 2, 3, 61, 5, 5, 13, 2, 71, 109, 5, 2, 3, 41, 5, 3, 7, 137, 31, 31, 2, 73, 7, 71, 19, 7, 11, 97, 19, 29, 3, 13, 317, 109, 19, 107, 3, 7, 29, 109, 7, 2] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h1607) h59 h151
  by_cases h1807 : x < 2001
  · have hv : verify 1807 [37, 11, 5, 13, 2, 3, 109, 5, 167, 19, 2, 41, 139, 5, 17, 7, 19, 5, 67, 7, 23, 19, 31, 53, 67, 5, 41, 19, 37, 17, 3, 11, 41, 3, 2, 2, 139, 5, 2, 31, 5, 5, 199, 7, 3, 13, 11, 11, 13, 13, 3, 19, 11, 23, 7, 2, 29, 181, 5, 23, 97, 11, 89, 73, 17, 197, 19, 5, 137, 7, 7, 41, 109, 2, 2, 193, 5, 89, 7, 7, 53, 31, 11, 173, 31, 2, 59, 199, 2, 53, 37, 5, 29, 3, 11, 83, 139] = true := by decide +kernel
    exact covered hv (by norm_num) hx (by omega) (by simpa using h1807) h59 h151
  omega
