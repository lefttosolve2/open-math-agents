import OMAReductions.R_oeis_a189024_R1

-- Step oeis-a189024.R1.H1: hypothesis H1 of reduction oeis-a189024.R1
-- Credit: @58trgrgy2s-oss
-- Kernel-checked search for each 126 < n <= 5000: j with j^2 < n and n - j prime (trial division); then n - sqrt n < n - j since j < sqrt n.

namespace OMA.P_oeis_a189024_R1_H1
/-- Trial division: no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- `allB f c n` checks `f (n + i)` for all `i < c`. -/
def allB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => f n && allB f c (n + 1)

theorem allB_spec (f : ℕ → Bool) : ∀ (c n : ℕ), allB f c n = true → ∀ i < c, f (n + i) = true := by
  intro c
  induction c with
  | zero => intro n _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [allB, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem allB_range (f : ℕ → Bool) (a b : ℕ) (h : allB f (b + 1 - a) a = true) :
    ∀ m, a ≤ m → m ≤ b → f m = true := by
  intro m h1 h2
  have := allB_spec f _ a h (m - a) (by omega)
  rwa [show a + (m - a) = m by omega] at this

/-- `anyB f c n`: some `f (n + i)` with `i < c` holds. -/
def anyB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | c + 1, n => f n || anyB f c (n + 1)

theorem anyB_spec (f : ℕ → Bool) : ∀ (c n : ℕ), anyB f c n = true → ∃ i, n ≤ i ∧ i < n + c ∧ f i = true := by
  intro c
  induction c with
  | zero => intro n h; simp [anyB] at h
  | succ c ih =>
    intro n h
    simp only [anyB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, le_refl _, by omega, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih (n + 1) h
      exact ⟨i, by omega, by omega, h3⟩

/-- some `j < n` with `j * j < n` and `n - j` prime -/
def chk (n : ℕ) : Bool := anyB (fun j => decide (j * j < n) && ptest (n - j)) n 0

theorem chk_all : allB chk (5000 + 1 - 127) 127 = true := by decide +kernel

theorem real_ok (n j : ℕ) (hj : j * j < n) (hjn : j ≤ n) :
    (n : ℝ) - Real.sqrt (n : ℝ) < ((n - j : ℕ) : ℝ) := by
  have hlt : (j : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast (by nlinarith : j ^ 2 < n)
  push_cast [hjn]
  linarith

end OMA.P_oeis_a189024_R1_H1

open OMA.P_oeis_a189024_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a189024_R1.H1 := by
  intro n h1 h2
  have hc := allB_range chk 127 5000 chk_all n (by omega) h2
  obtain ⟨j, -, hj, h⟩ := anyB_spec _ _ _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨n - j, ptest_sound _ h.2, real_ok n j h.1 (by omega), by omega⟩
