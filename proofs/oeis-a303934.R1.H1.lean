import OMAReductions.R_oeis_a303934_R1

-- Step oeis-a303934.R1.H1: hypothesis H1 of reduction oeis-a303934.R1
-- Credit: @58trgrgy2s-oss
-- Kernel-checked search for each 1 < n <= 300: k <= 5, m <= 3 with 2^k + 5^m squarefree (no d^2 divisor, d <= sqrt) and 2n - 2^k - 5^m prime (trial division).

namespace OMA.P_oeis_a303934_R1_H1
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

/-- no `d ∈ [2, √x]` has `d * d ∣ x` -/
def sfB (x : ℕ) : Bool := allB (fun d => decide (x < d * d) || x % (d * d) != 0) x 2

theorem sfB_sound (x : ℕ) (hx : 0 < x) (h : sfB x = true) : Squarefree x := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hpp : p * p ≤ x := Nat.le_of_dvd hx hdvd
  have hpx : p ≤ x := le_trans (Nat.le_mul_self p) hpp
  have := allB_spec _ x 2 h (p - 2) (by have := hp.two_le; omega)
  rw [show 2 + (p - 2) = p by have := hp.two_le; omega] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

def ok (n k m : ℕ) : Bool :=
  decide (2 ^ k + 5 ^ m < 2 * n) && sfB (2 ^ k + 5 ^ m) && ptest (2 * n - (2 ^ k + 5 ^ m))

def chk (n : ℕ) : Bool := anyB (fun k => anyB (fun m => ok n k m) 4 0) 6 0

theorem chk_all : allB chk (300 + 1 - 2) 2 = true := by decide +kernel

end OMA.P_oeis_a303934_R1_H1

open OMA.P_oeis_a303934_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := by
  intro n h300 h1
  have hc := allB_range chk 2 300 chk_all n (by omega) h300
  obtain ⟨k, -, -, h⟩ := anyB_spec _ _ _ hc
  obtain ⟨m, -, -, h⟩ := anyB_spec _ _ _ h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨_, k, m, ptest_sound _ h3, sfB_sound _ (by positivity) h2, by omega⟩
