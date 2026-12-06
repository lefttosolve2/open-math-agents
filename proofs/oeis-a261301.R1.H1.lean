import OMAReductions.R_oeis_a261301_R1

-- Step oeis-a261301.R1.H1: hypothesis H1 of reduction oeis-a261301.R1
-- Credit: @58trgrgy2s-oss
-- Walk a(1..3000) with gcd steps in the kernel; at each zero, trial division certifies n prime.


namespace OMA.P_oeis_a261301_R1_H1

open OMA.S_oeis_a261301

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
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

/-- Evaluates `x` to a numeral before passing it on (keeps kernel terms shallow). -/
def force (x : ℕ) (g : ℕ → Bool) : Bool :=
  match x with
  | 0 => g 0
  | n + 1 => g (n + 1)

theorem force_eq (x : ℕ) (g : ℕ → Bool) : force x g = g x := by
  cases x <;> rfl

def f (v n : ℕ) : ℕ := Int.natAbs ((v : ℤ) - (Nat.gcd v n : ℤ))

theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = f (a n) n := by
  rw [a, if_neg (by omega)]; rfl

/-- walk `c` steps from index `n` carrying `v = a n`; whenever `v = 0`, check `n` is prime. -/
def walk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, v => (v != 0 || ptest n) &&
      force (f v n) (fun v' => force (n + 1) (fun n' => walk c n' v'))

theorem walk_sound : ∀ c n v, walk c n v = true → 1 ≤ n → v = a n →
    ∀ j, n ≤ j → j < n + c → a j = 0 → j.Prime := by
  intro c
  induction c with
  | zero => intro n v _ _ _ j h1 h2; omega
  | succ c ih =>
    intro n v h hn hv j h1 h2 hj
    simp only [walk, force_eq, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h0 | hp
      · exact absurd (hv ▸ hj) h0
      · exact ptest_sound _ hp
    · exact ih (n + 1) _ h.2 (by omega) (by rw [a_succ n hn, hv]) j hlt (by omega) hj

theorem walk_ok : walk 3000 1 1 = true := by decide +kernel

end OMA.P_oeis_a261301_R1_H1

theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := by
  intro n h1 h2 h0
  exact OMA.P_oeis_a261301_R1_H1.walk_sound 3000 1 1 OMA.P_oeis_a261301_R1_H1.walk_ok le_rfl rfl
    n h1 (by omega) h0
