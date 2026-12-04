import OMAReductions.R_mse_5150791_R1

-- Step mse-5150791.R1.H1: hypothesis H1 of reduction mse-5150791.R1
-- Credit: @xyzzyy
-- H1 := ∀ P : ℕ, P.Prime → 5 ≤ P → P ≤ 23000 → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1
-- Method: a Boolean trial-division test, proved sound and complete for primality, and a kernel
-- check that every prime P in the range has a witness pair (a, b) from a fixed list of 32 pairs
-- with c = P + 1 - a * b prime.

namespace OMA.MSE5150791H1

/-- `noDiv n k d`: no `m` with `d ≤ m < d + k` and `m * m ≤ n` divides `n`. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else (n % d != 0) && noDiv n k (d + 1)

/-- Trial-division primality test. -/
def primeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

theorem noDiv_true (n : ℕ) : ∀ k d, noDiv n k d = true →
    ∀ m, d ≤ m → m < d + k → m * m ≤ n → ¬ m ∣ n := by
  intro k
  induction k with
  | zero => intro d _ m h1 h2 _; omega
  | succ k ih =>
    intro d h m h1 h2 h3 hdvd
    simp only [noDiv] at h
    by_cases hlt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt'
      · subst heq
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m (by omega) (by omega) h3 hdvd

theorem noDiv_false (n : ℕ) : ∀ k d, noDiv n k d = false →
    ∃ m, d ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
  intro k
  induction k with
  | zero => intro d h; simp [noDiv] at h
  | succ k ih =>
    intro d h
    simp only [noDiv] at h
    by_cases hlt : n < d * d
    · rw [if_pos hlt] at h; exact absurd h (by simp)
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
      rcases h with h | h
      · exact ⟨d, le_refl d, by omega, Nat.dvd_of_mod_eq_zero h⟩
      · obtain ⟨m, hm1, hm2, hm3⟩ := ih (d + 1) h
        exact ⟨m, by omega, hm2, hm3⟩

theorem primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm2 hms => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
  have hmn : m < 2 + n := by
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  exact noDiv_true n n 2 h.2 m hm2 hmn hmm

theorem primeB_complete {n : ℕ} (hp : n.Prime) : primeB n = true := by
  unfold primeB
  have h2 : 2 ≤ n := hp.two_le
  cases hnd : noDiv n n 2 with
  | true => simp [h2]
  | false =>
    exfalso
    obtain ⟨m, hm1, hm2, hm3⟩ := noDiv_false n n 2 hnd
    have hmn : m < n := by
      have : m * 2 ≤ m * m := Nat.mul_le_mul_left m hm1
      omega
    rcases hp.eq_one_or_self_of_dvd m hm3 with h | h <;> omega

/-- Search a witness pair `(a, b)` with `c = P + 1 - a * b` prime. -/
def findW (P : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: l =>
      (primeB a && primeB b && decide (a * b ≤ P) && primeB (P + 1 - a * b)) || findW P l

theorem findW_sound (P : ℕ) : ∀ l, findW P l = true →
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  intro l
  induction l with
  | nil => intro h; simp [findW] at h
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    intro h
    simp only [findW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨ha, hb⟩, hab⟩, hc⟩ | h
    · exact ⟨a, b, P + 1 - a * b, primeB_sound ha, primeB_sound hb, primeB_sound hc, by omega⟩
    · exact ih h

/-- The witness pairs, most useful first. -/
def pairs : List (ℕ × ℕ) :=
  [(5, 5), (3, 3), (3, 5), (5, 7), (3, 7), (7, 7), (5, 11), (7, 11), (3, 11), (5, 13), (3, 13),
   (7, 13), (11, 11), (5, 17), (3, 17), (11, 13), (7, 17), (3, 19), (5, 19), (13, 13), (7, 19),
   (5, 23), (3, 23), (11, 17), (3, 31), (7, 23), (13, 19), (2, 2), (2, 3), (5, 31), (17, 17),
   (11, 23)]

/-- `P` is fine: below 5, not prime, or with a witness. -/
def okP (P : ℕ) : Bool := decide (P < 5) || !primeB P || findW P pairs

/-- `checkAll n`: every `P < n` is fine. -/
def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => okP k && checkAll k

theorem checkAll_spec : ∀ n, checkAll n = true → ∀ P, P < n → okP P = true := by
  intro n
  induction n with
  | zero => intro _ P hP; omega
  | succ k ih =>
    intro h P hP
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
    · exact ih h.2 P hP
    · subst hP; exact h.1

theorem checkAll_23001 : checkAll 23001 = true := by decide +kernel

end OMA.MSE5150791H1

open OMA.MSE5150791H1 in
theorem OMA.solution : OMA.R_mse_5150791_R1.H1 := by
  intro P hP h5 hle
  have hok := checkAll_spec 23001 checkAll_23001 P (by omega)
  simp only [okP, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  rcases hok with (h | h) | h
  · omega
  · rw [primeB_complete hP] at h; exact absurd h (by simp)
  · exact findW_sound P pairs h
