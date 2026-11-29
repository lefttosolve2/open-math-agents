import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1

-- Step OeisA234642.conjecture.R2.H1.R1.H1: hypothesis H1 of reduction OeisA234642.conjecture.R2.H1.R1
-- Credit: @macneil78
-- H1 := ∀ t : ℕ, 8 ≤ t → ¬ t.Prime → t ≤ 2000 →     ∃ p q : ℕ, 5 ≤ p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2*t
-- Proof: a finite check evaluated by the kernel (decide +kernel), with a trial-division
-- primality test proved sound against Nat.prime_def_le_sqrt.

namespace OMA.A234642H1

/-- Trial division with fuel: `true` only if no `d' ≥ d` with `d' * d' ≤ n` divides `n`.
Running out of fuel answers `false`, so the test is always sound. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else trial n fuel (d + 1)

def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && trial n 64 2

theorem trial_sound (n : ℕ) : ∀ fuel d, trial n fuel d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → ∀ m, 2 ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trial] at h
  | succ k ih =>
    intro d h hlt m hm hmm hdvd
    by_cases h1 : n < d * d
    · have hmd : m < d := by
        by_contra hc
        have hc' : d ≤ m := not_lt.mp hc
        have h3 : d * d ≤ m * m := Nat.mul_le_mul hc' hc'
        exact absurd (lt_of_lt_of_le h1 h3) (not_lt.mpr hmm)
      exact hlt m hm hmd hdvd
    · by_cases h2 : n % d = 0
      · simp [trial, h1, h2] at h
      · have h' : trial n k (d + 1) = true := by simpa [trial, h1, h2] using h
        refine ih (d + 1) h' ?_ m hm hmm hdvd
        intro m' hm' hm'lt hdvd'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm'lt with hlt' | heq
        · exact hlt m' hm' hlt' hdvd'
        · subst heq
          exact h2 (Nat.mod_eq_zero_of_dvd hdvd')

theorem isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hle hdvd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hle
  exact trial_sound n 64 2 ht (fun m' hm' hlt => absurd hlt (by omega)) m hm hmm hdvd

/-- Search with fuel for a `p` such that `p` and `2 * t - p` both pass the test. -/
def findP (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, p => if isPrimeB p && isPrimeB (2 * t - p) then p else findP t fuel (p + 1)

def okAt (t : ℕ) : Bool :=
  isPrimeB t || (decide (5 ≤ findP t 300 5) && decide (findP t 300 5 ≤ t) &&
    isPrimeB (findP t 300 5) && isPrimeB (2 * t - findP t 300 5))

def allOk : ℕ → ℕ → Bool
  | _, 0 => true
  | t, k + 1 => okAt t && allOk (t + 1) k

theorem allOk_sound : ∀ k t, allOk t k = true → ∀ s, t ≤ s → s < t + k → okAt s = true := by
  intro k
  induction k with
  | zero => intro t _ s h1 h2; omega
  | succ k ih =>
    intro t h s h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · subst heq
      exact h.1
    · exact ih (t + 1) h.2 s hlt (by omega)

theorem allOk_range : allOk 8 1993 = true := by decide +kernel

end OMA.A234642H1

open OMA.A234642H1 in
theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R1.H1 := by
  unfold OMA.R_OeisA234642_conjecture_R2_H1_R1.H1
  intro t h8 hnp h2000
  have hok : okAt t = true := allOk_sound 1993 8 allOk_range t h8 (by omega)
  simp only [okAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with hp | ⟨⟨⟨h5, hle⟩, hpP⟩, hqP⟩
  · exact absurd (isPrimeB_sound t hp) hnp
  · exact ⟨findP t 300 5, 2 * t - findP t 300 5, h5, by omega, isPrimeB_sound _ hpP,
      isPrimeB_sound _ hqP, by omega⟩
