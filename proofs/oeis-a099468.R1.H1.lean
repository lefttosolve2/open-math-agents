import OMAReductions.R_oeis_a099468_R1
import Mathlib

/-! Finite half: for every odd `n ≤ 400` outside the listed terms a search finds `k` with
`m n k = n + 2k(k-1) < 2n` prime (checked by `decide +kernel` with a trial-division test proved
equal to `Nat.Prime`), so such `n` is not `Good`. -/

namespace A099468R1H1

open OMA.S_oeis_a099468

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def srch (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | k, f + 1 => (decide (m n k < 2 * n) && ptest (m n k)) || srch n (k + 1) f

theorem srch_sound (n : ℕ) : ∀ f k, srch n k f = true → ¬ Good n := by
  intro f
  induction f with
  | zero => intro k h; simp [srch] at h
  | succ f ih =>
    intro k h
    simp only [srch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · intro hg; exact hg k h1 ((ptest_iff _).mp h2)
    · exact ih (k + 1) h

def ok (n : ℕ) : Bool := decide (n % 2 = 0) || decide (n ∈ terms) || srch n 0 n

set_option maxHeartbeats 0 in
theorem hall : (List.range 401).all ok = true := by decide +kernel

end A099468R1H1

open A099468R1H1 in
theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n hn hodd hg
  have h := List.all_eq_true.mp hall n (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · obtain ⟨t, ht⟩ := hodd; omega
  · exact h
  · exact absurd hg (srch_sound n n 0 h)
