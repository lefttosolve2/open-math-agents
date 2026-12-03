import OMAReductions.R_oeis_a329931_R2
import Mathlib

/-!
# oeis-a329931.R2.H2: the cases 4 <= n < 14

prevprime(n^3) is identified for each n with a trial-division test proved equal to Nat.Prime;
the reduction lemma rev_lt settles all cases except n = 5 and n = 13, where the base-n digits
are computed directly.
-/

namespace A329931F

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

lemma noP (a len : ℕ) (h : ∀ i, i < len → ptest (a + i) = false) :
    ∀ q, a ≤ q → q < a + len → ¬ q.Prime := by
  intro q h1 h2 hq
  have := h (q - a) (by omega)
  rw [show a + (q - a) = q by omega, (ptest_iff q).mpr hq] at this
  exact absurd this (by decide)

lemma Peq (n p : ℕ) (h1 : p ≤ n ^ 3 - 1) (hp : ptest p = true)
    (h2 : ∀ i, i < n ^ 3 - 1 - p → ptest (p + 1 + i) = false) : OMA.S_oeis_a329931.P n = p := by
  unfold OMA.S_oeis_a329931.P
  rw [Nat.findGreatest_eq_iff]
  refine ⟨h1, fun _ => (ptest_iff p).mp hp, fun q hq hq2 => noP (p + 1) (n ^ 3 - 1 - p) h2 q hq (by omega)⟩

end A329931F

open A329931F in
theorem OMA.solution : OMA.R_oeis_a329931_R2.H2 := by
  intro n h4 h14
  unfold OMA.S_oeis_a329931.a
  interval_cases n
  · rw [Peq 4 61 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 4 61 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 5 113 (by norm_num) (by decide +kernel) (by decide +kernel)]
    norm_num [Nat.digits_def', Nat.ofDigits]
  · rw [Peq 6 211 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 6 211 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 7 337 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 7 337 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 8 509 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 8 509 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 9 727 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 9 727 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 10 997 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 10 997 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 11 1327 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 11 1327 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 12 1723 (by norm_num) (by decide +kernel) (by decide +kernel)]
    exact OMA.R_oeis_a329931_R2.rev_lt 12 1723 (by norm_num) (by norm_num) (by norm_num)
  · rw [Peq 13 2179 (by norm_num) (by decide +kernel) (by decide +kernel)]
    norm_num [Nat.digits_def', Nat.ofDigits]
