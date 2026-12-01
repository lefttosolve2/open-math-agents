import OMAReductions.R_oeis_a059965_R1
import Mathlib

/-!
# Proof of `oeis-a059965.R1.H1`

A table gives, for each 5 < n <= 250, primes p, q with n - p - q prime; the table is checked by the
kernel with a structural trial-division test proved equivalent to `Nat.Prime`.
-/

namespace A059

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


def W : List ℕ := [0, 0, 0, 0, 0, 0, 2002, 2002, 2003, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 3005, 2007, 3007, 2019, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 3003, 2005, 3005, 2007, 3007, 2013, 3013, 2011, 3011, 2013, 3013, 2019, 2002, 2003, 3003, 2005, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007, 3007, 2011, 3011, 2011, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007, 3007, 2011, 3011, 2011, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007, 3007, 2011, 3011, 2011, 3011, 2013, 2002, 2003, 3003, 2005, 3005, 2007, 3007, 2023, 3023, 2011, 3011, 2013, 2002, 2003, 3003, 2005, 2002, 2003, 2002, 2003, 3003, 2005, 2002, 2003, 3003, 2005, 3005, 2007, 2002, 2003, 2002, 2003, 3003, 2005, 3005, 2007]

def ok (n : ℕ) : Bool :=
  ptest (W.getD n 0 / 1000) && ptest (W.getD n 0 % 1000) &&
    decide (W.getD n 0 / 1000 + W.getD n 0 % 1000 ≤ n) &&
    ptest (n - W.getD n 0 / 1000 - W.getD n 0 % 1000)

lemma all_ok : (List.range 251).all (fun n => decide (n ≤ 5) || ok n) = true := by decide +kernel

end A059

theorem OMA.solution : OMA.R_oeis_a059965_R1.H1 := by
  intro n hn h5
  have h := List.all_eq_true.mp A059.all_ok n (List.mem_range.mpr (by omega))
  have h5' : decide (n ≤ 5) = false := by simp; omega
  simp only [h5', Bool.false_or, A059.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hle⟩, h3⟩ := h
  exact ⟨_, _, _, (A059.ptest_iff _).mp h1, (A059.ptest_iff _).mp h2, (A059.ptest_iff _).mp h3,
    by omega⟩
