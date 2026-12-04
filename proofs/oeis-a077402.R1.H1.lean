import OMAReductions.R_oeis_a077402_R1
import Mathlib

open OMA.S_oeis_a077402

namespace A077402H1

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 3) :: digs f (n / 3)

theorem digs_eq : ∀ (f n : ℕ), n < 3 ^ f → digs f n = Nat.digits 3 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have h0 : n = 0 := by
      rw [pow_zero] at hn
      omega
    subst h0
    simp [digs]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [digs]
    · have hpow : 3 ^ (f + 1) = 3 * 3 ^ f := pow_succ' 3 f
      have hn' : n < 3 * 3 ^ f := by
        rw [hpow] at hn
        exact hn
      have hlt : n / 3 < 3 ^ f := Nat.div_lt_of_lt_mul hn'
      show (if n = 0 then [] else (n % 3) :: digs f (n / 3)) = Nat.digits 3 n
      rw [if_neg h0, ih _ hlt]
      exact (Nat.digits_def' (by norm_num : 1 < 3) (Nat.pos_of_ne_zero h0)).symm

def ofD : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 3 * ofD l

theorem ofD_eq : ∀ l : List ℕ, Nat.ofDigits 3 l = ofD l := by
  intro l
  induction l with
  | nil => simp [ofD]
  | cons d l ih => simp [ofD, Nat.ofDigits_cons, ih]

def step (n : ℕ) : ℕ := n + ofD (digs 64 n).reverse

def ok (n : ℕ) : Bool :=
  decide (n < 3 ^ 64 ∧ (digs 64 n).reverse ≠ digs 64 n)

def chk : ℕ → ℕ → Bool
  | 0, n => ok n
  | k + 1, n => ok n && chk k (step n)

theorem step_eq (n : ℕ) (h : n < 3 ^ 64) : revAdd3 n = step n := by
  unfold revAdd3 step
  rw [ofD_eq, digs_eq 64 n h]

theorem ok_sound (n : ℕ) (h : ok n = true) : n < 3 ^ 64 ∧ ¬ isPalBase3 n := by
  have h' : n < 3 ^ 64 ∧ (digs 64 n).reverse ≠ digs 64 n := of_decide_eq_true h
  refine ⟨h'.1, ?_⟩
  unfold isPalBase3
  rw [← digs_eq 64 n h'.1]
  exact h'.2

theorem chk_sound : ∀ (k n : ℕ), chk k n = true →
    ∀ j, j ≤ k → ¬ isPalBase3 (Nat.iterate revAdd3 j n) := by
  intro k
  induction k with
  | zero =>
    intro n h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h' : ok n = true := h
    show ¬ isPalBase3 n
    exact (ok_sound n h').2
  | succ k ih =>
    intro n h j hj
    have h' : (ok n && chk k (step n)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨h1, h2⟩ := h'
    cases j with
    | zero =>
      show ¬ isPalBase3 n
      exact (ok_sound n h1).2
    | succ j =>
      have hs : Nat.iterate revAdd3 (j + 1) n = Nat.iterate revAdd3 j (step n) := by
        show Nat.iterate revAdd3 j (revAdd3 n) = Nat.iterate revAdd3 j (step n)
        rw [step_eq n (ok_sound n h1).1]
      rw [hs]
      exact ih (step n) h2 j (by omega)

theorem chk_50 : chk 50 103 = true := by decide +kernel

end A077402H1

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  intro k hk
  exact A077402H1.chk_sound 50 103 A077402H1.chk_50 k hk

