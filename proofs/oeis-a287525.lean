import OMAStatements.S_oeis_a287525
import Mathlib

open OMA.S_oeis_a287525

namespace OMA.P

/-- Six blocks on which the rewriting acts as a morphism. -/
def blk : ℕ → List Bool
  | 0 => [false, false]
  | 1 => [true, false, false, false]
  | 2 => [true, true, false, false, false]
  | 3 => [true, false, false, true, true, false, false, false]
  | 4 => [true, false, true, false, false, true, true, false, false, false]
  | _ => [true, false, false, true, false, true, false, false, true, true, false, false, false]

/-- The morphism on block indices. -/
def sig : ℕ → List ℕ
  | 0 => [1]
  | 1 => [0, 2]
  | 2 => [3]
  | 3 => [0, 4]
  | 4 => [0, 5]
  | _ => [0, 1, 5]

def interp : List ℕ → List Bool
  | [] => []
  | t :: l => blk t ++ interp l

def sigL : List ℕ → List ℕ
  | [] => []
  | t :: l => sig t ++ sigL l

def tot (ω : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | t :: l => ω t + tot ω l

def W : ℕ → ℕ → ℤ
  | 0, t => ((blk t).length : ℤ)
  | k + 1, t => tot (W k) (sig t)

def S : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => sigL (S n)

lemma key (t : ℕ) (w : List Bool) :
    OMA.S_oeis_a287525.rewrite (blk t ++ w) = interp (sig t) ++ OMA.S_oeis_a287525.rewrite w := by
  rcases t with _ | _ | _ | _ | _ | t <;>
    first
      | rfl
      | simp [blk, sig, interp, OMA.S_oeis_a287525.rewrite]

lemma interp_append (u v : List ℕ) : interp (u ++ v) = interp u ++ interp v := by
  induction u with
  | nil => rfl
  | cons t l ih => simp [interp, ih]

lemma rw_interp (l : List ℕ) : OMA.S_oeis_a287525.rewrite (interp l) = interp (sigL l) := by
  induction l with
  | nil => simp [interp, sigL, OMA.S_oeis_a287525.rewrite]
  | cons t l ih =>
    show OMA.S_oeis_a287525.rewrite (blk t ++ interp l) = interp (sig t ++ sigL l)
    rw [key, ih, interp_append]

lemma word_eq (n : ℕ) : word n = interp (S n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show OMA.S_oeis_a287525.rewrite (word k) = interp (sigL (S k))
    rw [ih, rw_interp]

lemma tot_append (ω : ℕ → ℤ) (u v : List ℕ) : tot ω (u ++ v) = tot ω u + tot ω v := by
  induction u with
  | nil => simp [tot]
  | cons t l ih => simp [tot, ih, add_assoc]

lemma tot_sigL (k : ℕ) (l : List ℕ) : tot (W k) (sigL l) = tot (W (k + 1)) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    show tot (W k) (sig t ++ sigL l) = tot (W k) (sig t) + tot (W (k + 1)) l
    rw [tot_append, ih]

lemma len_interp (l : List ℕ) : ((interp l).length : ℤ) = tot (W 0) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    show (((blk t ++ interp l).length : ℕ) : ℤ) = ((blk t).length : ℤ) + tot (W 0) l
    rw [List.length_append, Nat.cast_add, ih]

lemma tot_S (n : ℕ) : ∀ k : ℕ, tot (W k) (S n) = W (k + n) 0 := by
  induction n with
  | zero => intro k; simp [S, tot]
  | succ m ih =>
    intro k
    show tot (W k) (sigL (S m)) = W (k + (m + 1)) 0
    rw [tot_sigL, ih, show k + 1 + m = k + (m + 1) by ring]

lemma e0 (n : ℕ) : W (n + 1) 0 = W n 1 := by simp [W, sig, tot]
lemma e1 (n : ℕ) : W (n + 1) 1 = W n 0 + W n 2 := by simp [W, sig, tot]
lemma e2 (n : ℕ) : W (n + 1) 2 = W n 3 := by simp [W, sig, tot]
lemma e3 (n : ℕ) : W (n + 1) 3 = W n 0 + W n 4 := by simp [W, sig, tot]
lemma e4 (n : ℕ) : W (n + 1) 4 = W n 0 + W n 5 := by simp [W, sig, tot]
lemma e5 (n : ℕ) : W (n + 1) 5 = W n 0 + W n 1 + W n 5 := by simp [W, sig, tot, add_assoc]

lemma inv (n : ℕ) : W n 0 = reference n ∧ W n 1 = reference (n + 1) ∧
    W n 2 = reference (n + 2) - reference n ∧
    W n 3 = reference (n + 3) - reference (n + 1) ∧
    W n 4 = reference (n + 4) - reference (n + 2) - reference n ∧
    W n 5 = reference (n + 5) - reference (n + 3) - reference (n + 1) - reference n := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    have hr : reference (n + 6) = reference (n + 5) + reference (n + 4) - reference (n + 3)
        + reference (n + 2) + reference (n + 1) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show W (n + 1) 0 = reference (n + 1)
      rw [e0]; exact h1
    · show W (n + 1) 1 = reference (n + 2)
      rw [e1]; linarith
    · show W (n + 1) 2 = reference (n + 3) - reference (n + 1)
      rw [e2]; exact h3
    · show W (n + 1) 3 = reference (n + 4) - reference (n + 2)
      rw [e3]; linarith
    · show W (n + 1) 4 = reference (n + 5) - reference (n + 3) - reference (n + 1)
      rw [e4]; linarith
    · show W (n + 1) 5 = reference (n + 6) - reference (n + 4) - reference (n + 2) - reference (n + 1)
      rw [e5, hr]; linarith

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a287525.main := by
  intro n
  have h1 : ((word n).length : ℤ) = W n 0 := by
    rw [word_eq, len_interp]
    have h := tot_S n 0
    rw [zero_add] at h
    exact h
  rw [h1]
  exact (inv n).1
