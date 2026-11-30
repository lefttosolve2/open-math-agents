import OMAStatements.S_oeis_a288478
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a288478

def p : ℕ → List ℕ | 0 => [0,1] | 1 => [0,2] | _ => [0,2,1,0]
def q : ℕ → List Bool | 0 => [true] | 1 => [true,false] | _ => [true,false,false]
def g := List.flatMap p
def c (l : List ℕ) := (l.flatMap q).length

theorem K (l : List ℕ) : rewriteWord (l.flatMap q) = (g l).flatMap q ∧ rewriteWord (false :: l.flatMap q) = false :: (g l).flatMap q := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons k l ih => rcases k with _|_|k <;> simp_all [g, p, q, rewriteWord]

theorem W (n : ℕ) : word (n+1) = false :: (g^[n] [1,0]).flatMap q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, Function.iterate_succ_apply', ← word, ih, (K _).2, Function.iterate_succ_apply']

theorem L (l : List ℕ) : c (g (g (g l))) + c (g l) + c l = 3 * c (g (g l)) := by
  induction l with
  | nil => rfl
  | cons k l ih => rcases k with _|_|k <;> simp_all [c, g, p, q] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288478.main := by
  have h (n) : ((word (n+1)).length : ℤ) = a (n+1) ∧ ((word (n+2)).length : ℤ) = a (n+2) ∧ ((word (n+3)).length : ℤ) = a (n+3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have := L (g^[n] [1,0])
      rw [W, W, W] at ih
      rw [W, a]
      simp only [c, Function.iterate_succ_apply', List.length_cons, add_assoc, Nat.reduceAdd] at *
      push_cast at *
      omega
  rintro (_|n)
  · rfl
  · exact (h n).1
