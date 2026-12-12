import OMAStatements.S_oeis_a288929

open OMA.S_oeis_a288929

-- After the first pass, the suffix is always 1000. The three constructors
-- prepend 100, 10, and 1. Every encoded suffix begins with a 1.
private inductive Blocks where
  | last
  | p (s : Blocks)
  | q (s : Blocks)
  | one (s : Blocks)

namespace Blocks

private def rest : Blocks → List Bool
  | last => [false, false, false]
  | p s => false :: false :: true :: rest s
  | q s => false :: true :: rest s
  | one s => true :: rest s

private def bits (s : Blocks) := true :: rest s

private def advance : Blocks → Blocks
  | last => p (one (one last))
  | p s => p (one (q (advance s)))
  | q s => p (one (one (advance s)))
  | one s => one (advance s)

private theorem commutes (s : Blocks) : step (bits s) = bits (advance s) := by
  induction s with
  | last => rfl
  | p s ih => exact congrArg (fun t => [true,false,false,true,true,false] ++ t) ih
  | q s ih => exact congrArg (fun t => [true,false,false,true,true] ++ t) ih
  | one s ih => exact congrArg (true :: ·) ih

private def size (s : Blocks) : ℕ := (bits s).length

private theorem length_difference (s : Blocks) :
    size (advance (advance (advance s))) + size s = 2 * size (advance (advance s)) + 1 := by
  induction s with
  | last => decide
  | p s ih | q s ih | one s ih =>
    simp only [advance, size, bits, rest, List.length_cons] at *
    omega

private def state : ℕ → Blocks
  | 0 => last
  | n+1 => advance (state n)

private theorem word_eq (n : ℕ) : w (n+1) = bits (state n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg step ih).trans (commutes _)

end Blocks

theorem OMA.solution : type_of% @OMA.S_oeis_a288929.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | k+4 =>
      have h := Blocks.length_difference (Blocks.state k)
      change Blocks.size (Blocks.state (k+3)) + Blocks.size (Blocks.state k) =
        2 * Blocks.size (Blocks.state (k+2)) + 1 at h
      simp only [Blocks.size, ← Blocks.word_eq] at h
      rw [ih (k+1) (by omega), ih (k+3) (by omega)] at h
      change (w (k+4)).length + A192967 (k+3) = 2 * A192967 (k+5) + 1 at h
      change (w (k+4)).length = A192967 (k+6)
      have h₁ : A192967 (k+5) = A192967 (k+4) + A192967 (k+3) + (k+4) := rfl
      have h₂ : A192967 (k+6) = A192967 (k+5) + A192967 (k+4) + (k+5) := rfl
      omega
