import Mathlib

/-!
# Interchanging limits

Source: https://mathoverflow.net/questions/488197
Credit: @bufoproover

Following Sinclair, a real-valued function on X × Y is double-limit continuous
(DLC) if, for every sequence xₘ in X and every sequence yₙ in Y, the two
iterated limits of f(xₘ, yₙ), first in n then in m and first in m then in n,
are equal whenever both exist.

Take X = ℕ, let Y be a subset of {0, 1}^ℕ, and set f(x, y) = yₓ.
Coordinates and sequence indices range over ℕ starting at zero, and sequences
may repeat terms. The bits false and true represent the real values 0 and 1.
Existence of both iterated limits means that each inner limit exists for every
fixed outer index and that both resulting sequences of inner limits converge.
All limits are ordinary real sequence limits as the relevant index tends to
infinity.

Statement 1 asserts that there is an uncountable Y for which f is DLC.
Statement 2 asserts that there is a perfect Y for which f is DLC. Here perfect
means nonempty, closed, and without isolated points in the product topology
of the discrete two-point space.

The question asks whether ZFC refutes either statement and whether either is
independent of ZFC. The answer asserted here is that both statements are false,
so neither is independent of ZFC.
-/

namespace OMA.S_mo_488197

open Filter

def DLC (Y : Set (ℕ → Bool)) : Prop :=
  let f (i : ℕ) (z : ↥Y) : ℝ := if z.val i = true then 1 else 0
  ∀ (x : ℕ → ℕ) (y : ℕ → ↥Y) (a b : ℕ → ℝ) (L M : ℝ),
    (∀ m, Tendsto (fun n => f (x m) (y n)) atTop (nhds (a m))) →
    (∀ n, Tendsto (fun m => f (x m) (y n)) atTop (nhds (b n))) →
    Tendsto a atTop (nhds L) →
    Tendsto b atTop (nhds M) →
    L = M

theorem main :
    (¬ ∃ Y : Set (ℕ → Bool), ¬ Y.Countable ∧ DLC Y) ∧
    (¬ ∃ Y : Set (ℕ → Bool), Y.Nonempty ∧ Perfect Y ∧ DLC Y) := by
  sorry

end OMA.S_mo_488197
