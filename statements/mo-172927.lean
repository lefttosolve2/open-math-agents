import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Explicit initial segments in the dual of Figiel–Johnson Tsirelson space
Source: https://mathoverflow.net/questions/172927
Inspired by the repeated averages suggested in the question.

Use γ = 1 on [0, stop n k 0) in subsequence indices and zero elsewhere.
Choose any k with (7/8)^k < 1/C. There is no search involving the norm.

The assumptions spell out the implicit norm on the real finite vectors E.
f and e are the coordinate functionals and vectors. A finite set s of cuts
specifies the successive intervals from each cut to just before the next,
with the last one continuing to infinity. P s a restricts to that interval.
Only contractivity and vanishing when disjoint are used. This interval
version gives the same implicit norm: fill gaps in the admissible sets
using suppression unconditionality, and truncate at the end of the support
in the reverse direction. Thus the same construction applies to the
completion and to complex scalars by testing on the real vectors.

To raise the level, take half a block plus half the average of N further
successive blocks, where N exceeds twice the first block's right endpoint.
If an admissible family hits the first block, its size is small compared
with N. Each cut can charge at most one extra block in the average.
Otherwise only the second half contributes. No structural result about
copies of c₀ or reflexivity is needed.
-/

open Finset

namespace OMA.S_mo_172927

def stop (n : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => Nat.succ
  | k + 1 => fun p =>
    let q := stop n k p
    (stop n k)^[2 * n q + 1] q

def Admissible (s : Finset ℕ) : Prop := ∀ a ∈ s, s.card ≤ a

def Piece (s : Finset ℕ) (a i : ℕ) : Prop :=
  a ≤ i ∧ ∀ b ∈ s, a < b → i < b

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def cost (P : Finset ℕ → ℕ → E →ₗ[ℝ] E) (s : Finset ℕ) (x : E) : ℝ :=
  ∑ a ∈ s, ‖P s a x‖

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) (f : ℕ → E →L[ℝ] ℝ) (P : Finset ℕ → ℕ → E →ₗ[ℝ] E),
    (∀ i, ‖e i‖ ≤ 1) → (∀ i j, f i (e j) = if i = j then 1 else 0) →
    (∀ i x, |f i x| ≤ ‖x‖) →
    (∀ s a x, ‖P s a x‖ ≤ ‖x‖) →
    (∀ s a x, (∀ i, Piece s a i → f i x = 0) → P s a x = 0) →
    (∀ s, Admissible s → ∀ x, cost P s x ≤ 2 * ‖x‖) →
    (∀ x b, (∀ i, |f i x| ≤ b) → (∀ s, Admissible s → cost P s x ≤ 2 * b) → ‖x‖ ≤ b) →
    ∀ n : ℕ → ℕ, StrictMono n → ∀ C : ℝ, 0 < C → ∃ k : ℕ,
      (7 / 8 : ℝ) ^ k < 1 / C ∧ ∀ l : ℕ, (7 / 8 : ℝ) ^ l < 1 / C →
        C ≤ ‖∑ j ∈ range (stop n l 0), f (n j)‖ := by
  sorry

end OMA.S_mo_172927
