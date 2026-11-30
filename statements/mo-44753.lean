import Mathlib

/-!
# Soundness of limit evaluation with dual numbers and nonnested cancellation

Source: https://mathoverflow.net/questions/44753 (user5810).
Credit: @matteson

The syntax includes exactly the operations listed in the source. Ordinary
semantics use the principal complex logarithm. Dual semantics use Mathlib's
dual-number ring, whose first projection is the standard part.

The evaluation relation enforces rules (a)-(d): logarithms avoid the closed
negative real axis, zero divisors are never used as denominators unless both
arguments are purely infinitesimal and the denominator has nonzero epsilon
coefficient. That cancellation has result (numerator.snd/denominator.snd,0).
Unit denominators use ordinary dual-number division.

The natural-number index counts the maximum number of infinitesimal
cancellations along a path in the expression tree. Requiring at most one
encodes rule (e), prohibiting nested such cancellations. Separate branches
may each contain one cancellation. All other operations retain the maximum
of the indices of their operands. This tracks evaluation dependencies,
rather than merely counting division symbols in the expression.
-/

namespace OMA.S_mo_44753

inductive Expr where
  | literal : ℂ → Expr
  | variable : Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  | exp : Expr → Expr
  | log : Expr → Expr

noncomputable def ordinary : Expr → ℂ → ℂ
  | .literal c, _ => c
  | .variable, z => z
  | .add e f, z => ordinary e z + ordinary f z
  | .neg e, z => -ordinary e z
  | .mul e f, z => ordinary e z * ordinary f z
  | .div e f, z => ordinary e z / ordinary f z
  | .exp e, z => Complex.exp (ordinary e z)
  | .log e, z => Complex.log (ordinary e z)

inductive DualEval : Expr → DualNumber ℂ → ℕ → Prop where
  | literal (c : ℂ) : DualEval (.literal c) (TrivSqZeroExt.inl c) 0
  | variable : DualEval .variable DualNumber.eps 0
  | add {e f : Expr} {u v : DualNumber ℂ} {m n : ℕ} :
      DualEval e u m → DualEval f v n →
      DualEval (.add e f) (u + v) (max m n)
  | neg {e : Expr} {u : DualNumber ℂ} {m : ℕ} :
      DualEval e u m → DualEval (.neg e) (-u) m
  | mul {e f : Expr} {u v : DualNumber ℂ} {m n : ℕ} :
      DualEval e u m → DualEval f v n →
      DualEval (.mul e f) (u * v) (max m n)
  | divUnit {e f : Expr} {u v : DualNumber ℂ} {m n : ℕ} :
      DualEval e u m → DualEval f v n → v.fst ≠ 0 →
      DualEval (.div e f) (u * v⁻¹) (max m n)
  | divInfinitesimal {e f : Expr} {u v : DualNumber ℂ} {m n : ℕ} :
      DualEval e u m → DualEval f v n →
      u.fst = 0 → v.fst = 0 → v.snd ≠ 0 →
      DualEval (.div e f) (TrivSqZeroExt.inl (u.snd / v.snd)) (max m n + 1)
  | exp {e : Expr} {u : DualNumber ℂ} {m : ℕ} :
      DualEval e u m →
      DualEval (.exp e) (Complex.exp u.fst, Complex.exp u.fst * u.snd) m
  | log {e : Expr} {u : DualNumber ℂ} {m : ℕ} :
      DualEval e u m → (0 < u.fst.re ∨ u.fst.im ≠ 0) →
      DualEval (.log e) (Complex.log u.fst, u.snd / u.fst) m

theorem main :
    ∀ (e : Expr) (L : DualNumber ℂ) (depth : ℕ),
      DualEval e L depth → depth ≤ 1 →
      Filter.Tendsto (ordinary e) (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhds L.fst) := by
  sorry

end OMA.S_mo_44753
