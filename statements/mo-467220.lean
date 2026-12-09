import Mathlib

/-!
# A singly exponential NP-complete subclass of 3-SAT

MathOverflow question by Logan, https://mathoverflow.net/questions/467220

The main question asks for a subclass with at most singly exponentially many
instances in the number of variables. Variables are labelled from zero, a Boolean
records each literal's sign, and each clause has three distinct variables. Clauses
are ordered by their codes and duplicates are omitted so the count is of formulas
as sets of clauses. In the subclass every declared variable occurs, so unused
variable labels do not contribute to its size parameter.

The exponential growth bound uses integer constants in the exponent. The language
consists of satisfiable formulas belonging to the subclass. Its NP membership is
stated using polynomially bounded Boolean certificates and a polynomial-time
verifier. Hardness is a polynomial-time many-one reduction from ordinary 3-SAT,
with outputs in the subclass and satisfiability preserved in both directions.
The encodings are unambiguous Boolean lists using unary counts and indices, with
fixed sign bits. This is a polynomially equivalent encoding of labelled formulas
with an explicit variable pool. The subclass ranges over all formula families,
as in the main question. The update proposes a particular windowed family.
-/

namespace OMA.S_mo_467220

open Turing

private abbrev Literal := ℕ × Bool
private abbrev Clause := Literal × Literal × Literal
private abbrev Formula := ℕ × List Clause

private def wellFormed (f : Formula) : Prop :=
  f.2.Pairwise (fun c d => Encodable.encode c < Encodable.encode d) ∧
    ∀ c ∈ f.2, c.1.1 < c.2.1.1 ∧ c.2.1.1 < c.2.2.1 ∧ c.2.2.1 < f.1

private def usesEveryVariable (f : Formula) : Prop :=
  ∀ i < f.1, ∃ c ∈ f.2, i = c.1.1 ∨ i = c.2.1.1 ∨ i = c.2.2.1

private def satisfiable (f : Formula) : Prop :=
  ∃ assignment : ℕ → Bool, ∀ c ∈ f.2,
    assignment c.1.1 = c.1.2 ∨
    assignment c.2.1.1 = c.2.1.2 ∨ assignment c.2.2.1 = c.2.2.2

private def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def encodeLiteral (l : Literal) : List Bool := unary l.1 ++ [l.2]

private def encodeFormula (f : Formula) : List Bool :=
  unary f.1 ++ unary f.2.length ++
    f.2.flatMap (fun c => encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2)

private def encodeWithCertificate (p : Formula × List Bool) : List Bool :=
  encodeFormula p.1 ++ p.2

theorem main :
    ∃ family : Set Formula,
      (∀ f ∈ family, wellFormed f ∧ usesEveryVariable f) ∧
      (∃ a b : ℕ, ∀ n : ℕ,
        let level := {f ∈ family | f.1 = n}
        level.Finite ∧ level.ncard ≤ 2 ^ (a + b * n)) ∧
      (∃ (verify : Formula × List Bool → Bool) (bound : Polynomial ℕ),
        Nonempty (TM2ComputableInPolyTime encodeWithCertificate (fun b => [b]) verify) ∧
        ∀ f : Formula, (f ∈ family ∧ satisfiable f) ↔
          ∃ cert : List Bool,
            cert.length ≤ bound.eval (encodeFormula f).length ∧ verify (f, cert) = true) ∧
      ∃ reduce : Formula → Formula,
        Nonempty (TM2ComputableInPolyTime encodeFormula encodeFormula reduce) ∧
        ∀ f : Formula, wellFormed f →
          reduce f ∈ family ∧ (satisfiable f ↔ satisfiable (reduce f)) := by
  sorry

end OMA.S_mo_467220
