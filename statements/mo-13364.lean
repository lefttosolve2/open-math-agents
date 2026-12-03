import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Consensus clustering using set union

Source: https://mathoverflow.net/questions/13364

A labelled partition is the surjection sending an element to its part. The
alignment maps each partition's labels to the labels of the first partition.
For the second and third partitions these maps are the inverses of the two
permutations in the question.
The decision problem asks whether the sum of union cardinalities is at most the
input threshold. The answer is NP-complete for every fixed number of partitions
at least three, so the hardness also applies to the problem with an input number
of partitions.

The complexity claim is expressed by a polynomial certificate verifier and a
polynomial many-one reduction from balanced tripartite triangle partition. The
latter problem is NP-complete even on graphs of degree six, with three
supplied classes of equal size. See Proposition 5.1 of Ćustić, Klinz and
Woeginger, https://arxiv.org/abs/1409.0845.

The algorithms are witnessed by expressions using arithmetic, table access and
bounded sums. Inputs are explicit finite tables, with sizes given in unary, and
all table entries are bounded by their dimensions. A threshold above the
maximum possible cost can be capped at that cost when translating binary inputs.
A polynomial evaluation-work bound is included for each expression. The work
counts the operations and bounds every computed value, so implementing
arithmetic and table access on a bit machine costs at most a polynomial factor. The reduction
emits a table by enumerating a fixed sum/product of finite index ranges and
running its expression at each address. The expression and the shape are fixed
independently of the graph. An equivalence between the shape and `Fin n` merely
allows the output rows to be numbered consecutively in any order.
-/

namespace OMA.S_mo_13364

open Finset

/-- The integer part labels of each partition, with every part nonempty. -/
structure Instance (k n p : ℕ) where
  block : Fin k → Fin n → Fin p
  onto : ∀ j, Function.Surjective (block j)

/-- Each alignment sends local part labels to common part labels. -/
def unionCost {k n p : ℕ} (I : Instance k n p) (a : Fin k → Equiv.Perm (Fin p)) : ℕ :=
  open Classical in
  ∑ i : Fin p, (univ.filter fun x : Fin n => ∃ j, a j (I.block j x) = i).card

/-- The first alignment is the identity. If there is no first partition this
condition has no instances. -/
def accepts {k n p : ℕ} (I : Instance k n p) (t : ℕ) : Prop :=
  ∃ a : Fin k → Equiv.Perm (Fin p),
    (∀ j : Fin k, j.val = 0 → a j = Equiv.refl _) ∧ unionCost I a ≤ t

/-- Three adjacency matrices for pairs 01, 02, and 12, in that order. -/
abbrev Graph (q : ℕ) := Fin 3 → Fin q → Fin q → Bool

/-- Balanced tripartite triangle partition, indexed by the first class. -/
def trianglePartition {q : ℕ} (G : Graph q) : Prop :=
  ∃ a b : Equiv.Perm (Fin q), ∀ x, G 0 x (a x) = true ∧
    G 1 x (b x) = true ∧ G 2 (a x) (b x) = true

/-- Arithmetic with lookup and bounded sums over explicitly given tables. -/
inductive Expr where
  | lit (n : ℕ)
  | var (i : ℕ)
  | read (table row col : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)
  | sub (a b : Expr)
  | ifEq (a b yes no : Expr)
  | ifLe (a b yes no : Expr)
  | sum (bound body : Expr)

/-- A sum prepends its loop variable to the environment. -/
def Expr.eval (input : ℕ → ℕ → ℕ → ℕ) (vars : List ℕ) : Expr → ℕ
  | .lit n => n
  | .var i => vars[i]?.getD 0
  | .read table row col => input (table.eval input vars) (row.eval input vars) (col.eval input vars)
  | .add a b => a.eval input vars + b.eval input vars
  | .mul a b => a.eval input vars * b.eval input vars
  | .sub a b => a.eval input vars - b.eval input vars
  | .ifEq a b yes no => if a.eval input vars = b.eval input vars then yes.eval input vars else no.eval input vars
  | .ifLe a b yes no => if a.eval input vars ≤ b.eval input vars then yes.eval input vars else no.eval input vars
  | .sum bound body => ∑ i ∈ range (bound.eval input vars), body.eval input (i :: vars)

/-- An evaluation cost that charges for each visited node and its numerical
result. For a conditional it charges for both possible branches. -/
def Expr.work (input : ℕ → ℕ → ℕ → ℕ) (vars : List ℕ) (e : Expr) : ℕ :=
  e.eval input vars + 1 +
    match e with
    | .lit _ | .var _ => 0
    | .read t r c => t.work input vars + r.work input vars + c.work input vars
    | .add a b | .mul a b | .sub a b => a.work input vars + b.work input vars
    | .ifEq a b y n | .ifLe a b y n =>
      a.work input vars + b.work input vars + y.work input vars + n.work input vars
    | .sum bound body => bound.work input vars +
      ∑ i ∈ range (bound.eval input vars), body.work input (i :: vars)

/-- The numerical work of evaluating the expression has a polynomial bound in
an upper bound for the initial variables and table entries. -/
def Expr.hasPolynomialWork (e : Expr) : Prop :=
  ∃ p : Polynomial ℕ, ∀ (B : ℕ) (input : ℕ → ℕ → ℕ → ℕ) (vars : List ℕ),
    (∀ s r c, input s r c ≤ B) → (∀ x ∈ vars, x ≤ B) → e.work input vars ≤ p.eval B

/-- The verifier sees the partition table and the proposed alignment table. -/
def verifierInput {k n p : ℕ} (I : Instance k n p) (a : Fin k → Fin p → Fin p)
    (s j x : ℕ) : ℕ :=
  if hj : j < k then
    if s = 0 then
      if hx : x < n then (I.block ⟨j, hj⟩ ⟨x, hx⟩).val else 0
    else if s = 1 then
      if hx : x < p then (a ⟨j, hj⟩ ⟨x, hx⟩).val else 0
    else 0
  else 0

/-- A polynomial certificate verifier in the explicit table representation. -/
def hasVerifier : Prop :=
  ∃ v : Expr, v.hasPolynomialWork ∧ ∀ (k n p t : ℕ) (I : Instance k n p),
    accepts I t ↔ ∃ a : Fin k → Fin p → Fin p, (v.eval (verifierInput I a) [k, n, p, t]) = 1

/-- Index sets obtained by fixed sums and products of constant index sets and
sets of size equal to the size of one input vertex class. -/
inductive Shape where
  | fixed (n : ℕ)
  | vertices
  | sum (a b : Shape)
  | prod (a b : Shape)

/-- The finite row indices of a shape. -/
def Shape.Index (q : ℕ) : Shape → Type
  | .fixed n => Fin n
  | .vertices => Fin q
  | .sum a b => a.Index q ⊕ b.Index q
  | .prod a b => a.Index q × b.Index q

/-- The canonical sequence of row coordinates, including tags for sums. -/
def Shape.address {q : ℕ} : (s : Shape) → s.Index q → List ℕ
  | .fixed _, i => [i.val]
  | .vertices, i => [i.val]
  | .sum a _, .inl i => 0 :: a.address i
  | .sum _ b, .inr i => 1 :: b.address i
  | .prod a b, (i, j) => a.address i ++ b.address j

/-- An instance constructor uses expressions for its labels, part count and threshold. -/
structure Constructor where
  rows : Shape
  parts : Expr
  threshold : Expr
  label : Expr

/-- The input to the reduction is the three adjacency matrices. -/
def graphInput {q : ℕ} (G : Graph q) (s x y : ℕ) : ℕ :=
  if hs : s < 3 then
    if hx : x < q then
      if hy : y < q then (G ⟨s, hs⟩ ⟨x, hx⟩ ⟨y, hy⟩).toNat else 0
    else 0
  else 0

/-- A polynomial many-one reduction from the stated NP-complete graph problem. -/
def hasReduction : Prop :=
  ∃ (r : Constructor) (rows : Polynomial ℕ),
    r.parts.hasPolynomialWork ∧ r.threshold.hasPolynomialWork ∧
    r.label.hasPolynomialWork ∧ ∀ (k : ℕ), 3 ≤ k → ∀ (q : ℕ) (G : Graph q),
    ∃ (n p t : ℕ) (I : Instance k n p) (e : Fin n ≃ r.rows.Index q),
      n = rows.eval q ∧ p = r.parts.eval (graphInput G) [q] ∧ t = r.threshold.eval (graphInput G) [q] ∧
      (∀ j x, (I.block j x).val = r.label.eval (graphInput G) (q :: j.val :: r.rows.address (e x))) ∧
      (trianglePartition G ↔ accepts I t)

/-- The consensus clustering decision problem is NP-complete for every fixed
number of partitions at least three. -/
theorem main : hasVerifier ∧ hasReduction := by sorry

end OMA.S_mo_13364
