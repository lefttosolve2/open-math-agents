import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Defs

/-!
Source: https://mathoverflow.net/questions/281138

Uniform ordered arithmetic formulas at fixed complexity. Index k represents
k+1 occurrences of 1. At a multiplication node each operand must contain
at least two leaves, since a valid expression has value 1 exactly at a leaf.
The recurrence computes the exact mean and variance for every complexity
using only counts and the first two raw moment sums at smaller indices.
-/
namespace OMA.S_mo_281138

inductive Expr
  | one
  | add (l r : Expr)
  | mul (l r : Expr)
deriving DecidableEq

def value : Expr → ℕ
  | .one => 1
  | .add l r => value l + value r
  | .mul l r => value l * value r

def graft (m : Bool) (l r : Expr) : List Expr :=
  if m then [.add l r, .mul l r] else [.add l r]

def formulas : (k : ℕ) → List Expr
  | 0 => [.one]
  | k+1 => (List.ofFn fun i : Fin (k+1) =>
      (formulas i.val).flatMap fun l =>
        (formulas (k-i.val)).flatMap (graft (decide (0 < i.val ∧ i.val < k)) l)).flatten
termination_by k => k
decreasing_by all_goals have := i.isLt; omega

structure Totals where
  count : ℕ
  first : ℕ
  second : ℕ
deriving DecidableEq

def zero : Totals := ⟨0,0,0⟩
def plus (a b : Totals) : Totals :=
  ⟨a.count+b.count, a.first+b.first, a.second+b.second⟩

def combine (m : Bool) (a b : Totals) : Totals :=
  ⟨a.count*b.count + (if m then a.count*b.count else 0),
   a.first*b.count + a.count*b.first + (if m then a.first*b.first else 0),
   a.second*b.count + 2*a.first*b.first + a.count*b.second +
     (if m then a.second*b.second else 0)⟩

def stats : (k : ℕ) → Totals
  | 0 => ⟨1,1,1⟩
  | k+1 => (List.ofFn fun i : Fin (k+1) =>
      combine (decide (0 < i.val ∧ i.val < k))
        (stats i.val) (stats (k-i.val))).foldr plus zero
termination_by k => k
decreasing_by all_goals have := i.isLt; omega

def mean (a : Totals) : ℚ := (a.first : ℚ) / a.count
def variance (a : Totals) : ℚ := (a.second : ℚ) / a.count - (mean a)^2

theorem main : ∀ k : ℕ, let L := formulas k
    (stats k).count = L.length ∧
    (stats k).first = (L.map value).sum ∧
    (stats k).second = (L.map (fun e => (value e)^2)).sum ∧
    mean (stats k) = (((L.map value).sum : ℕ) : ℚ) / L.length ∧
    variance (stats k) = (((L.map (fun e => (value e)^2)).sum : ℕ) : ℚ) / L.length -
      ((((L.map value).sum : ℕ) : ℚ) / L.length)^2 := by
  sorry

end OMA.S_mo_281138
