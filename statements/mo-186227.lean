import Mathlib.Init

/-!
# All minimizers of interval proportion error

Source: https://mathoverflow.net/questions/186227
Credit: @pq321

A binary word is represented by its prefix counts from row zero to row p.
Consecutive counts differ by zero or one. Rows beyond p are ignored.
For an interval of length d at least two, its contribution to the original
objective is |p times the interval count minus d times w| divided by p*d.
Since every such d divides p!, multiplying the full objective by p*p! gives
the natural number score below, preserving all minima and all ties.

Each graph vertex (i,k) records whether the prefix count in row i is at least k.
All graph sums are finite. A cut pays for separated threshold pairs and for any
broken implication. The penalty exceeds the total capacity of the interval
edges. The theorem characterizes every minimizing word and decodes every
minimum cut. It applies to the weight of any input word, including 0 and p.
-/

namespace OMA.S_mo_186227

structure Word (p w : Nat) where
  count : Nat → Nat
  start : count 0 = 0
  finish : count p = w
  bounded : ∀ i, count i ≤ w
  step : ∀ i, i < p → count i ≤ count (i+1) ∧ count (i+1) ≤ count i + 1

def gap (a b : Nat) := (a-b) + (b-a)

/-- A height threshold is a single graph vertex (or a terminal). -/
def gate (p w i t : Nat) := ((t - (p-i)*w) + (p-1)) / p

def crossings (f g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => crossings f g n + (if f (n+1) = g (n+1) then 0 else 1)

def bound (p w : Nat) := 2*(p*w)

def pairs (p : Nat) : List (Nat × Nat) :=
  (List.range (p+1)).flatMap fun i =>
    (((List.range (p+1)).filter (fun j => i+2 ≤ j)).map (fun j => (i,j)))

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

/-- The original interval deviation multiplied by p times p factorial. -/
def score {p w : Nat} (s : Word p w) := ((pairs p).map fun (i,j) =>
  factorial p / (j-i) * gap (p*(s.count j-s.count i)) ((j-i)*w)).sum

/-- A vertex name outside the rectangular array denotes a fixed terminal. -/
abbrev Assignment := Nat → Nat → Bool

def rawSide (p w : Nat) (x : Assignment) (i k : Nat) : Bool :=
  if k = 0 then true else if w < k then false else
  if i = 0 then false else if p ≤ i then true else x i k

abbrev Node := Nat × Nat
abbrev Arc := Node × Node

def hardArcs (p w : Nat) : List Arc :=
  (List.range (p+1)).flatMap fun i => (List.range (w+1)).flatMap fun k =>
    [((i,k+1),(i,k))] ++ (if i < p then
      [((i,k),(i+1,k)), ((i+1,k+1),(i,k))] else [])

def broken (f : Assignment) (e : Arc) : Bool :=
  f e.1.1 e.1.2 && !(f e.2.1 e.2.2)

def misses (p w : Nat) (f : Assignment) :=
  ((hardArcs p w).filter (broken f)).length

def soft (p w : Nat) (f : Assignment) := ((pairs p).map fun (i,j) =>
  factorial p / (j-i) * crossings (fun t => f i (gate p w i t))
    (fun t => f j (gate p w j t)) (bound p w)).sum

def budget (p w : Nat) := ((pairs p).map fun (i,j) =>
  factorial p / (j-i) * bound p w).sum

/-- Ordinary finite-network cut capacity, including all directed hard arcs. -/
def graphCost (p w : Nat) (x : Assignment) :=
  let f := rawSide p w x
  soft p w f + (budget p w + 1) * misses p w f

theorem main :
    ∀ (p w : Nat), 0 < p → ∀ s : Word p w,
      ((∀ r : Word p w, score s ≤ score r) ↔
        ∀ x : Assignment,
          graphCost p w (fun i k => decide (k ≤ s.count i)) ≤ graphCost p w x) ∧
      (∀ x : Assignment, (∀ y, graphCost p w x ≤ graphCost p w y) →
        ∃ r : Word p w,
          (∀ i k, i ≤ p → decide (k ≤ r.count i) = rawSide p w x i k) ∧
          score r = graphCost p w x ∧ ∀ t : Word p w, score r ≤ score t) := by
  sorry

end OMA.S_mo_186227
