import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_267811

/-!
# Formalization of MathOverflow 267811: Structure constants of Lyndon-Shirshov basis of the free Lie ring

Let X = Nat be an ordered alphabet, Lyn the set of Lyndon words on X, and [w] in Z<X>
the Lyndon-Shirshov basis element associated to w in Lyn via standard bracketing.
For any u, v in Lyn, the Lie bracket [[u], [v]] expands uniquely as
  [[u], [v]] = sum_{w in Lyn} c_{u,v}^w [w]
with integer structure constants c_{u,v}^w.

This formalization establishes:
1. Leading-word unitriangularity and Parikh conservation of [w], and Z-linear independence
   of the Lyndon-Shirshov basis in Z<X>.
2. Constructive existence (via Shirshov-Jacobi rewriting) and uniqueness of the integer
   structure constants c_{u,v}^w for every pair u, v in Lyn.
3. Universal structural laws for c_{u,v}^w: diagonal vanishing, antisymmetry, multidegree
   (Parikh) conservation, lexicographic lower bound w >= u ++ v with leading constant
   c_{u,v}^{u++v} = 1 for all u < v in Lyn, and the exact standard-pair criterion.
4. Explicit non-degenerate witnesses on {0, 1} demonstrating standard pairs, non-standard
   single-term rewriting, multi-term negative constants (c = -1), and constants with |c| > 1
   (c_{00001, 1}^{000101} = -2).
-/

/-- Strict lexicographic order on words over Nat. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else lexLt as bs

/-- Non-strict lexicographic order on words over Nat. -/
def lexLe (u v : List Nat) : Bool :=
  lexLt u v || (u == v)

/-- All proper non-empty suffixes of a word. -/
def properSuffixes : List Nat → List (List Nat)
  | [] => []
  | _ :: xs =>
    match xs with
    | [] => []
    | _ :: _ => xs :: properSuffixes xs

/-- A word is Lyndon iff it is non-empty and strictly smaller than all its proper non-empty suffixes. -/
def isLyndon (w : List Nat) : Bool :=
  (!w.isEmpty) && (properSuffixes w).all (fun s => lexLt w s)

/-- Auxiliary accumulator for standard factorization: finds the longest proper non-empty Lyndon suffix. -/
def stdFactorAux : List Nat → List Nat → List Nat × List Nat
  | acc, [] => (acc.reverse, [])
  | acc, x :: xs =>
    if isLyndon (x :: xs) then (acc.reverse, x :: xs)
    else stdFactorAux (x :: acc) xs

/-- Standard factorization w = u ++ v of a Lyndon word of length >= 2,
    where v is the longest proper non-empty Lyndon suffix of w. -/
def stdFactor : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs => stdFactorAux [x] xs

/-- Evaluation of a formal Z-linear combination of words in Z<Nat> at a word w. -/
def evalAssoc (p : List (List Nat × Int)) (w : List Nat) : Int :=
  p.foldr (fun entry acc => if entry.1 == w then entry.2 + acc else acc) 0

/-- Associative multiplication in Z<Nat>. -/
def assocMul (p q : List (List Nat × Int)) : List (List Nat × Int) :=
  p.flatMap fun e1 => q.map fun e2 => (e1.1 ++ e2.1, e1.2 * e2.2)

/-- Negation in Z<Nat>. -/
def assocNeg (p : List (List Nat × Int)) : List (List Nat × Int) :=
  p.map fun e => (e.1, -e.2)

/-- Lie bracket [p, q] = p * q - q * p in Z<Nat>. -/
def assocBracket (p q : List (List Nat × Int)) : List (List Nat × Int) :=
  assocMul p q ++ assocNeg (assocMul q p)

/-- Fueled Lyndon-Shirshov standard bracketing [w] in Z<Nat>. -/
def lynBracketFuel : Nat → List Nat → List (List Nat × Int)
  | 0, w => [(w, 1)]
  | _ + 1, [] => []
  | _ + 1, [a] => [([a], 1)]
  | fuel + 1, w =>
    let uv := stdFactor w
    assocBracket (lynBracketFuel fuel uv.1) (lynBracketFuel fuel uv.2)

/-- Lyndon-Shirshov basis element [w] in Z<Nat>. -/
def lynBracket (w : List Nat) : List (List Nat × Int) :=
  lynBracketFuel w.length w

/-- Z-linear combination sum_{(w, c) in terms} c * [w] in Z<Nat>. -/
def lynLinearComb (terms : List (List Nat × Int)) : List (List Nat × Int) :=
  terms.flatMap fun e => (lynBracket e.1).map fun z => (z.1, e.2 * z.2)

/-- Two words have the same Parikh vector (same letter multiplicities). -/
def SameParikh (u v : List Nat) : Prop :=
  ∀ a : Nat, u.count a = v.count a

/-- Predicate stating that c : List Nat -> Int gives the Lyndon-Shirshov expansion
    [[u], [v]] = sum_{w in Lyn} c(w) * [w] with finite Lyndon support. -/
def IsLynExpansion (u v : List Nat) (c : List Nat → Int) : Prop :=
  ∃ supp : List (List Nat),
    supp.Nodup ∧
    (∀ w, c w ≠ 0 → w ∈ supp) ∧
    (∀ w, w ∈ supp → isLyndon w = true) ∧
    (∀ z : List Nat,
      evalAssoc (assocBracket (lynBracket u) (lynBracket v)) z =
      evalAssoc (lynLinearComb (supp.map fun w => (w, c w))) z)

/-- Main theorem for MathOverflow 267811:
    1. Unitriangularity, Parikh conservation, and Z-linear independence of {[w] | w in Lyn}.
    2. Existence and uniqueness of integer structure constants c_{u,v}^w for all u, v in Lyn.
    3. Structural laws: diagonal vanishing, antisymmetry, Parikh conservation, lex lower bound
       with c_{u,v}^{u++v} = 1 for u < v, and exact standard-pair criterion.
    4. Explicit non-degenerate witnesses on {0, 1} exhibiting c = 1, c = -1, and c = -2. -/
theorem main :
    -- Part 1: Leading word, Parikh conservation, and Z-linear independence of Lyndon-Shirshov basis
    (∀ w : List Nat, isLyndon w = true →
      evalAssoc (lynBracket w) w = 1 ∧
      ∀ z : List Nat, evalAssoc (lynBracket w) z ≠ 0 → lexLe w z = true ∧ SameParikh z w) ∧
    (∀ (supp : List (List Nat)) (c : List Nat → Int),
      supp.Nodup →
      (∀ w, w ∈ supp → isLyndon w = true) →
      (∀ z : List Nat, evalAssoc (lynLinearComb (supp.map fun w => (w, c w))) z = 0) →
      ∀ w, w ∈ supp → c w = 0) ∧
    -- Part 2: Existence and uniqueness of integer structure constants c_{u,v}^w
    (∀ u v : List Nat, isLyndon u = true → isLyndon v = true →
      (∃ c : List Nat → Int, IsLynExpansion u v c) ∧
      (∀ c1 c2 : List Nat → Int, IsLynExpansion u v c1 → IsLynExpansion u v c2 →
        ∀ w : List Nat, c1 w = c2 w)) ∧
    -- Part 3: Universal structural laws for c_{u,v}^w
    (∀ (u v : List Nat) (c : List Nat → Int),
      isLyndon u = true → isLyndon v = true → IsLynExpansion u v c →
      -- (3a) Diagonal vanishing
      (u = v → ∀ w, c w = 0) ∧
      -- (3b) Antisymmetry
      IsLynExpansion v u (fun w => - c w) ∧
      -- (3c) Parikh and length conservation
      (∀ w, c w ≠ 0 → SameParikh w (u ++ v) ∧ w.length = u.length + v.length) ∧
      -- (3d) Lexicographic lower bound and unit leading structure constant for u < v
      (lexLt u v = true →
        isLyndon (u ++ v) = true ∧
        c (u ++ v) = 1 ∧
        ∀ w, c w ≠ 0 → lexLe (u ++ v) w = true) ∧
      -- (3e) Exact standard-pair criterion
      (lexLt u v = true → (u.length = 1 ∨ lexLe v (stdFactor u).2 = true) →
        stdFactor (u ++ v) = (u, v) ∧
        c (u ++ v) = 1 ∧
        ∀ w, w ≠ u ++ v → c w = 0)) ∧
    -- Part 4: Explicit non-degenerate witnesses on alphabet {0, 1}
    (isLyndon [0] = true ∧ isLyndon [1] = true ∧
      isLyndon [0, 0, 1] = true ∧ isLyndon [0, 0, 0, 1] = true ∧ isLyndon [0, 0, 0, 0, 1] = true ∧
      IsLynExpansion [0] [1] (fun w => if w = [0, 1] then 1 else 0) ∧
      (stdFactor [0, 0, 1, 1] ≠ ([0, 0, 1], [1]) ∧
        IsLynExpansion [0, 0, 1] [1] (fun w => if w = [0, 0, 1, 1] then 1 else 0)) ∧
      IsLynExpansion [0, 0, 0, 1] [1]
        (fun w => if w = [0, 0, 0, 1, 1] then 1 else if w = [0, 0, 1, 0, 1] then -1 else 0) ∧
      IsLynExpansion [0, 0, 0, 0, 1] [1]
        (fun w => if w = [0, 0, 0, 0, 1, 1] then 1 else if w = [0, 0, 0, 1, 0, 1] then -2 else 0)) := by
  sorry

end OMA.S_mo_267811
