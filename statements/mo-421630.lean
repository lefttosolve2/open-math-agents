import Mathlib.Data.Finset.Card

/-!
# Exact line counts and reuse of modus ponens in Frege proofs

Source: Sprotte, https://mathoverflow.net/questions/421630
The three base schemes are those in the linked question 420510 (Mendelson).
Credit: @MacChan1203

The question allows a fixed Frege system of our choice. We use the classical
Hilbert calculus with truth and conjunction. In addition to the two projections
and pairing, include the usual diagonal A -> A ∧ A as a scheme. The latter is
redundant for completeness but matters for exact line counts. The only rule is
modus ponens. Schemes can be instantiated with arbitrary formulas.

We keep the printed equation a = m - 1 literally, and also answer the intended
minimum-MP question. Counting edges in a proof with all lines used gives
a ≤ m + 1, so the two questions differ. For the two-line question we also
give the bound for the original three schemes alone (restrict to formulas
in the original language). A line can be used any number of times.
-/

namespace OMA.S_mo_421630

inductive F where
  | atom (i : ℕ)
  | neg (p : F)
  | imp (p q : F)
  | unit
  | pair (p q : F)
  deriving DecidableEq

open F

def holds (v : ℕ → Prop) : F → Prop
  | atom i => v i
  | neg p => ¬ holds v p
  | imp p q => holds v p → holds v q
  | unit => True
  | pair p q => holds v p ∧ holds v q

inductive Scheme (e : Bool) : F → Prop where
  | k (p q : F) : Scheme e (imp p (imp q p))
  | s (p q r : F) : Scheme e (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | c (p q : F) : Scheme e (imp (imp (neg q) (neg p)) (imp (imp (neg q) p) q))
  | truth (h : e = true) : Scheme e unit
  | left (h : e = true) (p q : F) : Scheme e (imp (pair p q) p)
  | right (h : e = true) (p q : F) : Scheme e (imp (pair p q) q)
  | join (h : e = true) (p q : F) : Scheme e (imp p (imp q (pair p q)))
  | diag (h : e = true) (p : F) : Scheme e (imp p (pair p p))

/-- All lines remain available. The two indices count lines, including repetitions. -/
inductive Lines (e : Bool) : ℕ → ℕ → Finset F → Prop where
  | start : Lines e 0 0 ∅
  | add {a m S p} (d : Lines e a m S) (h : Scheme e p) :
      Lines e (a + 1) m (insert p S)
  | mp {a m S p q} (d : Lines e a m S) (hp : p ∈ S) (hi : imp p q ∈ S) :
      Lines e a (m + 1) (insert q S)

def ProofOf (e : Bool) (p : F) (a m : ℕ) : Prop :=
  ∃ S, Lines e a m S ∧ p ∈ S

def Shortest (e : Bool) (p : F) (a m : ℕ) : Prop :=
  ProofOf e p a m ∧ ∀ b k, ProofOf e p b k → a + m ≤ b + k

def tower (p : F) : ℕ → F
  | 0 => p
  | n + 1 => pair (tower p n) (tower p n)

def seed : F := pair unit (pair unit (pair unit unit))

/-- Exact polynomial lengths 2n+9 and 2n+1. The last bound rules out
unbounded shortest proofs with only two scheme lines in either calculus. -/
theorem main :
    (∀ n : ℕ, (∀ v, holds v (tower seed n)) ∧
      Shortest true (tower seed n) (n + 4) (n + 5)) ∧
    (∀ n : ℕ, (∀ v, holds v (tower unit n)) ∧
      Shortest true (tower unit n) (n + 1) n) ∧
    (∀ (p : F) (a m : ℕ), Shortest true p a m → a ≤ m + 1) ∧
    (∀ (e : Bool) (p : F) (m : ℕ), Shortest e p 2 m → m ≤ 2) := by
  sorry

end OMA.S_mo_421630
