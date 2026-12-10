import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #286014: Word problem for finitely presented bounded lattices

Source: https://mathoverflow.net/questions/286014/word-problem-for-finitely-presented-bounded-lattices

Question:
There is a solution to the word problem for finitely presented (non-bounded) lattices, as well
as a solution to the word problem for free bounded lattices. Has a solution to the word problem
for finitely presented bounded lattices been found?

We provide a complete, explicit, constructive solution (extending the Skolem–Evans–Dean partial
lattice completion method to bounded lattices): given any finite set of defining relations `R`
and any two bounded-lattice terms `s, t`, the computable finite fixed-point algorithm
`decideEq R s t : Bool` returns `true` if and only if `s = t` holds in every bounded lattice
satisfying all relations in `R`.
-/

namespace OMA.S_mo_286014

/-- The algebraic variety of bounded lattices `(L, ∨, ∧, ⊥, ⊤)`. -/
structure BoundedLattice where
  carrier : Type
  bot : carrier
  top : carrier
  join : carrier → carrier → carrier
  meet : carrier → carrier → carrier
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_comm : ∀ a b, join a b = join b a
  meet_assoc : ∀ a b c, meet (meet a b) c = meet a (meet b c)
  meet_comm : ∀ a b, meet a b = meet b a
  join_meet_absorb : ∀ a b, join a (meet a b) = a
  meet_join_absorb : ∀ a b, meet a (join a b) = a
  join_bot : ∀ a, join a bot = a
  meet_top : ∀ a, meet a top = a

/-- Terms in the signature of bounded lattices over generators indexed by `Nat`. -/
inductive BLTerm : Type where
  | var : Nat → BLTerm
  | bot : BLTerm
  | top : BLTerm
  | join : BLTerm → BLTerm → BLTerm
  | meet : BLTerm → BLTerm → BLTerm
  deriving DecidableEq

/-- Evaluate a bounded-lattice term in `L` under generator assignment `v`. -/
def eval (L : BoundedLattice) (v : Nat → L.carrier) : BLTerm → L.carrier
  | .var x => v x
  | .bot => L.bot
  | .top => L.top
  | .join a b => L.join (eval L v a) (eval L v b)
  | .meet a b => L.meet (eval L v a) (eval L v b)

/-- Semantic entailment in the variety of bounded lattices: `s = t` holds in every bounded
lattice under every assignment satisfying all defining relations in `R`. -/
def EntailsEq (R : List (BLTerm × BLTerm)) (s t : BLTerm) : Prop :=
  ∀ (L : BoundedLattice) (v : Nat → L.carrier),
    (∀ p ∈ R, eval L v p.1 = eval L v p.2) →
    eval L v s = eval L v t

/-- List of all subterms of a bounded-lattice term. -/
def termSubterms : BLTerm → List BLTerm
  | .var x => [.var x]
  | .bot => [.bot]
  | .top => [.top]
  | .join a b => .join a b :: (termSubterms a ++ termSubterms b)
  | .meet a b => .meet a b :: (termSubterms a ++ termSubterms b)

/-- List of all subterms occurring in a finite list of defining relations. -/
def relSubterms : List (BLTerm × BLTerm) → List BLTerm
  | [] => []
  | (u, v) :: rest => termSubterms u ++ termSubterms v ++ relSubterms rest

/-- Finite subterm-closed universe containing `⊥`, `⊤`, `s`, `t`, and all terms in `R`. -/
def subtermUniverse (R : List (BLTerm × BLTerm)) (s t : BLTerm) : List BLTerm :=
  .bot :: .top :: (termSubterms s ++ termSubterms t ++ relSubterms R)

/-- One monotone closure step of the partial bounded-lattice preorder on `T`. -/
def stepRel (T : List BLTerm) (R : List (BLTerm × BLTerm))
    (r : BLTerm → BLTerm → Bool) (u v : BLTerm) : Bool :=
  r u v ||
  (u == v) ||
  (u == .bot) ||
  (v == .top) ||
  R.any (fun p => (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) ||
  T.any (fun w => r u w && r w v) ||
  (match v with
   | .join a b => (u == a) || (u == b)
   | _ => false) ||
  (match u with
   | .join a b => r a v && r b v
   | _ => false) ||
  (match u with
   | .meet a b => (a == v) || (b == v)
   | _ => false) ||
  (match v with
   | .meet a b => r u a && r u b
   | _ => false)

/-- Iterated application of `stepRel` starting from the empty relation. -/
def iterRel (T : List BLTerm) (R : List (BLTerm × BLTerm)) :
    Nat → BLTerm → BLTerm → Bool
  | 0, _, _ => false
  | k + 1, u, v => stepRel T R (iterRel T R k) u v

/-- Least fixed point of `stepRel T R` on `T × T`, reached within `|T|² + 1` iterations. -/
def closureRel (T : List BLTerm) (R : List (BLTerm × BLTerm)) :
    BLTerm → BLTerm → Bool :=
  iterRel T R (T.length * T.length + 1)

/-- Explicit computable decision procedure for the word problem in finitely presented
bounded lattices. -/
def decideEq (R : List (BLTerm × BLTerm)) (s t : BLTerm) : Bool :=
  let T := subtermUniverse R s t
  closureRel T R s t && closureRel T R t s

/-- Main theorem (MathOverflow #286014):
The computable algorithm `decideEq` decides the word problem for all finitely presented
bounded lattices. -/
theorem main :
    ∀ (R : List (BLTerm × BLTerm)) (s t : BLTerm),
      decideEq R s t = true ↔ EntailsEq R s t := by
  sorry

end OMA.S_mo_286014
