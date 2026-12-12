import Mathlib

/-!
# Minimum circuit bases for 3-uniform hypergraphs

Source: https://mathoverflow.net/questions/353013
Question by anthony mann on MathOverflow (CC BY-SA). Lean formulation by @JohnnyHBomb.

This is the general algorithmic question in the second part, in the
affirmative direction. The post also asks for references and possible
extra restrictions, without prescribing any particular restricted class.

Index vertices and edges separately. Edges are distinct triples. A circuit
is any binary incidence-kernel vector, including the zero vector. The
objective sums Hamming weights, counting a repeated use of an edge once
per basis vector containing it.

Input consists of the two sizes in unary, each terminated by a zero bit,
then the incidence matrix one edge at a time. Its length is
n + m + 2 + n*m, polynomially equivalent to n+m. Output is a similarly
terminated basis size followed by the binary basis vectors. Thus the
empty basis also has an encoding. Only valid inputs require a result.

Use a single deterministic polynomial-time machine for all sizes. Require
finite alphabets on every stack explicitly. No particular tie breaking or
choice of edge or vertex order is assumed.
-/

namespace OMA.S_mo_353013

structure Instance where
  n : ℕ
  m : ℕ
  edge : Fin m → Finset (Fin n)
  triple : ∀ j, (edge j).card = 3
  distinct : Function.Injective edge

def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

def inputBits (H : Instance) : List Bool :=
  unary H.n ++ unary H.m ++
    (List.ofFn fun j : Fin H.m =>
      List.ofFn fun i : Fin H.n => decide (i ∈ H.edge j)).flatten

def Circuit (H : Instance) (x : Fin H.m → ZMod 2) : Prop :=
  ∀ i : Fin H.n, (∑ j : Fin H.m, if i ∈ H.edge j then x j else 0) = 0

def CircuitBasis (H : Instance) {k : ℕ} (b : Fin k → Fin H.m → ZMod 2) : Prop :=
  LinearIndependent (ZMod 2) b ∧
    ∀ x, Circuit H x ↔ x ∈ Submodule.span (ZMod 2) (Set.range b)

def totalWeight {k m : ℕ} (b : Fin k → Fin m → ZMod 2) : ℕ :=
  ∑ i : Fin k, (Finset.univ.filter fun j => b i j ≠ 0).card

def outputBits {k m : ℕ} (b : Fin k → Fin m → ZMod 2) : List Bool :=
  unary k ++ (List.ofFn fun i : Fin k =>
    List.ofFn fun j : Fin m => decide (b i j ≠ 0)).flatten

def Optimal (H : Instance) (out : List Bool) : Prop :=
  ∃ (k : ℕ) (b : Fin k → Fin H.m → ZMod 2), out = outputBits b ∧ CircuitBasis H b ∧
    ∀ (l : ℕ) (c : Fin l → Fin H.m → ZMod 2), CircuitBasis H c → totalWeight b ≤ totalWeight c

theorem main :
    ∃ f : Instance → List Bool,
      (∃ M : Turing.TM2ComputableInPolyTime inputBits id f,
        ∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
      ∀ H, Optimal H (f H) := by
  sorry

end OMA.S_mo_353013
