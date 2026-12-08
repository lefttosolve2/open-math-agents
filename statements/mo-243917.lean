import Mathlib

/-!
# Is there an integral simple fusion ring of multiplicity one and Frobenius type? (obvious excepted)

Source: https://mathoverflow.net/questions/243917
Credit: @bufoproover

Does there exist an integral simple fusion ring of multiplicity one and
Frobenius type other than the representation rings of cyclic groups of prime
order, up to isomorphism preserving the distinguished basis?

The distinguished basis of the complex algebra has rank r and is indexed by
`Fin r`, from 0 through r − 1. The index `u` denotes the unit basis element,
called h₁ in the source. All basis indices and sums range over the entire basis.
The natural number `N i j k` is the coefficient of the k-th basis element in
the product of the i-th and j-th basis elements. The unit rules, associativity,
and both Frobenius–Perron reciprocity identities hold. The duality is an
involution, and `dual i` is the unique j for which `N i j u` is positive.
Multiplicity one means that every coefficient is either 0 or 1.

The Frobenius–Perron character is the unique positive unital star
homomorphism to ℂ. Integrality means that its basis values are positive natural
numbers `d i`. These values send the unit to 1, agree on dual pairs, and
satisfy the multiplication equations. Frobenius type means that each `d i`
divides the sum of the squares of all basis values.

Simplicity means that r > 1 and any subset of the basis containing the unit
and closed under duality and the support of multiplication is either the unit
singleton or the whole basis. The excluded rings are precisely those whose
bases can be relabelled by `ZMod p` for a prime p, with unit 0, duality given by
negation, and basis multiplication given by addition modulo p. There is no
upper bound on rank and no assumption of categorifiability.
-/

namespace OMA.S_mo_243917

open scoped BigOperators

def IsFusionTable {r : ℕ} (u : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) : Prop :=
  (∀ i j, N u i j = (if i = j then 1 else 0) ∧
    N i u j = (if i = j then 1 else 0)) ∧
  Function.Involutive dual ∧
  (∀ i j, 0 < N i j u ↔ j = dual i) ∧
  (∀ i j k t, (∑ s : Fin r, N i j s * N s k t) =
    (∑ s : Fin r, N j k s * N i s t)) ∧
  (∀ i j k, N i j k = N (dual i) k j ∧ N i j k = N k (dual j) i)

def IsSimpleFusionTable {r : ℕ} (u : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) : Prop :=
  1 < r ∧
  ∀ S : Set (Fin r), u ∈ S →
    (∀ i, i ∈ S → dual i ∈ S) →
    (∀ i j k, i ∈ S → j ∈ S → 0 < N i j k → k ∈ S) →
    S = {u} ∨ S = Set.univ

def IsIntegralFPDimension {r : ℕ} (u : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) (d : Fin r → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧
  d u = 1 ∧
  (∀ i, d (dual i) = d i) ∧
  (∀ i j, d i * d j = ∑ k : Fin r, N i j k * d k)

def IsPrimeCyclicTable {r : ℕ} (u : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧
    ∃ e : Fin r ≃ ZMod p,
      e u = 0 ∧
      (∀ i, e (dual i) = -(e i)) ∧
      (∀ i j k, N i j k = (if e i + e j = e k then 1 else 0))

theorem main :
    ∃ (r : ℕ) (u : Fin r) (dual : Fin r → Fin r)
      (N : Fin r → Fin r → Fin r → ℕ) (d : Fin r → ℕ),
      IsFusionTable u dual N ∧
      IsSimpleFusionTable u dual N ∧
      (∀ i j k, N i j k ≤ 1) ∧
      IsIntegralFPDimension u dual N d ∧
      (∀ i, d i ∣ (∑ j : Fin r, (d j) ^ 2)) ∧
      ¬ IsPrimeCyclicTable u dual N := by
  sorry

end OMA.S_mo_243917
