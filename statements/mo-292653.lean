import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# MathOverflow 292653: Strict cohomological dimension of an extension of profinite groups

Asked by user44591 on MathOverflow (https://mathoverflow.net/questions/292653), concerning an
exercise in J.-P. Serre, *Galois Cohomology*, Chapter I, Section 3.3: if `G` is a profinite group,
`H` is a closed normal subgroup of `G`, and `p` is a prime with `cd_p(G / H) ≠ 0`, does the
inequality `scd_p(G) ≤ scd_p(G / H) + cd_p(H)` always hold?
-/

namespace OMA.S_mo_292653

/-- A topological group `G` is profinite when it is compact, Hausdorff, and totally disconnected. -/
def IsProfiniteGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G

/-- An additive abelian group `A` with a distributive `G`-action is a discrete `G`-module when
every element of `A` has an open stabilizer in `G` (equivalently, the action `G × A → A` is
continuous when `A` carries the discrete topology). -/
def IsDiscreteGModule (G : Type) [Group G] [TopologicalSpace G]
    (A : Type) [AddCommGroup A] [DistribMulAction G A] : Prop :=
  ∀ a : A, IsOpen {g : G | g • a = a}

/-- An additive abelian group `A` is a torsion group when every element has finite order. -/
def IsTorsionGroup (A : Type) [AddCommGroup A] : Prop :=
  ∀ a : A, ∃ m : ℕ, 0 < m ∧ m • a = 0

/-- An inhomogeneous `q`-cochain `f : G^q → A` is continuous with respect to the discrete topology
on `A` when every fiber is open in the product topology on `Fin q → G`. -/
def IsContCochain (G A : Type) [TopologicalSpace G] (q : ℕ) (f : (Fin q → G) → A) : Prop :=
  ∀ x : Fin q → G, IsOpen {y : Fin q → G | f y = f x}

/-- The `i`-th interior face map `(Fin (q + 1) → G) → (Fin q → G)` multiplying entries `i` and
`i + 1` in the inhomogeneous bar complex of `G`. -/
def faceTuple {G : Type} [Mul G] {q : ℕ} (i : Fin q) (x : Fin (q + 1) → G) (j : Fin q) : G :=
  if j.1 < i.1 then x j.castSucc
  else if j.1 = i.1 then x j.castSucc * x j.succ
  else x j.succ

/-- The standard inhomogeneous coboundary operator `d^q : C^q(G, A) → C^{q+1}(G, A)`. -/
def cochainDiff {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (q : ℕ) (f : (Fin q → G) → A) (x : Fin (q + 1) → G) : A :=
  x 0 • f (fun j => x j.succ) +
    (Finset.univ.sum fun i : Fin q => (-1 : ℤ) ^ (i.1 + 1) • f (faceTuple i x)) +
    (-1 : ℤ) ^ (q + 1) • f (fun j => x j.castSucc)

/-- An inhomogeneous `q`-cochain `f : G^q → A` is a continuous `q`-cocycle when `f` is continuous
and `d^q f = 0`. -/
def IsContCocycle (G A : Type) [Group G] [TopologicalSpace G]
    [AddCommGroup A] [DistribMulAction G A] (q : ℕ) (f : (Fin q → G) → A) : Prop :=
  IsContCochain G A q f ∧ cochainDiff q f = 0

/-- An inhomogeneous `q`-cochain `f : G^q → A` is a continuous `q`-coboundary when `f = 0` for
`q = 0`, and `f = d^{q-1} h` for some continuous `(q - 1)`-cochain `h` when `q ≥ 1`. -/
def IsContCoboundary (G A : Type) [Group G] [TopologicalSpace G]
    [AddCommGroup A] [DistribMulAction G A] : (q : ℕ) → ((Fin q → G) → A) → Prop
  | 0, f => f = 0
  | q + 1, f => ∃ h : (Fin q → G) → A, IsContCochain G A q h ∧ cochainDiff q h = f

/-- The `p`-primary component `H^q(G, A)(p)` of continuous degree-`q` cohomology vanishes: every
continuous `q`-cocycle annihilated modulo coboundaries by some power `p^k` is a continuous
`q`-coboundary. -/
def HasTrivialPPrimaryCohomology (p : ℕ) (G A : Type) [Group G] [TopologicalSpace G]
    [AddCommGroup A] [DistribMulAction G A] (q : ℕ) : Prop :=
  ∀ f : (Fin q → G) → A, IsContCocycle G A q f →
    (∃ k : ℕ, IsContCoboundary G A q ((p ^ k) • f)) → IsContCoboundary G A q f

/-- The cohomological dimension `cd_p(G) ∈ ℕ∞` of `G` at a prime `p`: the infimum of `n ∈ ℕ∞` such
that `H^q(G, A)(p) = 0` for every `q > n` and every discrete torsion `G`-module `A`. -/
noncomputable def cohomologicalDim (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : ℕ∞ :=
  sInf {n : ℕ∞ | ∀ q : ℕ, n < (q : ℕ∞) →
    ∀ (A : Type) [AddCommGroup A] [DistribMulAction G A],
      IsDiscreteGModule G A → IsTorsionGroup A → HasTrivialPPrimaryCohomology p G A q}

/-- The strict cohomological dimension `scd_p(G) ∈ ℕ∞` of `G` at a prime `p`: the infimum of
`n ∈ ℕ∞` such that `H^q(G, A)(p) = 0` for every `q > n` and every discrete `G`-module `A`. -/
noncomputable def strictCohomologicalDim (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : ℕ∞ :=
  sInf {n : ℕ∞ | ∀ q : ℕ, n < (q : ℕ∞) →
    ∀ (A : Type) [AddCommGroup A] [DistribMulAction G A],
      IsDiscreteGModule G A → HasTrivialPPrimaryCohomology p G A q}

/-- MathOverflow 292653: for every prime `p`, every profinite group `G`, and every closed normal
subgroup `H` of `G` with `cd_p(G / H) ≠ 0`, one has `scd_p(G) ≤ scd_p(G / H) + cd_p(H)`. -/
theorem main :
    ∀ p : ℕ, Nat.Prime p →
      ∀ (G : Type) [Group G] [TopologicalSpace G], IsProfiniteGroup G →
        ∀ (H : Subgroup G) [H.Normal], IsClosed (H : Set G) →
          cohomologicalDim p (G ⧸ H) ≠ 0 →
          strictCohomologicalDim p G ≤
            strictCohomologicalDim p (G ⧸ H) + cohomologicalDim p H := by
  sorry

end OMA.S_mo_292653
