import Mathlib

/-!
# Parametrization of indecomposable modules via quiver varieties

Source: https://mathoverflow.net/questions/481999

Let `k` be an algebraically closed field, `Q` a finite quiver without oriented cycles, and `α` a
dimension vector for `Q`. Does there always exist a finite collection of affine varieties
`V_1, ..., V_n` over `k` with coordinate rings `k[V_i]` and matrices `A_f` over `k[V_i]` for each
arrow `f` of `Q` such that evaluating the matrices `A_f` at points `x ∈ V_i` yields every
indecomposable `kQ`-module (quiver representation) with dimension vector `α`, up to isomorphism,
exactly once?
-/

namespace OMA.S_mo_481999

/-- A finite quiver `Q = (Q_0, Q_1, src, tgt)` (allowing parallel arrows). -/
structure FiniteQuiver where
  Vertex : Type
  Arrow : Type
  instFintypeVertex : Fintype Vertex
  instFintypeArrow : Fintype Arrow
  src : Arrow → Vertex
  tgt : Arrow → Vertex

instance (Q : FiniteQuiver) : Fintype Q.Vertex := Q.instFintypeVertex
instance (Q : FiniteQuiver) : Fintype Q.Arrow := Q.instFintypeArrow

/-- A quiver has no oriented cycles if it admits no nonempty closed directed walk. -/
def HasNoOrientedCycles (Q : FiniteQuiver) : Prop :=
  ¬ ∃ (m : ℕ) (e : Fin (m + 1) → Q.Arrow),
      ∀ i : Fin (m + 1),
        Q.tgt (e i) = Q.src (e ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)

/-- A point of the representation space `m^α(Q)` over `k`: for each arrow `f : u → v`, an
`α(v) × α(u)` matrix over `k` representing a `k`-linear map `k^{α(u)} → k^{α(v)}`. -/
abbrev QuiverRep (k : Type*) (Q : FiniteQuiver) (α : Q.Vertex → ℕ) : Type _ :=
  ∀ f : Q.Arrow, Matrix (Fin (α (Q.tgt f))) (Fin (α (Q.src f))) k

/-- Isomorphism of `k`-representations of `Q` with dimension vector `α`, i.e. belonging to the
same orbit of the canonical base-change group `G = ∏_v GL_{α(v)}(k)` on `m^α(Q)`. -/
def QuiverRepIso {k : Type*} [CommRing k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (M N : QuiverRep k Q α) : Prop :=
  ∃ g : ∀ v : Q.Vertex, (Matrix (Fin (α v)) (Fin (α v)) k)ˣ,
    ∀ f : Q.Arrow, (g (Q.tgt f)).val * M f = N f * (g (Q.src f)).val

/-- A representation `M ∈ m^α(Q)` is indecomposable if it is nonzero and admits no decomposition
`k^{α(v)} = U_v ⊕ W_v` into two nonzero `Q`-invariant submodule families. -/
def IsIndecomposableRep {k : Type*} [Field k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (M : QuiverRep k Q α) : Prop :=
  (∃ v : Q.Vertex, 0 < α v) ∧
  ¬ ∃ U W : ∀ v : Q.Vertex, Submodule k (Fin (α v) → k),
      (∀ v : Q.Vertex, IsCompl (U v) (W v)) ∧
      (∃ v : Q.Vertex, U v ≠ ⊥) ∧
      (∃ v : Q.Vertex, W v ≠ ⊥) ∧
      (∀ (f : Q.Arrow) (x : Fin (α (Q.src f)) → k),
        x ∈ U (Q.src f) → Matrix.mulVec (M f) x ∈ U (Q.tgt f)) ∧
      (∀ (f : Q.Arrow) (x : Fin (α (Q.src f)) → k),
        x ∈ W (Q.src f) → Matrix.mulVec (M f) x ∈ W (Q.tgt f))

/-- An affine variety `V_i` over an algebraically closed field `k` (specified by its finitely
generated reduced coordinate ring `R = k[V_i]`, whose `k`-points are `R →ₐ[k] k`) equipped with
a matrix `mat f` over `k[V_i]` for each arrow `f` of `Q`. -/
structure AffineRepFamily (k : Type) [Field k] (Q : FiniteQuiver) (α : Q.Vertex → ℕ) where
  Coord : Type
  instCommRing : CommRing Coord
  instAlgebra : Algebra k Coord
  instFiniteType : Algebra.FiniteType k Coord
  instIsReduced : IsReduced Coord
  mat : ∀ f : Q.Arrow, Matrix (Fin (α (Q.tgt f))) (Fin (α (Q.src f))) Coord

instance {k : Type} [Field k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (F : AffineRepFamily k Q α) : CommRing F.Coord := F.instCommRing

instance {k : Type} [Field k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (F : AffineRepFamily k Q α) : Algebra k F.Coord := F.instAlgebra

instance {k : Type} [Field k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (F : AffineRepFamily k Q α) : Algebra.FiniteType k F.Coord := F.instFiniteType

instance {k : Type} [Field k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (F : AffineRepFamily k Q α) : IsReduced F.Coord := F.instIsReduced

/-- A `k`-point `x ∈ V_i` of the affine variety with coordinate ring `k[V_i]`. -/
abbrev AffinePoint {k : Type} [Field k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (F : AffineRepFamily k Q α) : Type :=
  F.Coord →ₐ[k] k

/-- The `k`-representation of `Q` with matrix `A_f(x)` at each arrow `f`, obtained by evaluating
an algebraic matrix family `F` at a point `x ∈ V_i`. -/
def AffineRepFamily.eval {k : Type} [Field k] {Q : FiniteQuiver} {α : Q.Vertex → ℕ}
    (F : AffineRepFamily k Q α) (x : AffinePoint F) : QuiverRep k Q α :=
  fun f => (F.mat f).map x

/-- Does every acyclic finite quiver `Q` and dimension vector `α` over an algebraically closed
field `k` admit finitely many affine varieties `V_1, ..., V_n` with matrices `A_f` over `k[V_i]`
producing every indecomposable `kQ`-module of dimension vector `α`, up to isomorphism,
exactly once? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (Q : FiniteQuiver),
      HasNoOrientedCycles Q →
      ∀ α : Q.Vertex → ℕ,
        ∃ (n : ℕ) (F : Fin n → AffineRepFamily k Q α),
          (∀ (i : Fin n) (x : AffinePoint (F i)), IsIndecomposableRep ((F i).eval x)) ∧
          (∀ M : QuiverRep k Q α, IsIndecomposableRep M →
            ∃ (i : Fin n) (x : AffinePoint (F i)), QuiverRepIso ((F i).eval x) M) ∧
          (∀ (p q : Σ i : Fin n, AffinePoint (F i)),
            QuiverRepIso ((F p.1).eval p.2) ((F q.1).eval q.2) → p = q) := by
  sorry

end OMA.S_mo_481999
