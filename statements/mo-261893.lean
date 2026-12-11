import Mathlib

/-!
# Closedness of coadjoint orbits and smoothness of stabilizers in positive characteristic

Source: https://mathoverflow.net/questions/261893

Let `k` be a field of positive characteristic `p` equipped with a Hausdorff topological ring
structure (in particular, any non-archimedean local field of positive characteristic `p`), and let
`L` be a finite-dimensional nilpotent Lie algebra over `k` of nilpotence length `l < p`. For the
associated unipotent algebraic group `N = exp(L)` acting on `L` by the adjoint action
`Ad(exp(Y)) = exp(ad(Y))` and on `L* = Module.Dual k L` by the coadjoint action
`Ad*(exp(Y))(f) = f ∘ Ad(exp(-Y))`:

1. (Q1) Every coadjoint orbit `Ad*(N) · f` is closed in the Hausdorff vector-space topology on `L*`
   (induced by any `k`-linear isomorphism `L* ≃ₗ[k] (Fin d → k)`).
2. (Q2) Every scheme-theoretic stabilizer group `Stab_N(f)` of the coadjoint action is smooth over
   `k` (its coordinate ring `StabCoordRing l b f` satisfies `Algebra.Smooth k`).
-/

namespace OMA.S_mo_261893

/-- The adjoint action `Ad(exp(Y)) = ∑_{m < l} (m!)⁻¹ (ad Y)^m` of `N = exp(L)` on `L` for a
nilpotent Lie algebra `L` of nilpotence class `l < p`. -/
def expAd {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (l : ℕ) (Y : L) :
    Module.End k L :=
  ∑ m ∈ Finset.range l, ((m.factorial : k)⁻¹) • (LieAlgebra.ad k L Y) ^ m

/-- The coadjoint action `Ad*(exp(Y))(f) = f ∘ Ad(exp(-Y))` on `L* = Module.Dual k L`. -/
def coadjointAction {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (l : ℕ) (Y : L)
    (f : Module.Dual k L) : Module.Dual k L :=
  f.comp (expAd l (-Y))

/-- The coadjoint orbit `Ad*(N) · f ⊆ L*` of a linear functional `f : Module.Dual k L`. -/
def coadjointOrbit {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (l : ℕ)
    (f : Module.Dual k L) : Set (Module.Dual k L) :=
  Set.range (fun Y : L => coadjointAction l Y f)

/-- The universal adjoint operator `ad(∑_i X_i ⊗ b_i)` on `A^d ≅ A ⊗_k L`, where
`A = MvPolynomial (Fin d) k` is the coordinate ring of `N = exp(L) ≅ 𝔸^d_k` in a basis `b`. -/
noncomputable def univAd {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) :
    Module.End (MvPolynomial (Fin d) k) (Fin d → MvPolynomial (Fin d) k) where
  toFun v t :=
    ∑ i : Fin d, ∑ j : Fin d,
      MvPolynomial.X i * v j * MvPolynomial.C (b.repr ⁅b i, b j⁆ t)
  map_add' v w :=
    funext fun t =>
      (Finset.sum_congr rfl fun i _ =>
        (Finset.sum_congr rfl fun j _ =>
          Eq.trans (congrArg (· * MvPolynomial.C (b.repr ⁅b i, b j⁆ t))
            (mul_add (MvPolynomial.X i) (v j) (w j)))
            (add_mul _ _ _)).trans
          (Finset.sum_add_distrib)).trans
        Finset.sum_add_distrib
  map_smul' r v :=
    funext fun t =>
      (Finset.sum_congr rfl fun i _ =>
        (Finset.sum_congr rfl fun j _ =>
          Eq.trans (congrArg (· * MvPolynomial.C (b.repr ⁅b i, b j⁆ t))
            (mul_left_comm (MvPolynomial.X i) r (v j)))
            (mul_assoc r _ _)).trans
          (Finset.mul_sum Finset.univ _ r).symm).trans
        (Finset.mul_sum Finset.univ _ r).symm

/-- The universal inverse-adjoint operator `exp(-ad(∑_i X_i ⊗ b_i))` over
`A = MvPolynomial (Fin d) k`. -/
noncomputable def univExpAdNeg {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (l : ℕ) (b : Module.Basis (Fin d) k L) :
    Module.End (MvPolynomial (Fin d) k) (Fin d → MvPolynomial (Fin d) k) :=
  ∑ m ∈ Finset.range l,
    (MvPolynomial.C ((m.factorial : k)⁻¹) : MvPolynomial (Fin d) k) • (-univAd b) ^ m

/-- The `A`-linear extension of `f : Module.Dual k L` to `A^d ≅ A ⊗_k L` in basis `b`. -/
noncomputable def evalDual {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (f : Module.Dual k L)
    (v : Fin d → MvPolynomial (Fin d) k) : MvPolynomial (Fin d) k :=
  ∑ t : Fin d, v t * MvPolynomial.C (f (b t))

/-- The `j`-th defining polynomial of the scheme-theoretic coadjoint stabilizer `Stab_N(f)` in
`k[N] = MvPolynomial (Fin d) k`: `(Ad*(exp(Y_univ))(f) - f)(b_j)`. -/
noncomputable def stabPoly {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (l : ℕ) (b : Module.Basis (Fin d) k L) (f : Module.Dual k L) (j : Fin d) :
    MvPolynomial (Fin d) k :=
  evalDual b f (univExpAdNeg l b (Pi.single j 1)) - MvPolynomial.C (f (b j))

/-- The defining ideal of the scheme-theoretic stabilizer `Stab_N(f) ⊆ N ≅ 𝔸^d_k`. -/
noncomputable def stabIdeal {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (l : ℕ) (b : Module.Basis (Fin d) k L) (f : Module.Dual k L) :
    Ideal (MvPolynomial (Fin d) k) :=
  Ideal.span (Set.range (stabPoly l b f))

/-- The coordinate ring `k[Stab_N(f)] = MvPolynomial (Fin d) k ⧸ stabIdeal l b f` of the
scheme-theoretic coadjoint stabilizer. -/
abbrev StabCoordRing {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (l : ℕ) (b : Module.Basis (Fin d) k L) (f : Module.Dual k L) : Type :=
  MvPolynomial (Fin d) k ⧸ stabIdeal l b f

theorem main :
    ∀ (k L : Type) [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
      (p : ℕ) [CharP k p], 0 < p →
      ∀ [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (l : ℕ),
        l < p → LieModule.lowerCentralSeries k L L l = ⊥ →
        ∀ (d : ℕ) (b : Module.Basis (Fin d) k L) (f : Module.Dual k L),
          (∀ e : Module.Dual k L ≃ₗ[k] (Fin d → k), IsClosed (e '' coadjointOrbit l f)) ∧
          Algebra.Smooth k (StabCoordRing l b f) := by
  sorry

end OMA.S_mo_261893
