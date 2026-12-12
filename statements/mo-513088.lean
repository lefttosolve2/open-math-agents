import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace OMA.S_mo_513088

/-- The central scalar embedding `R^x -> GL_d(R)` sending a unit `c` to `c * I_d`. -/
def scalarGL (d : ℕ) (R : Type) [CommRing R] :
    Rˣ →* Matrix.GeneralLinearGroup (Fin d) R :=
  Units.map (Matrix.scalar (Fin d)).toMonoidHom

/-- The normal subgroup of invertible scalar matrices `K^x * I_d` inside `GL_d(K)`. -/
def scalarSubgroup (d : ℕ) (K : Type) [CommRing K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin d) K) :=
  (scalarGL d K).range

instance scalarSubgroup_normal (d : ℕ) (K : Type) [CommRing K] :
    (scalarSubgroup d K).Normal :=
  ⟨fun _ ⟨c, hc⟩ g =>
    ⟨c,
      let hcomm : g * scalarGL d K c = scalarGL d K c * g :=
        Units.ext (Matrix.scalar_commute c.val (fun r => mul_comm c.val r) g.val).symm
      hc ▸ ((congrArg (· * g⁻¹) hcomm).trans (mul_inv_cancel_right (scalarGL d K c) g)).symm⟩⟩

/-- Points `PGL_d(K) = GL_d(K) / K^x` of the projective general linear group over a field `K`. -/
abbrev PGL (d : ℕ) (K : Type) [Field K] : Type :=
  Matrix.GeneralLinearGroup (Fin d) K ⧸ scalarSubgroup d K

/-- A representation `rho : PGL_d -> GL_n` of affine group schemes over `Z`, presented by its
functor of points on commutative rings (a natural group homomorphism `GL_d(R) -> GL_n(R)` that is
trivial on the central scalar subgroup `G_m(R) = R^x`). -/
structure PGLSchemeRep (d n : ℕ) : Type 1 where
  toHom : ∀ (R : Type) [CommRing R],
    Matrix.GeneralLinearGroup (Fin d) R →* Matrix.GeneralLinearGroup (Fin n) R
  map_ringHom : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Matrix.GeneralLinearGroup (Fin d) R),
    Matrix.GeneralLinearGroup.map φ (toHom R g) =
      toHom S (Matrix.GeneralLinearGroup.map φ g)
  map_scalar : ∀ (R : Type) [CommRing R] (c : Rˣ),
    toHom R (scalarGL d R c) = 1

/-- The induced group representation `rho_K : PGL_d(K) -> GL_n(K)` over a field `K`. -/
def PGLSchemeRep.evalPGL {d n : ℕ} (ρ : PGLSchemeRep d n) (K : Type) [Field K] :
    PGL d K →* Matrix.GeneralLinearGroup (Fin n) K :=
  QuotientGroup.lift (scalarSubgroup d K) (ρ.toHom K)
    (fun _ ⟨c, hc⟩ => hc ▸ ρ.map_scalar K c)

/-- A `K`-subspace `V` of `K^n` is invariant under `rho_K(H)` if `rho_K(g)(V) = V` for all
`g` in `H`. -/
def IsSubspaceInvariant {d n : ℕ} {K : Type} [Field K] (ρ : PGLSchemeRep d n)
    (H : Subgroup (PGL d K)) (V : Submodule K (Fin n → K)) : Prop :=
  ∀ g ∈ H, Submodule.map (Matrix.toLin' (ρ.evalPGL K g).val) V = V

/-- The `e`-fold iterate `x |-> x^(p^e)` of the `p`-th power Frobenius endomorphism of `K`. -/
def iterFrobenius (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : ℕ → (K →+* K)
  | 0 => RingHom.id K
  | e + 1 => (frobenius K p).comp (iterFrobenius K p e)

/-- The transpose-inverse automorphism `A |-> (A^T)^{-1}` of `GL_d(K)`. -/
def transposeInvGL (d : ℕ) (K : Type) [CommRing K] :
    Matrix.GeneralLinearGroup (Fin d) K →* Matrix.GeneralLinearGroup (Fin d) K where
  toFun g :=
    ⟨g.inv.transpose, g.val.transpose,
      (Matrix.transpose_mul g.val g.inv).symm.trans
        ((congrArg Matrix.transpose g.val_inv).trans Matrix.transpose_one),
      (Matrix.transpose_mul g.inv g.val).symm.trans
        ((congrArg Matrix.transpose g.inv_val).trans Matrix.transpose_one)⟩
  map_one' := Units.ext Matrix.transpose_one
  map_mul' a b := Units.ext
    ((congrArg Matrix.transpose (congrArg Units.inv (rfl : a * b = a * b))).trans
      (Matrix.transpose_mul b.inv a.inv))

/-- The standard split `p^e`-Frobenius endomorphism `[A] |-> [A^(p^e)]` of `PGL_d(K)`. -/
def splitFrobPGL (d : ℕ) (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ) :
    PGL d K →* PGL d K :=
  QuotientGroup.map (scalarSubgroup d K) (scalarSubgroup d K)
    (Matrix.GeneralLinearGroup.map (iterFrobenius K p e))
    (fun _ ⟨c, hc⟩ =>
      ⟨Units.map (iterFrobenius K p e).toMonoidHom c,
        hc ▸ Units.ext
          (Matrix.diagonal_map (f := iterFrobenius K p e)
            (RingHom.map_zero (iterFrobenius K p e))).symm⟩)

/-- The standard Steinberg-twisted `p^e`-Frobenius endomorphism `[A] |-> [(A^(p^e))^{-T}]` of
`PGL_d(K)`. -/
def unitaryFrobPGL (d : ℕ) (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ) :
    PGL d K →* PGL d K :=
  (QuotientGroup.map (scalarSubgroup d K) (scalarSubgroup d K) (transposeInvGL d K)
    (fun _ ⟨c, hc⟩ =>
      ⟨c⁻¹, hc ▸ Units.ext (Matrix.diagonal_transpose fun _ : Fin d => (c⁻¹).val).symm⟩)).comp
    (splitFrobPGL d K p e)

/-- By Steinberg's classification of Frobenius endomorphisms in type `A_{d-1}` together with the
Lang-Steinberg theorem over an algebraically closed field `K` of characteristic `p > 0`, the
Frobenius endomorphisms `F : PGL_{d, K} -> PGL_{d, K}` are precisely the `PGL_d(K)`-conjugates of
`splitFrobPGL d K p e` and `unitaryFrobPGL d K p e` for integers `e >= 1`. -/
def IsFrobeniusEndo {d : ℕ} {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (F : PGL d K →* PGL d K) : Prop :=
  ∃ (e : ℕ) (g : PGL d K), 1 ≤ e ∧
    ((∀ x : PGL d K, F (g * x * g⁻¹) = g * splitFrobPGL d K p e x * g⁻¹) ∨
     (∀ x : PGL d K, F (g * x * g⁻¹) = g * unitaryFrobPGL d K p e x * g⁻¹))

/-- Fixed-point subgroup `G^F` of an endomorphism `F : PGL_d(K) -> PGL_d(K)`. -/
def fixedPoints {d : ℕ} {K : Type} [Field K] (F : PGL d K →* PGL d K) : Subgroup (PGL d K) :=
  MonoidHom.eqLocus F (MonoidHom.id (PGL d K))

/-- The property of a representation `rho : PGL_d -> GL_n` in Theorem 0.6 of Larsen and Pink,
"Finite Subgroups of Algebraic Groups": for every algebraically closed field `K` and every finite
subgroup `Gamma <= PGL_d(K)`, if every `rho_K(Gamma)`-invariant subspace of `K^n` is
`rho_K(PGL_d(K))`-invariant, then `char K = p > 0` and `(G^F)^der <= Gamma <= G^F` for some
Frobenius endomorphism `F` of `G = PGL_{d, K}`. -/
def HasLarsenPinkProperty (d n : ℕ) (ρ : PGLSchemeRep d n) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (Γ : Subgroup (PGL d K)),
    Finite Γ →
    (∀ V : Submodule K (Fin n → K),
      IsSubspaceInvariant ρ Γ V → IsSubspaceInvariant ρ ⊤ V) →
    ∃ (p : ℕ) (hp : Fact p.Prime) (hc : CharP K p) (F : PGL d K →* PGL d K),
      @IsFrobeniusEndo d K _ p hp hc F ∧
      ⁅fixedPoints F, fixedPoints F⁆ ≤ Γ ∧
      Γ ≤ fixedPoints F

/-- The large-characteristic converse property for `rho : PGL_d -> GL_n`: there exists `P_0` such
that for every algebraically closed field `K` of prime characteristic `p > P_0`, every Frobenius
endomorphism `F` of `G = PGL_{d, K}`, and every subspace `V <= K^n`, if `V` is invariant under
`rho_K((G^F)^der)` then `V` is invariant under `rho_K(G)`. -/
def HasLargeCharConverse (d n : ℕ) (ρ : PGLSchemeRep d n) : Prop :=
  ∃ P₀ : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p],
    P₀ < p →
    ∀ (F : PGL d K →* PGL d K), IsFrobeniusEndo p F →
      ∀ V : Submodule K (Fin n → K),
        IsSubspaceInvariant ρ ⁅fixedPoints F, fixedPoints F⁆ V →
        IsSubspaceInvariant ρ ⊤ V

/-- Given Theorem 0.6 of Larsen and Pink for `PGL_d` (`d >= 2`), can the representation
`rho : PGL_d -> GL_n` over `Z` be chosen so that in sufficiently large characteristic, every
`rho_K((G^F)^der)`-invariant subspace of `K^n` is `rho_K(PGL_d(K))`-invariant for every
algebraically closed field `K` and every Frobenius endomorphism `F` of `G = PGL_{d, K}`? -/
theorem main :
    ∀ d : ℕ, 2 ≤ d →
      (∃ (n : ℕ) (ρ : PGLSchemeRep d n), HasLarsenPinkProperty d n ρ) →
      ∃ (n : ℕ) (ρ : PGLSchemeRep d n),
        HasLarsenPinkProperty d n ρ ∧ HasLargeCharConverse d n ρ := by
  sorry

end OMA.S_mo_513088
