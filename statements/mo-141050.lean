import Mathlib

/-!
# Symmetric product and seminormality (curve case)

Source: https://mathoverflow.net/questions/141050

Let `d` be a positive integer. Is the `d`-th symmetric product of a nodal curve over a field `k`
seminormal?

Mathematical conventions:
- **Seminormal ring** (Swan 1980, Theorem 1.1; Stacks Project, Tag 0EUK): a commutative ring `R` is
  seminormal if `R` is reduced and for all `b, c ∈ R` with `b ^ 3 = c ^ 2`, there exists `a ∈ R`
  with `a ^ 2 = b` and `a ^ 3 = c`.
- **Nodal curve over a field `k`** (Stacks Project, Tag 0C46 / Tag 0C58): a curve `C` over `k`
  whose base change `C_{k̄}` to the algebraic closure `k̄ = AlgebraicClosure k` has at every closed
  point completed local ring `k̄`-algebra isomorphic to either `k̄[[t]]` (smooth point) or
  `k̄[[u, v]] / (u v)` (ordinary double point / node). For an affine open `Spec A ⊆ C` with
  `Algebra.FiniteType k A` and a maximal ideal `𝔪` of `k̄ ⊗_k A`, the `𝔪`-adic completion
  `AdicCompletion 𝔪 (k̄ ⊗_k A)` is canonically isomorphic to the completed local ring of
  `Spec (k̄ ⊗_k A)` at `𝔪`.
- **Symmetric product**: for any separated (hence quasi-projective) curve `C` over a field `k`,
  every `S_d`-orbit in `C^d` lies in `U^d` for an affine open `U = Spec A ⊆ C`, so `Sym^d(C)` is
  covered by the affine opens `U^d / S_d = Spec ((A^{\otimes_k d})^{S_d})`. Since seminormality of
  a scheme is local on an affine open cover (Stacks Project, Tag 0EUT), `Sym^d(C)` is seminormal
  iff the `S_d`-invariant subalgebra `(A^{\otimes_k d})^{S_d}` is seminormal for every affine nodal
  curve `Spec A` over `k`.
-/

namespace OMA.S_mo_141050

/-- Swan's characterization of a seminormal commutative ring (Stacks Project, Tag 0EUK). -/
def IsSeminormal (R : Type*) [CommRing R] : Prop :=
  IsReduced R ∧ ∀ b c : R, b ^ 3 = c ^ 2 → ∃ a : R, a ^ 2 = b ∧ a ^ 3 = c

/-- The `d`-fold tensor power `A^{\otimes_k d}`, the coordinate ring of `(Spec A)^d`. -/
abbrev TensorPower (k A : Type*) [Field k] [CommRing A] [Algebra k A] (d : ℕ) :=
  PiTensorProduct k (fun _ : Fin d => A)

/-- The `S_d`-invariant subalgebra `(A^{\otimes_k d})^{S_d}`, the coordinate ring of the `d`-th
symmetric product `Sym^d(Spec A) = (Spec A)^d / S_d`. -/
noncomputable def symPowerRing (k A : Type*) [Field k] [CommRing A] [Algebra k A] (d : ℕ) :
    Subalgebra k (TensorPower k A d) where
  carrier := {x | ∀ σ : Equiv.Perm (Fin d),
    PiTensorProduct.reindex k (fun _ : Fin d => A) σ x = x}
  add_mem' hx hy σ := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx σ) (hy σ))
  algebraMap_mem' c σ :=
    (Algebra.algebraMap_eq_smul_one (R := k) (A := TensorPower k A d) c).symm ▸
    (map_smul (PiTensorProduct.reindex k (fun _ : Fin d => A) σ) c (1 : TensorPower k A d)).trans
      (congrArg (c • ·) (PiTensorProduct.reindex_tprod σ (1 : Fin d → A)))
  mul_mem' {x y} hx hy σ :=
    let e := PiTensorProduct.reindex k (fun _ : Fin d => A) σ
    have hmul : ∀ u v : TensorPower k A d, e (u * v) = e u * e v := fun u v =>
      PiTensorProduct.induction_on u
        (fun r₁ f => PiTensorProduct.induction_on v
          (fun r₂ g =>
            (congrArg e (smul_mul_assoc r₁ (PiTensorProduct.tprod k f) _)).trans <|
            (map_smul e r₁ _).trans <|
            (congrArg (r₁ • ·)
              ((congrArg e (mul_smul_comm r₂ _ _)).trans <|
               (map_smul e r₂ _).trans <|
               congrArg (r₂ • ·)
                 ((congrArg e (PiTensorProduct.tprod_mul_tprod f g)).trans <|
                  (PiTensorProduct.reindex_tprod σ (f * g)).trans
                    (PiTensorProduct.tprod_mul_tprod (fun i => f (σ.symm i))
                      (fun i => g (σ.symm i))).symm))).trans <|
            (congrArg (r₁ • ·)
              (mul_smul_comm r₂ (PiTensorProduct.tprod k (fun i => f (σ.symm i)))
                (PiTensorProduct.tprod k (fun i => g (σ.symm i)))).symm).trans <|
            (smul_mul_assoc r₁ (PiTensorProduct.tprod k (fun i => f (σ.symm i)))
              (r₂ • PiTensorProduct.tprod k (fun i => g (σ.symm i)))).symm.trans <|
            congrArg₂ (· * ·)
              ((congrArg (r₁ • ·) (PiTensorProduct.reindex_tprod σ f).symm).trans
                (map_smul e r₁ (PiTensorProduct.tprod k f)).symm)
              ((congrArg (r₂ • ·) (PiTensorProduct.reindex_tprod σ g).symm).trans
                (map_smul e r₂ (PiTensorProduct.tprod k g)).symm))
          (fun v₁ v₂ hv₁ hv₂ =>
            (congrArg e (mul_add _ v₁ v₂)).trans <|
            (map_add e _ _).trans <|
            (congrArg₂ (· + ·) hv₁ hv₂).trans <|
            (mul_add _ (e v₁) (e v₂)).symm.trans
              (congrArg (_ * ·) (map_add e v₁ v₂).symm)))
        (fun u₁ u₂ hu₁ hu₂ =>
          (congrArg e (add_mul u₁ u₂ v)).trans <|
          (map_add e _ _).trans <|
          (congrArg₂ (· + ·) hu₁ hu₂).trans <|
          (add_mul (e u₁) (e u₂) (e v)).symm.trans
            (congrArg (· * e v) (map_add e u₁ u₂).symm))
    (hmul x y).trans (congrArg₂ (· * ·) (hx σ) (hy σ))

/-- Formal power series ring `K[[t]]`, the completed local ring of a smooth point of a curve over
an algebraically closed field `K`. -/
abbrev SmoothPointRing (K : Type*) [Field K] :=
  PowerSeries K

/-- Quotient `K[[u, v]] / (u * v)`, the completed local ring of an ordinary double point (node) of
a curve over an algebraically closed field `K`. -/
abbrev NodePointRing (K : Type*) [Field K] :=
  MvPowerSeries (Fin 2) K ⧸
    Ideal.span ({MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)} :
      Set (MvPowerSeries (Fin 2) K))

/-- A finitely generated `k`-algebra `A` is the coordinate ring of an affine nodal curve over `k`
(Stacks Project, Tag 0C58) if, after base change to `K = AlgebraicClosure k`, the `𝔪`-adic
completion of `K ⊗_k A` at every maximal ideal `𝔪` is `K`-algebra isomorphic to either `K[[t]]`
(smooth point) or `K[[u, v]] / (u * v)` (ordinary node). -/
def IsAffineNodalCurve (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop :=
  let K := AlgebraicClosure k
  ∀ 𝔪 : Ideal (TensorProduct k K A), 𝔪.IsMaximal →
    Nonempty (AdicCompletion 𝔪 (TensorProduct k K A) ≃ₐ[K] SmoothPointRing K) ∨
    Nonempty (AdicCompletion 𝔪 (TensorProduct k K A) ≃ₐ[K] NodePointRing K)

universe u

theorem main :
    ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A],
      IsAffineNodalCurve k A →
      ∀ d : ℕ, 0 < d →
        IsSeminormal (symPowerRing k A d) := by
  sorry

end OMA.S_mo_141050
