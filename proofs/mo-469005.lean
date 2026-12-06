import OMAStatements.S_mo_469005

/-!
# Proof of MathOverflow 469005 (part c)

Let `O_K := integralClosure ℤ_[p] K`, `O_L := integralClosure ℤ_[p] L`, and
`R' := O_K ⊗[ℤ_[p]] O_L` mapped into `K ⊗[ℚ_[p]] L` via `integerTensorMap p K L`.
- Every element of `R'` is integral over `ℤ_[p]`, being a finite sum of products of images of
  `O_K` and `O_L`. For each `i`, composing `integerTensorMap p K L` with evaluation at `i` after `e`
  factors through `integralClosure ℤ_[p] (E i)`. Hence any monic polynomial over `R'` vanishing on
  `z` pushes forward to a monic polynomial over `integralClosure ℤ_[p] (E i)` vanishing on `e z i`,
  making `e z i` integral over `ℤ_[p]` by transitivity.
- Conversely, if every `e z i` is integral over `ℤ_[p]`, the product of monic annihilating
  polynomials over `ℤ_[p]` for all `i : ι` (using `Finite ι`) annihilates `e z`, hence `z`, and
  maps to a monic polynomial over `R'` annihilating `z`.
-/

open scoped TensorProduct

namespace OMA.S_mo_469005_proof

open OMA.S_mo_469005

private lemma isScalarTower_zp_qp_tensor (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    IsScalarTower ℤ_[p] ℚ_[p] (K ⊗[ℚ_[p]] L) := by
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  have h : algebraMap ℤ_[p] K r = algebraMap ℚ_[p] K (algebraMap ℤ_[p] ℚ_[p] r) :=
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K r
  change algebraMap ℤ_[p] K r ⊗ₜ[ℚ_[p]] (1 : L) =
    (algebraMap ℚ_[p] K (algebraMap ℤ_[p] ℚ_[p] r)) ⊗ₜ[ℚ_[p]] (1 : L)
  rw [h]

private noncomputable def equivOverZp (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L]
    (ι : Type) (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra ℚ_[p] (E i)] [∀ i, Algebra ℤ_[p] (E i)]
    [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (E i)]
    (e : K ⊗[ℚ_[p]] L ≃ₐ[ℚ_[p]] (∀ i, E i)) :
    K ⊗[ℚ_[p]] L ≃ₐ[ℤ_[p]] (∀ i, E i) where
  toEquiv := e.toEquiv
  map_mul' := e.map_mul
  map_add' := e.map_add
  commutes' r := by
    have := isScalarTower_zp_qp_tensor p K L
    change e (algebraMap ℤ_[p] (K ⊗[ℚ_[p]] L) r) = algebraMap ℤ_[p] (∀ i, E i) r
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (K ⊗[ℚ_[p]] L) r, e.commutes]
    ext i
    exact (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (E i) r).symm

private lemma tensor_integers_isIntegral (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L]
    (x : integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :
    IsIntegral ℤ_[p] x := by
  induction x using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | tmul a b =>
    let inclL : integralClosure ℤ_[p] K →ₐ[ℤ_[p]]
        integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L :=
      Algebra.TensorProduct.includeLeft
    let inclR : integralClosure ℤ_[p] L →ₐ[ℤ_[p]]
        integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L :=
      Algebra.TensorProduct.includeRight
    have ha : IsIntegral ℤ_[p] (inclL a) := (integralClosure.isIntegral a).map inclL
    have hb : IsIntegral ℤ_[p] (inclR b) := (integralClosure.isIntegral b).map inclR
    have hmul : inclL a * inclR b = a ⊗ₜ[ℤ_[p]] b := by
      simp [inclL, inclR, Algebra.TensorProduct.tmul_mul_tmul]
    rw [← hmul]
    exact ha.mul hb
  | add x y hx hy => exact hx.add hy

private lemma integral_iff_components (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L]
    (ι : Type) [Finite ι] (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra ℚ_[p] (E i)] [∀ i, Algebra ℤ_[p] (E i)]
    [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (E i)]
    (e : K ⊗[ℚ_[p]] L ≃ₐ[ℚ_[p]] (∀ i, E i)) :
    ∀ z : K ⊗[ℚ_[p]] L,
      @IsIntegral (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L)
        _ _ ((integerTensorMap p K L).toRingHom.toAlgebra) z ↔
        ∀ i, IsIntegral ℤ_[p] (e z i) := by
  intro z
  let eZ : K ⊗[ℚ_[p]] L ≃ₐ[ℤ_[p]] (∀ i, E i) := equivOverZp p K L ι E e
  constructor
  · rintro ⟨P, hPmonic, hPeval⟩ i
    let ψ : K ⊗[ℚ_[p]] L →ₐ[ℤ_[p]] E i := (Pi.evalAlgHom ℤ_[p] E i).comp eZ.toAlgHom
    let φ : integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L →ₐ[ℤ_[p]] E i :=
      ψ.comp (integerTensorMap p K L)
    have hφ : ∀ x, IsIntegral ℤ_[p] (φ x) := fun x =>
      (tensor_integers_isIntegral p K L x).map φ
    let φ₀ : integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L →+*
        integralClosure ℤ_[p] (E i) :=
      φ.toRingHom.codRestrict (integralClosure ℤ_[p] (E i)) hφ
    let P₀ : Polynomial (integralClosure ℤ_[p] (E i)) := P.map φ₀
    have hP₀monic : P₀.Monic := hPmonic.map φ₀
    have hcomp : (integralClosure ℤ_[p] (E i)).subtype.comp φ₀ = φ.toRingHom := rfl
    have hP₀eval : Polynomial.aeval (e z i) P₀ = 0 := by
      change Polynomial.eval₂ (integralClosure ℤ_[p] (E i)).subtype (e z i) (P.map φ₀) = 0
      rw [Polynomial.eval₂_map, hcomp]
      have hψeval : ψ.toRingHom (Polynomial.eval₂ (integerTensorMap p K L).toRingHom z P) = 0 := by
        have hPeval' : Polynomial.eval₂ (integerTensorMap p K L).toRingHom z P = 0 := hPeval
        rw [hPeval', map_zero]
      rw [Polynomial.hom_eval₂] at hψeval
      exact hψeval
    have hOi : IsIntegral (integralClosure ℤ_[p] (E i)) (e z i) := ⟨P₀, hP₀monic, hP₀eval⟩
    exact isIntegral_trans (R := ℤ_[p]) (A := integralClosure ℤ_[p] (E i)) (B := E i) (e z i) hOi
  · intro hi
    letI : Fintype ι := Fintype.ofFinite ι
    choose P hPmonic hPeval using hi
    let Q : Polynomial ℤ_[p] := ∏ i : ι, P i
    have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hPmonic i)
    have hQeval_e : Polynomial.aeval (eZ z) Q = 0 := by
      ext i
      rw [Pi.zero_apply]
      change (Pi.evalAlgHom ℤ_[p] E i) (Polynomial.aeval (eZ z) Q) = 0
      rw [← Polynomial.aeval_algHom_apply]
      change Polynomial.aeval (e z i) Q = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hPeval i)
    have hQeval : Polynomial.aeval z Q = 0 := by
      apply eZ.injective
      rw [map_zero]
      change eZ.toAlgHom (Polynomial.aeval z Q) = 0
      rw [← Polynomial.aeval_algHom_apply eZ.toAlgHom z Q]
      exact hQeval_e
    let Q' : Polynomial (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :=
      Q.map (algebraMap ℤ_[p] _)
    refine ⟨Q', hQmonic.map _, ?_⟩
    change Polynomial.eval₂ (integerTensorMap p K L).toRingHom z (Q.map (algebraMap ℤ_[p] _)) = 0
    rw [Polynomial.eval₂_map]
    have hring : (integerTensorMap p K L).toRingHom.comp
        (algebraMap ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)) =
        algebraMap ℤ_[p] (K ⊗[ℚ_[p]] L) := by
      ext r
      exact (integerTensorMap p K L).commutes r
    rw [hring]
    exact hQeval

end OMA.S_mo_469005_proof

open OMA.S_mo_469005_proof in
theorem OMA.solution : type_of% @OMA.S_mo_469005.main :=
  fun p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e =>
    integral_iff_components p K L ι E e
