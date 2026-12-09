import OMAStatements.S_mo_365938
import Mathlib

open AlgebraicGeometry CategoryTheory Limits TensorProduct

namespace OMA_Helpers

lemma not_conn_of_chars {T : Type} [CommRing T] (e : T) (he : IsIdempotentElem e)
    (χ₁ χ₂ : T →+* ℂ) (h1 : χ₁ e = 1) (h2 : χ₂ e = 0) : ¬ ConnectedSpace (PrimeSpectrum T) := by
  intro hc
  have hcl : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum T)) :=
    PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1 - e)
      (by rw [mul_sub, mul_one, he.eq, sub_self]) (by ring)
  rcases isClopen_iff.mp hcl with h | h
  · have : PrimeSpectrum.comap χ₁ ⟨⊥, Ideal.isPrime_bot⟩ ∈ (PrimeSpectrum.basicOpen e : Set _) := by
      show e ∉ (Ideal.comap χ₁ ⊥)
      simp [h1]
    rw [h] at this
    exact this
  · have h3 : PrimeSpectrum.comap χ₂ ⟨⊥, Ideal.isPrime_bot⟩ ∈ (PrimeSpectrum.basicOpen e : Set _) := by
      rw [h]; trivial
    have h4 : e ∉ Ideal.comap χ₂ ⊥ := h3
    simp [h2] at h4

lemma disc {R T : Type} [CommRing R] [CommRing T] (a : R →+* ℂ) (b : R →+* T) (x : R) (u : T)
    (hx : a x = 1) (hu : u * u = b x) (χ₁ χ₂ : T →+* ℂ) (c1 : χ₁.comp b = a)
    (c2 : χ₂.comp b = a) (h1 : χ₁ u = 1) (h2 : χ₂ u = -1) :
    ¬ ConnectedSpace (pullback (C := Scheme) (Spec.map (CommRingCat.ofHom a))
      (Spec.map (CommRingCat.ofHom b))) := by
  let _ : Algebra R ℂ := a.toAlgebra
  let _ : Algebra R T := b.toAlgebra
  intro hc
  let iso : pullback (C := Scheme) (Spec.map (CommRingCat.ofHom a))
      (Spec.map (CommRingCat.ofHom b)) ≅ Spec (CommRingCat.of (ℂ ⊗[R] T)) :=
    pullbackSpecIso R ℂ T
  have hconn : ConnectedSpace (PrimeSpectrum (ℂ ⊗[R] T)) :=
    (Scheme.homeoOfIso iso).surjective.connectedSpace (Scheme.homeoOfIso iso).continuous
  let χ₁' : T →ₐ[R] ℂ := { χ₁ with commutes' := fun r => RingHom.congr_fun c1 r }
  let χ₂' : T →ₐ[R] ℂ := { χ₂ with commutes' := fun r => RingHom.congr_fun c2 r }
  let ρ₁ : ℂ ⊗[R] T →ₐ[R] ℂ := Algebra.TensorProduct.productMap (AlgHom.id R ℂ) χ₁'
  let ρ₂ : ℂ ⊗[R] T →ₐ[R] ℂ := Algebra.TensorProduct.productMap (AlgHom.id R ℂ) χ₂'
  set U : ℂ ⊗[R] T := (1 : ℂ) ⊗ₜ[R] u with hUdef
  set c : ℂ ⊗[R] T := (1 / 2 : ℂ) ⊗ₜ[R] (1 : T) with hcdef
  have hU : U * U = 1 := by
    have h5 : U * U = (1 : ℂ) ⊗ₜ[R] (algebraMap R T x) := by
      rw [hUdef, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hu]
      rfl
    rw [h5, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    have : algebraMap R ℂ x = 1 := hx
    rw [this]
    rfl
  have hc2 : c + c = 1 := by
    rw [hcdef, ← TensorProduct.add_tmul]
    have : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    rw [this]
    rfl
  set e : ℂ ⊗[R] T := c * (1 + U) with hedef
  have he : IsIdempotentElem e := by
    show e * e = e
    rw [hedef]
    linear_combination (c * (1 + U)) * hc2 + c ^ 2 * hU
  have hρ1 : ρ₁ e = 1 := by
    simp [hedef, hcdef, hUdef, ρ₁, Algebra.TensorProduct.productMap_apply_tmul, χ₁', h1]
    norm_num
  have hρ2 : ρ₂ e = 0 := by
    simp [hedef, hcdef, hUdef, ρ₂, Algebra.TensorProduct.productMap_apply_tmul, χ₂', h2]
  exact not_conn_of_chars e he ρ₁.toRingHom ρ₂.toRingHom hρ1 hρ2 hconn

end OMA_Helpers

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_365938.main := by
  intro H
  let ψ : ℂ[X] →+* ℂ := (Polynomial.aeval (1 : ℂ)).toRingHom
  let φ : ℂ[X] →+* ℂ[X] := (Polynomial.aeval (Polynomial.X ^ 2 : ℂ[X])).toRingHom
  let χ₁ : ℂ[X] →+* ℂ := (Polynomial.aeval (1 : ℂ)).toRingHom
  let χ₂ : ℂ[X] →+* ℂ := (Polynomial.aeval (-1 : ℂ)).toRingHom
  have e1 : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))
      = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp [ψ]
  have e2 : Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))
      = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [φ]
  have hfin : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have key := H (Spec (CommRingCat.of ℂ)) (Spec (CommRingCat.of ℂ[X]))
    (Spec (CommRingCat.of ℂ[X])) (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    hfin inferInstance inferInstance inferInstance inferInstance
    hfin inferInstance inferInstance inferInstance inferInstance
    (Spec.map (CommRingCat.ofHom ψ)) (Spec.map (CommRingCat.ofHom φ)) e1 e2
  exact OMA_Helpers.disc ψ φ Polynomial.X Polynomial.X (by simp [ψ]) (by simp [φ, sq]) χ₁ χ₂
    (Polynomial.ringHom_ext (fun a => by simp [χ₁, ψ, φ]) (by simp [χ₁, ψ, φ]))
    (Polynomial.ringHom_ext (fun a => by simp [χ₂, ψ, φ]) (by simp [χ₂, ψ, φ]))
    (by simp [χ₁]) (by simp [χ₂]) key
