import Mathlib

/-!
# Tensor product of exact couples

Source: https://mathoverflow.net/questions/425139

Given two exact couples `(D₁, E₁; i₁, j₁, k₁)` and `(D₂, E₂; i₂, j₂, k₂)` over a field `K`
whose deduced spectral sequences converge after finitely many pages, we construct a tensor
product exact couple `(D, E₁ ⊗[K] E₂; i, j, k)` whose deduced spectral sequence converges
after finitely many pages (at most `max R₁ R₂`) and satisfies the canonical Künneth
isomorphism `E_{r+1}(C₁) ⊗[K] E_{r+1}(C₂) ≃ₗ[K] E_{r+1}(C)` sending `[e₁] ⊗ₜ [e₂] ↦ [e₁ ⊗ₜ e₂]`
and intertwining `d_{r+1}(C₁) ⊗ id + ε₁_{r+1} ⊗ d_{r+1}(C₂)` with `d_{r+1}(C)` on every page.
-/

namespace OMA.S_mo_425139

open scoped TensorProduct

universe u

/-- An exact couple `(D, E; i, j, k)` of vector spaces over a field `K`, i.e. linear maps
`D →i D →j E →k D` with `ker j = range i`, `ker k = range j`, and `ker i = range k`. -/
structure ExactCouple (K : Type u) [Field K] where
  D : Type u
  E : Type u
  [instAddD : AddCommGroup D]
  [instModD : Module K D]
  [instAddE : AddCommGroup E]
  [instModE : Module K E]
  i : D →ₗ[K] D
  j : D →ₗ[K] E
  k : E →ₗ[K] D
  exact_ij : LinearMap.ker j = LinearMap.range i
  exact_jk : LinearMap.ker k = LinearMap.range j
  exact_ki : LinearMap.ker i = LinearMap.range k

instance {K : Type u} [Field K] (C : ExactCouple K) : AddCommGroup C.D := C.instAddD
instance {K : Type u} [Field K] (C : ExactCouple K) : Module K C.D := C.instModD
instance {K : Type u} [Field K] (C : ExactCouple K) : AddCommGroup C.E := C.instAddE
instance {K : Type u} [Field K] (C : ExactCouple K) : Module K C.E := C.instModE

/-- The cycle submodule `Z_{r+1}(C) = k⁻¹(range (i^r))` of the `(r+1)`-st page of the
spectral sequence deduced from an exact couple `C`. -/
def pageZ {K : Type u} [Field K] (C : ExactCouple K) (r : ℕ) : Submodule K C.E :=
  (LinearMap.range (C.i ^ r)).comap C.k

/-- The boundary submodule `B_{r+1}(C) = j(ker (i^r))` of the `(r+1)`-st page of the
spectral sequence deduced from an exact couple `C`. -/
def pageB {K : Type u} [Field K] (C : ExactCouple K) (r : ℕ) : Submodule K C.E :=
  (LinearMap.ker (C.i ^ r)).map C.j

/-- The `(r+1)`-st page `E_{r+1}(C) = Z_{r+1}(C) / B_{r+1}(C)` of the spectral sequence
deduced from `C`. -/
def pageE {K : Type u} [Field K] (C : ExactCouple K) (r : ℕ) : Type u :=
  pageZ C r ⧸ (pageB C r).comap (pageZ C r).subtype

instance {K : Type u} [Field K] (C : ExactCouple K) (r : ℕ) : AddCommGroup (pageE C r) :=
  inferInstanceAs (AddCommGroup (pageZ C r ⧸ (pageB C r).comap (pageZ C r).subtype))

instance {K : Type u} [Field K] (C : ExactCouple K) (r : ℕ) : Module K (pageE C r) :=
  inferInstanceAs (Module K (pageZ C r ⧸ (pageB C r).comap (pageZ C r).subtype))

/-- `d` is the `(r+1)`-st page differential of the spectral sequence deduced from `C`:
for every cycle `e ∈ Z_{r+1}(C)` and every `x ∈ D` with `i^r(x) = k(e)`, `d [e] = [j(x)]`. -/
def IsPageDiff {K : Type u} [Field K] (C : ExactCouple K) (r : ℕ)
    (d : pageE C r →ₗ[K] pageE C r) : Prop :=
  ∀ (e : pageZ C r) (x : C.D), (C.i ^ r) x = C.k e.1 →
    d (Submodule.Quotient.mk e) =
      Submodule.Quotient.mk
        ⟨C.j x, ⟨0, Eq.trans (map_zero (C.i ^ r))
          (Eq.symm (LinearMap.mem_ker.mp
            (C.exact_jk.symm ▸ LinearMap.mem_range_self C.j x)))⟩⟩

/-- The spectral sequence deduced from `C` converges after finitely many pages: all page
differentials vanish from some page `R + 1` onwards. -/
def ConvergesInFinitePages {K : Type u} [Field K] (C : ExactCouple K) : Prop :=
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r → IsPageDiff C r 0

/-- For any two exact couples `C₁` and `C₂` over a field `K` whose spectral sequences
converge after finitely many pages, there exists a tensor product exact couple
`C = (D, E₁ ⊗[K] E₂; i, j, k)` over `K` whose spectral sequence converges after finitely
many pages (by page `max R₁ R₂ + 1`) and whose pages are canonically isomorphic to
`E_{r+1}(C₁) ⊗[K] E_{r+1}(C₂)` via `[e₁] ⊗ₜ [e₂] ↦ [e₁ ⊗ₜ e₂]`, intertwining the
Koszul tensor-product differential `d₁ ⊗ id + ε₁ ⊗ d₂` with `d`. -/
theorem main :
    ∀ (K : Type u) [Field K] (C₁ C₂ : ExactCouple K),
      ConvergesInFinitePages C₁ → ConvergesInFinitePages C₂ →
      ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module K D)
        (i : D →ₗ[K] D)
        (j : D →ₗ[K] (C₁.E ⊗[K] C₂.E))
        (k : (C₁.E ⊗[K] C₂.E) →ₗ[K] D)
        (hij : LinearMap.ker j = LinearMap.range i)
        (hjk : LinearMap.ker k = LinearMap.range j)
        (hki : LinearMap.ker i = LinearMap.range k)
        (ε₁ : C₁.E →ₗ[K] C₁.E),
        let C : ExactCouple K := ⟨D, C₁.E ⊗[K] C₂.E, i, j, k, hij, hjk, hki⟩
        ε₁.comp ε₁ = LinearMap.id ∧
        (∀ x : C₁.D, ε₁ (C₁.j x) = C₁.j x) ∧
        (∀ e : C₁.E, C₁.k (ε₁ e) = -(C₁.k e)) ∧
        (∀ R₁ R₂ : ℕ,
          (∀ r : ℕ, R₁ ≤ r → IsPageDiff C₁ r 0) →
          (∀ r : ℕ, R₂ ≤ r → IsPageDiff C₂ r 0) →
          ∀ r : ℕ, max R₁ R₂ ≤ r → IsPageDiff C r 0) ∧
        ∀ r : ℕ,
          ∃ (d₁ : pageE C₁ r →ₗ[K] pageE C₁ r)
            (d₂ : pageE C₂ r →ₗ[K] pageE C₂ r)
            (d : pageE C r →ₗ[K] pageE C r)
            (ε₁r : pageE C₁ r →ₗ[K] pageE C₁ r)
            (Ψ : (pageE C₁ r ⊗[K] pageE C₂ r) ≃ₗ[K] pageE C r),
            IsPageDiff C₁ r d₁ ∧
            IsPageDiff C₂ r d₂ ∧
            IsPageDiff C r d ∧
            (∀ (e e' : pageZ C₁ r), e'.1 = ε₁ e.1 →
              ε₁r (Submodule.Quotient.mk e) = Submodule.Quotient.mk e') ∧
            (∀ (e₁ : pageZ C₁ r) (e₂ : pageZ C₂ r), e₁.1 ⊗ₜ[K] e₂.1 ∈ pageZ C r) ∧
            (∀ (e₁ : pageZ C₁ r) (e₂ : pageZ C₂ r) (h : e₁.1 ⊗ₜ[K] e₂.1 ∈ pageZ C r),
              Ψ (Submodule.Quotient.mk e₁ ⊗ₜ[K] Submodule.Quotient.mk e₂) =
                Submodule.Quotient.mk ⟨e₁.1 ⊗ₜ[K] e₂.1, h⟩) ∧
            d.comp Ψ.toLinearMap =
              Ψ.toLinearMap.comp
                (TensorProduct.map d₁ (LinearMap.id : pageE C₂ r →ₗ[K] pageE C₂ r) +
                  TensorProduct.map ε₁r d₂) := by
  sorry

end OMA.S_mo_425139
