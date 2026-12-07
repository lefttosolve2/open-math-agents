import Mathlib

/-!
# Coarse moduli space morphism and homeomorphism for weighted projective lines

Source: https://mathoverflow.net/questions/368113

Fix two positive integers `a` and `b`. Consider the weighted projective line `ℙ(a, b)` as the
quotient stack `[(ℂ² \ {0}) / ℂˣ]`, where `ℂˣ` acts by `λ • (x, y) = (λ^a x, λ^b y)`.
What is the morphism `ℙ(a, b) → ℙ¹` corresponding to the coarse moduli space `ℙ¹`? In other words,
how do we show that `|ℙ(a, b)| = (ℂ² \ {0}) / ℂˣ` is homeomorphic to `ℙ¹`?

Formalization:
- `PuncturedC2` is `{ p : ℂ × ℂ // p ≠ (0, 0) }`, equipped with the `ℂˣ`-action
  `cAction a b u (x, y) = (u^a x, u^b y)` and the quotient topological space `WeightedP1 a b`.
- `P1 := WeightedP1 1 1` is the usual complex projective line `(ℂ² \ {0}) / ℂˣ`.
- `main` asserts the existence of positive exponents `m, n > 0` defining the homogeneous morphism
  `coordMorphism m n : (x, y) ↦ [x^m : y^n]` from `PuncturedC2` to `P1` which is `(a, b)`-invariant
  and satisfies:
  1. Topological homeomorphism and universal quotient property: `coordMorphism m n` descends to a
     homeomorphism `WeightedP1 a b ≃ₜ P1`, so every continuous `(a, b)`-invariant map out of
     `PuncturedC2` factors uniquely through `coordMorphism m n` via a continuous map out of `P1`.
  2. Algebraic coarse moduli property on the standard affine open cover `D(X₀), D(X₁), D(X₀ X₁)` of
     `Spec ℂ[X₀, X₁] \ {0}`: pulling back the affine coordinates `t₀ = X₁^n / X₀^m` and
     `t₁ = X₀^m / X₁^n` identifies `ℂ[T]`, `ℂ[T]`, and `LaurentPolynomial ℂ` (`ℂ[T, T⁻¹]`)
     bijectively with the `ℂˣ`-invariant subalgebras of `Localization.Away X₀`,
     `Localization.Away X₁`, and `Localization.Away (X₀ * X₁)`, compatible with the gluing
     restrictions to the overlap `D(X₀ X₁)` where `t₀ * t₁ = 1`.
-/

namespace OMA.S_mo_368113

/-- Punctured complex plane `ℂ² \ {(0, 0)}`. -/
abbrev PuncturedC2 : Type := { p : ℂ × ℂ // p ≠ (0, 0) }

/-- Weighted `ℂˣ`-action on `ℂ² \ {0}` with weights `(a, b)`. -/
def cAction (a b : ℕ) (u : ℂˣ) (p : PuncturedC2) : PuncturedC2 :=
  ⟨((u : ℂ) ^ a * p.1.1, (u : ℂ) ^ b * p.1.2), by
    intro h
    apply p.2
    have h1 : (u : ℂ) ^ a * p.1.1 = 0 := congrArg Prod.fst h
    have h2 : (u : ℂ) ^ b * p.1.2 = 0 := congrArg Prod.snd h
    have hx : p.1.1 = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero a u.ne_zero)
    have hy : p.1.2 = 0 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero b u.ne_zero)
    exact Prod.ext hx hy⟩

/-- Orbit equivalence relation for the `(a, b)`-weighted `ℂˣ`-action. -/
def orbitSetoid (a b : ℕ) : Setoid PuncturedC2 where
  r p q := ∃ u : ℂˣ, cAction a b u p = q
  iseqv :=
    { refl := fun p => ⟨1, Subtype.ext (by simp [cAction])⟩
      symm := by
        rintro p q ⟨u, rfl⟩
        refine ⟨u⁻¹, Subtype.ext ?_⟩
        ext <;> simp [cAction]
      trans := by
        rintro p q r ⟨u, rfl⟩ ⟨v, rfl⟩
        refine ⟨v * u, Subtype.ext ?_⟩
        ext <;> simp [cAction, mul_pow, mul_assoc] }

/-- Underlying topological quotient space `|ℙ(a, b)| = (ℂ² \ {0}) / ℂˣ`. -/
abbrev WeightedP1 (a b : ℕ) : Type := Quotient (orbitSetoid a b)

/-- Usual complex projective line `ℙ¹(ℂ) = (ℂ² \ {0}) / ℂˣ`. -/
abbrev P1 : Type := WeightedP1 1 1

/-- Homogeneous regular map `(x, y) ↦ [x^m : y^n]` on `ℂ² \ {0}`. -/
def coordMorphism (m n : ℕ) (p : PuncturedC2) : P1 :=
  Quotient.mk (orbitSetoid 1 1)
    ⟨(p.1.1 ^ m, p.1.2 ^ n), by
      intro h
      apply p.2
      have h1 : p.1.1 ^ m = 0 := congrArg Prod.fst h
      have h2 : p.1.2 ^ n = 0 := congrArg Prod.snd h
      have hx : p.1.1 = 0 := by_contra fun hx => pow_ne_zero m hx h1
      have hy : p.1.2 = 0 := by_contra fun hy => pow_ne_zero n hy h2
      exact Prod.ext hx hy⟩

/-- Coordinate polynomial ring `ℂ[X₀, X₁]`. -/
abbrev CAlg : Type := MvPolynomial (Fin 2) ℂ

/-- Coordinate variable `X₀`. -/
noncomputable def X0 : CAlg := MvPolynomial.X 0

/-- Coordinate variable `X₁`. -/
noncomputable def X1 : CAlg := MvPolynomial.X 1

/-- Weighted `ℂˣ`-action on `ℂ[X₀, X₁]`, with `u • X₀ = u^a X₀` and `u • X₁ = u^b X₁`. -/
noncomputable def polyAction (a b : ℕ) (u : ℂˣ) : CAlg →ₐ[ℂ] CAlg :=
  MvPolynomial.aeval fun i => if i = 0 then (u : ℂ) ^ a • X0 else (u : ℂ) ^ b • X1

/-- Weighted `ℂˣ`-action on `Localization.Away f` when `polyAction a b u f` stays a unit. -/
noncomputable def locAction (a b : ℕ) (f : CAlg)
    (hf : ∀ u : ℂˣ, IsUnit (algebraMap CAlg (Localization.Away f) (polyAction a b u f)))
    (u : ℂˣ) : Localization.Away f →+* Localization.Away f :=
  IsLocalization.Away.lift f
    (g := (algebraMap CAlg (Localization.Away f)).comp (polyAction a b u).toRingHom) (hf u)

/-- The `ℂ`-subalgebra of `ℂˣ`-invariant functions on `D(f) = Spec (Localization.Away f)`. -/
noncomputable def invSubalgebra (a b : ℕ) (f : CAlg)
    (hf : ∀ u : ℂˣ, IsUnit (algebraMap CAlg (Localization.Away f) (polyAction a b u f))) :
    Subalgebra ℂ (Localization.Away f) where
  carrier := { r | ∀ u : ℂˣ, locAction a b f hf u r = r }
  add_mem' ha hb u := by simp [map_add, ha u, hb u]
  zero_mem' u := by simp
  mul_mem' ha hb u := by simp [map_mul, ha u, hb u]
  one_mem' u := by simp
  algebraMap_mem' c u := by
    rw [IsScalarTower.algebraMap_apply ℂ CAlg (Localization.Away f)]
    change locAction a b f hf u (algebraMap CAlg (Localization.Away f) (algebraMap ℂ CAlg c)) = _
    rw [locAction, IsLocalization.Away.lift_eq]
    simp

/-- The `ℂ`-subalgebra of `ℂˣ`-invariant functions on `D(X₀)`. -/
noncomputable def invSubalgebra0 (a b : ℕ) : Subalgebra ℂ (Localization.Away X0) :=
  invSubalgebra a b X0 fun u => by
    have hx : polyAction a b u X0 = (u : ℂ) ^ a • X0 := by simp [polyAction, X0]
    rw [hx, Algebra.smul_def, map_mul]
    exact ((Units.map (algebraMap ℂ (Localization.Away X0)).toMonoidHom (u ^ a)).isUnit).mul
      (IsLocalization.Away.algebraMap_isUnit X0)

/-- The `ℂ`-subalgebra of `ℂˣ`-invariant functions on `D(X₁)`. -/
noncomputable def invSubalgebra1 (a b : ℕ) : Subalgebra ℂ (Localization.Away X1) :=
  invSubalgebra a b X1 fun u => by
    have hx : polyAction a b u X1 = (u : ℂ) ^ b • X1 := by simp [polyAction, X1]
    rw [hx, Algebra.smul_def, map_mul]
    exact ((Units.map (algebraMap ℂ (Localization.Away X1)).toMonoidHom (u ^ b)).isUnit).mul
      (IsLocalization.Away.algebraMap_isUnit X1)

/-- The `ℂ`-subalgebra of `ℂˣ`-invariant functions on `D(X₀ * X₁)`. -/
noncomputable def invSubalgebra01 (a b : ℕ) : Subalgebra ℂ (Localization.Away (X0 * X1)) :=
  invSubalgebra a b (X0 * X1) fun u => by
    have hx0 : polyAction a b u X0 = (u : ℂ) ^ a • X0 := by simp [polyAction, X0]
    have hx1 : polyAction a b u X1 = (u : ℂ) ^ b • X1 := by simp [polyAction, X1]
    have hx01 : polyAction a b u (X0 * X1) = ((u : ℂ) ^ a * (u : ℂ) ^ b) • (X0 * X1) := by
      rw [map_mul, hx0, hx1, smul_mul_smul_comm]
    rw [hx01, Algebra.smul_def, map_mul]
    exact ((Units.map (algebraMap ℂ (Localization.Away (X0 * X1))).toMonoidHom
      (u ^ a * u ^ b)).isUnit).mul (IsLocalization.Away.algebraMap_isUnit (X0 * X1))

/-- Helper lifting `CAlg →+* Localization.Away (X₀ * X₁)` from `Localization.Away f` as a
`ℂ`-algebra homomorphism. -/
noncomputable def awayToOverlap (f : CAlg)
    (hf : IsUnit (algebraMap CAlg (Localization.Away (X0 * X1)) f)) :
    Localization.Away f →ₐ[ℂ] Localization.Away (X0 * X1) :=
  AlgHom.mk'
    (IsLocalization.Away.lift f (g := algebraMap CAlg (Localization.Away (X0 * X1))) hf)
    fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      rw [IsScalarTower.algebraMap_apply ℂ CAlg (Localization.Away f),
        IsScalarTower.algebraMap_apply ℂ CAlg (Localization.Away (X0 * X1))]
      exact IsLocalization.Away.lift_eq f hf (algebraMap ℂ CAlg c)

/-- Canonical restriction `𝒪(D(X₀)) →ₐ[ℂ] 𝒪(D(X₀ X₁))`. -/
noncomputable def res0 : Localization.Away X0 →ₐ[ℂ] Localization.Away (X0 * X1) :=
  awayToOverlap X0 <| by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (X0 * X1)) (X0 * X1)
    rw [map_mul] at h
    exact (IsUnit.mul_iff.mp h).1

/-- Canonical restriction `𝒪(D(X₁)) →ₐ[ℂ] 𝒪(D(X₀ X₁))`. -/
noncomputable def res1 : Localization.Away X1 →ₐ[ℂ] Localization.Away (X0 * X1) :=
  awayToOverlap X1 <| by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (X0 * X1)) (X0 * X1)
    rw [map_mul] at h
    exact (IsUnit.mul_iff.mp h).2

/-- Standard affine coordinate `X₁^n / X₀^m` on `D(X₀)`. -/
noncomputable def chartCoord0 (m n : ℕ) : Localization.Away X0 :=
  (IsLocalization.Away.invSelf (S := Localization.Away X0) X0) ^ m *
    algebraMap CAlg (Localization.Away X0) (X1 ^ n)

/-- Standard affine coordinate `X₀^m / X₁^n` on `D(X₁)`. -/
noncomputable def chartCoord1 (m n : ℕ) : Localization.Away X1 :=
  (IsLocalization.Away.invSelf (S := Localization.Away X1) X1) ^ n *
    algebraMap CAlg (Localization.Away X1) (X0 ^ m)

theorem main :
    ∀ a b : ℕ, 0 < a → 0 < b →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        -- 1. Topological coarse moduli space morphism & homeomorphism `|ℙ(a, b)| ≃ₜ ℙ¹`
        (∀ u : ℂˣ, ∀ p : PuncturedC2,
          coordMorphism m n (cAction a b u p) = coordMorphism m n p) ∧
        (∃ φ : WeightedP1 a b ≃ₜ P1,
          ∀ p : PuncturedC2,
            φ (Quotient.mk (orbitSetoid a b) p) = coordMorphism m n p) ∧
        (∀ (T : Type) [TopologicalSpace T] (f : PuncturedC2 → T),
          Continuous f → (∀ u : ℂˣ, ∀ p : PuncturedC2, f (cAction a b u p) = f p) →
            ∃! g : P1 → T,
              Continuous g ∧ ∀ p : PuncturedC2, g (coordMorphism m n p) = f p) ∧
        -- 2. Algebraic coarse moduli isomorphism on the standard affine open cover `D(X₀), D(X₁), D(X₀ X₁)`
        ∃ (ht0 : chartCoord0 m n ∈ invSubalgebra0 a b)
          (ht1 : chartCoord1 m n ∈ invSubalgebra1 a b)
          (ht01 : res0 (chartCoord0 m n) ∈ invSubalgebra01 a b),
          Function.Bijective
            (Polynomial.aeval (R := ℂ) (⟨chartCoord0 m n, ht0⟩ : invSubalgebra0 a b)) ∧
          Function.Bijective
            (Polynomial.aeval (R := ℂ) (⟨chartCoord1 m n, ht1⟩ : invSubalgebra1 a b)) ∧
          res0 (chartCoord0 m n) * res1 (chartCoord1 m n) = 1 ∧
          Function.Injective (Polynomial.aeval (R := ℂ) (res0 (chartCoord0 m n))) ∧
          ∀ f ∈ invSubalgebra01 a b,
            ∃ P : Polynomial ℂ, ∃ k : ℕ,
              (res0 (chartCoord0 m n)) ^ k * f =
                Polynomial.aeval (R := ℂ) (res0 (chartCoord0 m n)) P := by
  sorry

end OMA.S_mo_368113
