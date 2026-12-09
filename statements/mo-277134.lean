import Mathlib

/-!
# Čech cohomology of the constant sheaf `ℂ` on the p-adic covering of `Spec ℤ` and `Spec ℚ`

Source: https://mathoverflow.net/questions/277134

Consider the covering of `Spec ℤ` by `Spec ℤ_p` for all primes `p`, where intersections are
fibered products `Spec (ℤ_{p_0} ⊗_ℤ ⋯ ⊗_ℤ ℤ_{p_n})`, and the analogous covering of `Spec ℚ`
by `Spec ℝ` together with `Spec ℚ_p` for all primes `p`. For the constant sheaf with fiber
`ℂ` (whose global sections on `Spec R` are `LocallyConstant (PrimeSpectrum R) ℂ`), the Čech
cohomology in both the full ordered Čech complex and the strictly-increasing (distinct-index)
Čech complex is trivial: `H⁰ ≅ ℂ` (constant families) and `Hⁿ = 0` for all `n ≥ 1`.
-/

namespace OMA.S_mo_277134

/-- Bundled commutative `A`-algebra. -/
structure CommAlg (A : Type) [CommRing A] where
  carrier : Type
  commRing : CommRing carrier
  algebra : @Algebra A carrier _ commRing.toSemiring

instance commAlgCommRing {A : Type} [CommRing A] (B : CommAlg A) : CommRing B.carrier :=
  B.commRing

instance commAlgAlgebra {A : Type} [CommRing A] (B : CommAlg A) : Algebra A B.carrier :=
  B.algebra

/-- Iterated tensor product `R (f 0) ⊗[A] R (f 1) ⊗[A] ⋯ ⊗[A] R (f n)` as a bundled
commutative `A`-algebra. -/
noncomputable def iterTensorAlg (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] :
    ∀ {n : ℕ}, (Fin (n + 1) → I) → CommAlg A
  | 0, f => ⟨R (f 0), inferInstance, inferInstance⟩
  | _ + 1, f =>
      let B := iterTensorAlg A R (fun k => f k.succ)
      letI : CommRing B.carrier := B.commRing
      letI : Algebra A B.carrier := B.algebra
      ⟨TensorProduct A (R (f 0)) B.carrier,
        Algebra.TensorProduct.instCommRing, Algebra.TensorProduct.instAlgebra⟩

/-- Underlying type of the iterated tensor product `R (f 0) ⊗[A] ⋯ ⊗[A] R (f n)`. -/
abbrev IterTensor (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 1) → I) : Type :=
  (iterTensorAlg A R f).carrier

/-- Omit index `j` from a tuple `f : Fin (n + 2) → I`. -/
def omitIdx {I : Type} : ∀ {n : ℕ}, (Fin (n + 2) → I) → Fin (n + 2) → (Fin (n + 1) → I)
  | 0, f, j => Fin.cases (fun _ => f 1) (fun _ _ => f 0) j
  | _ + 1, f, j =>
      Fin.cases
        (fun k => f k.succ)
        (fun j' => Fin.cons (f 0) (omitIdx (fun k => f k.succ) j'))
        j

/-- Face algebra homomorphism inserting `1` in tensor factor `j`. -/
noncomputable def faceHom (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] :
    ∀ {n : ℕ} (f : Fin (n + 2) → I) (j : Fin (n + 2)),
      IterTensor A R (omitIdx f j) →ₐ[A] IterTensor A R f
  | 0, f, j =>
      Fin.cases
        (Algebra.TensorProduct.includeRight :
          R (f 1) →ₐ[A] TensorProduct A (R (f 0)) (R (f 1)))
        (fun _ => (Algebra.TensorProduct.includeLeft :
          R (f 0) →ₐ[A] TensorProduct A (R (f 0)) (R (f 1))))
        j
  | _ + 1, f, j =>
      Fin.cases
        (Algebra.TensorProduct.includeRight :
          IterTensor A R (fun k => f k.succ) →ₐ[A]
            TensorProduct A (R (f 0)) (IterTensor A R (fun k => f k.succ)))
        (fun j' => (Algebra.TensorProduct.map (AlgHom.id A (R (f 0)))
          (faceHom A R (fun k => f k.succ) j') :
            TensorProduct A (R (f 0)) (IterTensor A R (omitIdx (fun k => f k.succ) j')) →ₐ[A]
              TensorProduct A (R (f 0)) (IterTensor A R (fun k => f k.succ))))
        j

/-- Degree-`n` Čech cochains for the constant sheaf `ℂ` on the covering `{Spec (R i)}`. -/
abbrev CechCochain (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (n : ℕ) : Type :=
  ∀ f : Fin (n + 1) → I, LocallyConstant (PrimeSpectrum (IterTensor A R f)) ℂ

/-- Degree-`n` Čech differential `dⁿ : Cⁿ → Cⁿ⁺¹`. -/
noncomputable def cechDiff (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (n : ℕ)
    (c : CechCochain A R n) : CechCochain A R (n + 1) :=
  fun f =>
    ∑ j : Fin (n + 2),
      ((-1 : ℂ) ^ (j : ℕ)) •
        LocallyConstant.comap
          ⟨PrimeSpectrum.comap (faceHom A R f j).toRingHom,
            PrimeSpectrum.continuous_comap _⟩
          (c (omitIdx f j))

/-- Full ordered Čech complex has `d ∘ d = 0`, `H⁰ ≅ ℂ`, and `Hⁿ = 0` for all `n ≥ 1`. -/
def HasTrivialCechCohomology (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] : Prop :=
  (∀ (n : ℕ) (c : CechCochain A R n), cechDiff A R (n + 1) (cechDiff A R n c) = 0) ∧
  (∀ c : CechCochain A R 0,
    cechDiff A R 0 c = 0 ↔ ∃ z : ℂ, ∀ f, c f = LocallyConstant.const _ z) ∧
  (∀ (n : ℕ) (c : CechCochain A R (n + 1)),
    cechDiff A R (n + 1) c = 0 → ∃ b : CechCochain A R n, cechDiff A R n b = c)

/-- Strictly-increasing (distinct-index) Čech complex has `H⁰ ≅ ℂ` and `Hⁿ = 0` for `n ≥ 1`. -/
def HasTrivialStrictCechCohomology (A : Type) [CommRing A] {I : Type} [LinearOrder I]
    (R : I → Type) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] : Prop :=
  (∀ c : CechCochain A R 0,
    (∀ f, StrictMono f → cechDiff A R 0 c f = 0) ↔
      ∃ z : ℂ, ∀ f, c f = LocallyConstant.const _ z) ∧
  (∀ (n : ℕ) (c : CechCochain A R (n + 1)),
    (∀ f, StrictMono f → cechDiff A R (n + 1) c f = 0) →
      ∃ b : CechCochain A R n, ∀ f, StrictMono f → cechDiff A R n b f = c f)

/-- Index type of prime numbers. -/
abbrev PrimeIdx : Type := {p : ℕ // Nat.Prime p}

instance primeIdxFact (p : PrimeIdx) : Fact (Nat.Prime p.1) := ⟨p.2⟩

/-- The `p`-adic integer covering `{Spec ℤ_p}` of `Spec ℤ`. -/
def specZRing (p : PrimeIdx) : Type := PadicInt p.1

noncomputable instance specZRingCommRing (p : PrimeIdx) : CommRing (specZRing p) :=
  inferInstanceAs (CommRing (PadicInt p.1))

noncomputable instance specZRingAlgebra (p : PrimeIdx) : Algebra ℤ (specZRing p) :=
  inferInstanceAs (Algebra ℤ (PadicInt p.1))

/-- Index type of all places of `ℚ`: `⊥` is the Archimedean place `ℝ`, and `(p : PlaceIdx)`
is the `p`-adic place `ℚ_p`. -/
abbrev PlaceIdx : Type := WithBot PrimeIdx

/-- The covering `{Spec ℝ} ∪ {Spec ℚ_p}` of `Spec ℚ`. -/
def specQRing : PlaceIdx → Type
  | none => ℝ
  | some p => Padic p.1

noncomputable instance specQRingCommRing : ∀ v : PlaceIdx, CommRing (specQRing v)
  | none => inferInstanceAs (CommRing ℝ)
  | some p => inferInstanceAs (CommRing (Padic p.1))

noncomputable instance specQRingAlgebra : ∀ v : PlaceIdx, Algebra ℚ (specQRing v)
  | none => inferInstanceAs (Algebra ℚ ℝ)
  | some p => inferInstanceAs (Algebra ℚ (Padic p.1))

/-- The Čech cohomology of the constant sheaf `ℂ` on both `{Spec ℤ_p}` over `Spec ℤ` and
`{Spec ℝ} ∪ {Spec ℚ_p}` over `Spec ℚ` is `ℂ` in degree `0` and `0` in all degrees `n ≥ 1`,
for both the full ordered Čech complex and the strictly-increasing Čech complex. -/
theorem main :
    HasTrivialCechCohomology ℤ specZRing ∧
    HasTrivialStrictCechCohomology ℤ specZRing ∧
    HasTrivialCechCohomology ℚ specQRing ∧
    HasTrivialStrictCechCohomology ℚ specQRing := by
  sorry

end OMA.S_mo_277134
