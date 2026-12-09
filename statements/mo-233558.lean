import Mathlib

/-!
# Affine Steinberg groups vs Steinberg groups over Laurent polynomials

Source: https://mathoverflow.net/questions/233558

Let `R` be a commutative ring and `Φ` a finite (spherical) reduced irreducible crystallographic
root system of rank at least `2`. Let `St(Φ, R[T; T⁻¹])` be the Steinberg group of type `Φ` over
the Laurent polynomial ring `R[T; T⁻¹]`, and let `St(Φ̃, R)` be Tits's affine Steinberg group for
the untwisted affine root system `Φ̃` (whose real roots are `Φ × ℤ`, with prenilpotent pairs
`((α, m), (β, n))` precisely when `α ≠ -β`). The question asks whether the canonical group
homomorphism `St(Φ̃, R) → St(Φ, R[T; T⁻¹])` sending `x_{(α, m)}(a) ↦ x_α(a · T^m)` is an
isomorphism.

Conventions:
* A finite reduced irreducible crystallographic root system of rank `≥ 2` is formalized using
  Mathlib's `RootPairing ι ℚ M N` with `[Finite ι]`, `[P.IsRootSystem]`, `[P.IsCrystallographic]`,
  `[P.IsReduced]`, `[P.IsIrreducible]`, and `2 ≤ Module.finrank ℚ M`.
* Classically prenilpotent pairs `α ≠ ± β` are equivalently linearly independent pairs
  `LinearIndependent ℚ ![P.root α, P.root β]` (by `RootPairing.IsReduced.linearIndependent_iff`).
* `ChevalleyData P` records the ordered list of strictly positive root combinations
  `i • α + j • β` and integer Chevalley commutator constants `N^{i,j}_{α,β}` coming from a
  Chevalley group over `ℤ[X, Y, Z]` (realized by additive root subgroups satisfying the Chevalley
  commutator relations on `(ℕα + ℕβ) ∩ Φ` and unique normal form on the strictly positive roots).
* Both `SteinbergGroup P C S` and `AffineSteinbergGroup P C R` are presented groups with the
  exact root-subgroup additivity and prenilpotent Chevalley commutator relations stated in the
  source.
-/

namespace OMA.S_mo_233558

/-- Group commutator `a * b * a⁻¹ * b⁻¹`. -/
def grpComm {G : Type*} [Group G] (a b : G) : G :=
  a * b * a⁻¹ * b⁻¹

/-- Chevalley commutator data for a finite crystallographic reduced root system `P`: for each
linearly independent pair `(α, β)`, an ordered listing `terms α β` of all strictly positive root
combinations `i • α + j • β ∈ Φ` and integer structure constants `coeff α β i j = N^{i,j}_{α,β}`
realized by a Chevalley unipotent group over `ℤ[X, Y, Z]`. -/
structure ChevalleyData {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N) where
  /-- Ordered list of strictly positive combinations `(i, j, γ)` with `γ = i • α + j • β`. -/
  terms : ι → ι → List (ℕ × ℕ × ι)
  /-- Chevalley commutator structure constants `N^{i,j}_{α,β} ∈ ℤ`. -/
  coeff : ι → ι → ℕ → ℕ → ℤ
  /-- Every entry `(i, j, γ)` of `terms α β` satisfies `0 < i`, `0 < j`, and `γ = i • α + j • β`. -/
  mem_terms : ∀ {α β : ι}, LinearIndependent ℚ ![P.root α, P.root β] →
    ∀ t ∈ terms α β, 0 < t.1 ∧ 0 < t.2.1 ∧
      P.root t.2.2 = t.1 • P.root α + t.2.1 • P.root β
  /-- Every strictly positive root combination `i • α + j • β = γ` appears in `terms α β`. -/
  complete_terms : ∀ {α β γ : ι} {i j : ℕ}, LinearIndependent ℚ ![P.root α, P.root β] →
    0 < i → 0 < j → P.root γ = i • P.root α + j • P.root β → (i, j, γ) ∈ terms α β
  /-- No root appears more than once in `terms α β`. -/
  nodup_terms : ∀ {α β : ι}, LinearIndependent ℚ ![P.root α, P.root β] →
    ((terms α β).map (fun t => t.2.2)).Nodup
  /-- Realizability of the Chevalley commutator constants on every rank-2 positive cone
  `(ℕα + ℕβ) ∩ Φ` by additive root subgroups over `ℤ[X, Y, Z]` with unique normal form on the
  strictly positive roots. -/
  realizable : ∀ {α β : ι}, LinearIndependent ℚ ![P.root α, P.root β] →
    ∃ (U : Type) (_ : Group U)
      (u : ι → Multiplicative (MvPolynomial (Fin 3) ℤ) →* U),
      (∀ γ δ : ι,
        (∃ a b : ℕ, 0 < a + b ∧ P.root γ = a • P.root α + b • P.root β) →
        (∃ a b : ℕ, 0 < a + b ∧ P.root δ = a • P.root α + b • P.root β) →
        LinearIndependent ℚ ![P.root γ, P.root δ] →
        ∀ s t : MvPolynomial (Fin 3) ℤ,
          grpComm (u γ (Multiplicative.ofAdd s)) (u δ (Multiplicative.ofAdd t)) =
            ((terms γ δ).map (fun x =>
              u x.2.2 (Multiplicative.ofAdd
                ((coeff γ δ x.1 x.2.1 : MvPolynomial (Fin 3) ℤ) *
                  s ^ x.1 * t ^ x.2.1)))).prod) ∧
      (∀ (L : List ι), L.Nodup →
        (∀ γ ∈ L, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ P.root γ = a • P.root α + b • P.root β) →
        ∀ f g : ι → MvPolynomial (Fin 3) ℤ,
          (L.map (fun γ => u γ (Multiplicative.ofAdd (f γ)))).prod =
          (L.map (fun γ => u γ (Multiplicative.ofAdd (g γ)))).prod →
          ∀ γ ∈ L, f γ = g γ)

/-- Defining relations of the spherical Steinberg group `St(Φ, S)`. -/
def SteinbergRels {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
    (C : ChevalleyData P) (S : Type*) [CommRing S] : Set (FreeGroup (ι × S)) :=
  {r | (∃ (α : ι) (s₁ s₂ : S),
      r = FreeGroup.of (α, s₁) * FreeGroup.of (α, s₂) * (FreeGroup.of (α, s₁ + s₂))⁻¹) ∨
    (∃ (α β : ι) (s t : S), LinearIndependent ℚ ![P.root α, P.root β] ∧
      r = grpComm (FreeGroup.of (α, s)) (FreeGroup.of (β, t)) *
        ((C.terms α β).map (fun x =>
          FreeGroup.of (x.2.2, (C.coeff α β x.1 x.2.1 : S) * s ^ x.1 * t ^ x.2.1))).prod⁻¹)}

/-- The spherical Steinberg group `St(Φ, S)`. -/
abbrev SteinbergGroup {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
    (C : ChevalleyData P) (S : Type*) [CommRing S] :=
  PresentedGroup (SteinbergRels P C S)

/-- Root subgroup generator `x_α(s)` in `St(Φ, S)`. -/
def steinbergGen {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
    (C : ChevalleyData P) (S : Type*) [CommRing S] (α : ι) (s : S) :
    SteinbergGroup P C S :=
  PresentedGroup.of (α, s)

/-- Defining relations of Tits's untwisted affine Steinberg group `St(Φ̃, R)` with real roots
`Φ × ℤ` and prenilpotent pairs `((α, m), (β, n))` for `α ≠ -β`. -/
def AffineSteinbergRels {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
    (C : ChevalleyData P) (R : Type*) [CommRing R] : Set (FreeGroup ((ι × ℤ) × R)) :=
  {r | (∃ (α : ι) (m : ℤ) (a₁ a₂ : R),
      r = FreeGroup.of ((α, m), a₁) * FreeGroup.of ((α, m), a₂) *
        (FreeGroup.of ((α, m), a₁ + a₂))⁻¹) ∨
    (∃ (α : ι) (m n : ℤ) (a b : R),
      r = grpComm (FreeGroup.of ((α, m), a)) (FreeGroup.of ((α, n), b))) ∨
    (∃ (α β : ι) (m n : ℤ) (a b : R), LinearIndependent ℚ ![P.root α, P.root β] ∧
      r = grpComm (FreeGroup.of ((α, m), a)) (FreeGroup.of ((β, n), b)) *
        ((C.terms α β).map (fun x =>
          FreeGroup.of ((x.2.2, (x.1 : ℤ) * m + (x.2.1 : ℤ) * n),
            (C.coeff α β x.1 x.2.1 : R) * a ^ x.1 * b ^ x.2.1))).prod⁻¹)}

/-- Tits's untwisted affine Steinberg group `St(Φ̃, R)`. -/
abbrev AffineSteinbergGroup {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
    (C : ChevalleyData P) (R : Type*) [CommRing R] :=
  PresentedGroup (AffineSteinbergRels P C R)

/-- Affine root subgroup generator `x_{(α, m)}(a)` in `St(Φ̃, R)`. -/
def affineGen {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
    (C : ChevalleyData P) (R : Type*) [CommRing R] (α : ι) (m : ℤ) (a : R) :
    AffineSteinbergGroup P C R :=
  PresentedGroup.of ((α, m), a)

/-- Is the canonical homomorphism `St(Φ̃, R) → St(Φ, R[T; T⁻¹])` sending
`x_{(α, m)}(a) ↦ x_α(a · T^m)` an isomorphism for every finite reduced irreducible root system
`Φ` of rank `≥ 2` and every commutative ring `R`? -/
theorem main :
    ∀ (ι M N : Type) [Finite ι]
      [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
      (P : RootPairing ι ℚ M N) [P.IsRootSystem] [P.IsCrystallographic]
      [P.IsReduced] [P.IsIrreducible]
      (C : ChevalleyData P) (R : Type) [CommRing R],
      2 ≤ Module.finrank ℚ M →
      ∃ φ : AffineSteinbergGroup P C R ≃* SteinbergGroup P C (LaurentPolynomial R),
        ∀ (α : ι) (m : ℤ) (a : R),
          φ (affineGen P C R α m a) =
            steinbergGen P C (LaurentPolynomial R) α
              (LaurentPolynomial.C a * LaurentPolynomial.T m) := by
  sorry

end OMA.S_mo_233558
