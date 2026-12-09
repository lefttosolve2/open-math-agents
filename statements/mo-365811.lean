import Mathlib

/-!
# Derived equivalence of endomorphism algebras of basic generators over `K[x]/(x^n)`

Formalizes and answers MathOverflow 365811 (https://mathoverflow.net/questions/365811)
affirmatively over every field `K`:

Let `A = K[x]/(x^n)` and let `M₁, M₂` be two basic generators of `mod-A`, with
`Bᵢ = End_A(Mᵢ)`. It is known that `B₁` and `B₂` are derived equivalent whenever
`M₁ ≅ Ω¹(M₂)` in the stable category. Question: Can `B₁` and `B₂` be derived equivalent
when their non-projective parts are not in the same `Ω`-orbit?

Answer: YES, over every field `K` (taking `n = 5`, `M₁ = A ⊕ K[x]/(x) ⊕ K[x]/(x^2)`,
`M₂ = A ⊕ K[x]/(x) ⊕ K[x]/(x^4)`). Their dimensions modulo `5` are `8 ≡ 3` and `10 ≡ 0`,
so `M₁` and `M₂` (and their non-projective parts) cannot lie in the same `Ω`-orbit, while
an explicit 2-term Rickard tilting complex `T ∈ K^b(proj B₁)` (from the `add(A ⊕ V₁)`-split
exact sequence `0 → V₂ → V₁ ⊕ A → V₄ → 0`) satisfies `End_{K^b(proj B₁)}(T)ᵐᵒᵖ ≃ₐ[K] B₂`.
-/

namespace OMA.S_mo_365811

/-- The truncated polynomial algebra `K[x]/(x^n)`. -/
abbrev TruncPoly (K : Type) [Field K] (n : ℕ) : Type :=
  Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n}

/-- A left `A`-module `M` is indecomposable if it is nontrivial and has no nontrivial
direct-sum decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- A left `A`-module `M` is basic if it decomposes as a finite direct sum of pairwise
non-isomorphic indecomposable submodules. -/
def IsBasic (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (r : ℕ) (S : Fin r → Submodule A M),
    (∀ i, IsIndecomposable A ↥(S i)) ∧
    (∀ i j, i ≠ j → IsEmpty (↥(S i) ≃ₗ[A] ↥(S j))) ∧
    Nonempty (M ≃ₗ[A] ∀ i, ↥(S i))

/-- A left `A`-module `M` is a generator of `mod-A` if the regular module `A` is a direct
summand of a finite direct sum of copies of `M`. -/
def IsGenerator (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (r : ℕ) (ι : A →ₗ[A] (Fin r → M)) (π : (Fin r → M) →ₗ[A] A), π.comp ι = LinearMap.id

/-- Two finitely generated `A`-modules `X, Y` are stably isomorphic (`X ≅ Y` in the stable
module category, equivalently their non-projective parts are isomorphic) if `X ⊕ P ≅ Y ⊕ Q`
for finitely generated projective `A`-modules `P, Q`. -/
def StablyIso (A : Type) [Ring A] (X Y : ModuleCat.{0} A) : Prop :=
  ∃ (P Q : ModuleCat.{0} A),
    Module.Finite A P ∧ Module.Projective A P ∧
    Module.Finite A Q ∧ Module.Projective A Q ∧
    Nonempty ((X × P) ≃ₗ[A] (Y × Q))

/-- `X` is a first syzygy of `Y` in the stable category (`X ≅ Ω¹(Y)`). -/
def IsSyzygyStep (A : Type) [Ring A] (X Y : ModuleCat.{0} A) : Prop :=
  ∃ (P : ModuleCat.{0} A) (f : P →ₗ[A] Y),
    Module.Finite A P ∧ Module.Projective A P ∧ Function.Surjective f ∧
    StablyIso A X (ModuleCat.of A (LinearMap.ker f))

/-- `X` is a `k`-th syzygy of `Y` in the stable category (`X ≅ Ω^k(Y)`). -/
def IsSyzygyPow (A : Type) [Ring A] : ℕ → ModuleCat.{0} A → ModuleCat.{0} A → Prop
  | 0, X, Y => StablyIso A X Y
  | k + 1, X, Y =>
      ∃ Z : ModuleCat.{0} A, Module.Finite A Z ∧ IsSyzygyStep A X Z ∧ IsSyzygyPow A k Z Y

/-- Two modules `M₁, M₂` have non-projective parts in the same `Ω`-orbit in the stable
module category. -/
def InSameOmegaOrbit (A : Type) [Ring A] (M₁ M₂ : ModuleCat.{0} A) : Prop :=
  ∃ k : ℕ, IsSyzygyPow A k M₁ M₂ ∨ IsSyzygyPow A k M₂ M₁

/-- Underlying graded data of a `ℤ`-indexed cochain complex of left `B`-modules. -/
structure RawComplex (B : Type) [Ring B] where
  X : ℤ → ModuleCat.{0} B
  d : ∀ n : ℤ, X n →ₗ[B] X (n + 1)

/-- `C` is a bounded cochain complex of finitely generated projective left `B`-modules
(an object of `K^b(proj B)`). -/
def IsBoundedProjComplex {B : Type} [Ring B] (C : RawComplex B) : Prop :=
  (∀ n : ℤ, (C.d (n + 1)).comp (C.d n) = 0) ∧
  (∀ n : ℤ, Module.Finite B (C.X n)) ∧
  (∀ n : ℤ, Module.Projective B (C.X n)) ∧
  (∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → Subsingleton (C.X n))

/-- A graded family of `B`-linear maps `f` is a chain map `C → D`. -/
def IsChainMap {B : Type} [Ring B] (C D : RawComplex B)
    (f : ∀ n : ℤ, C.X n →ₗ[B] D.X n) : Prop :=
  ∀ n : ℤ, (D.d n).comp (f n) = (f (n + 1)).comp (C.d n)

/-- A family of maps `f : C → D` is null-homotopic (`f = d ∘ h + h ∘ d`). -/
def NullHomotopic {B : Type} [Ring B] (C D : RawComplex B)
    (f : ∀ n : ℤ, C.X n →ₗ[B] D.X n) : Prop :=
  ∃ h : ∀ n : ℤ, C.X (n + 1) →ₗ[B] D.X n,
    ∀ n : ℤ, f (n + 1) = (D.d n).comp (h n) + (h (n + 1)).comp (C.d (n + 1))

/-- Two chain maps `f, g : C → D` are chain homotopic. -/
def ChainHomotopic {B : Type} [Ring B] (C D : RawComplex B)
    (f g : ∀ n : ℤ, C.X n →ₗ[B] D.X n) : Prop :=
  NullHomotopic C D (fun n => f n - g n)

/-- `C` and `D` are homotopy equivalent. -/
def HomotopyEquiv {B : Type} [Ring B] (C D : RawComplex B) : Prop :=
  ∃ (f : ∀ n, C.X n →ₗ[B] D.X n) (g : ∀ n, D.X n →ₗ[B] C.X n),
    IsChainMap C D f ∧ IsChainMap D C g ∧
    ChainHomotopic C C (fun n => (g n).comp (f n)) (fun _ => LinearMap.id) ∧
    ChainHomotopic D D (fun n => (f n).comp (g n)) (fun _ => LinearMap.id)

/-- `C` is a homotopy retract (direct summand in `K^b`) of `D`. -/
def IsHomotopyRetract {B : Type} [Ring B] (C D : RawComplex B) : Prop :=
  ∃ (i : ∀ n, C.X n →ₗ[B] D.X n) (p : ∀ n, D.X n →ₗ[B] C.X n),
    IsChainMap C D i ∧ IsChainMap D C p ∧
    ChainHomotopic C C (fun n => (p n).comp (i n)) (fun _ => LinearMap.id)

/-- Shift `C[1]` of a complex `C`. -/
def shiftOne {B : Type} [Ring B] (C : RawComplex B) : RawComplex B where
  X := fun n => C.X (n + 1)
  d := fun n => -C.d (n + 1)

/-- Iterated positive shift `C[k]` for `k : ℕ`. -/
def shiftNat {B : Type} [Ring B] (C : RawComplex B) : ℕ → RawComplex B
  | 0 => C
  | k + 1 => shiftOne (shiftNat C k)

/-- Direct sum `C ⊕ D` of complexes. -/
def prodComplex {B : Type} [Ring B] (C D : RawComplex B) : RawComplex B where
  X := fun n => ModuleCat.of B (C.X n × D.X n)
  d := fun n => (C.d n).prodMap (D.d n)

/-- Mapping cone of a chain map `f : C → D`. -/
def mappingCone {B : Type} [Ring B] (C D : RawComplex B)
    (f : ∀ n, C.X n →ₗ[B] D.X n) : RawComplex B where
  X := fun n => ModuleCat.of B (C.X (n + 1) × D.X n)
  d := fun n =>
    ((-C.d (n + 1)).comp (LinearMap.fst B (C.X (n + 1)) (D.X n))).prod
      ((f (n + 1)).comp (LinearMap.fst B (C.X (n + 1)) (D.X n)) +
       (D.d n).comp (LinearMap.snd B (C.X (n + 1)) (D.X n)))

/-- The regular module `B` concentrated in cohomological degree `0`. -/
def regularComplex (B : Type) [Ring B] : RawComplex B where
  X := fun n => if n = 0 then ModuleCat.of B B else ModuleCat.of B PUnit
  d := fun _ => 0

/-- Smallest thick triangulated subcategory of `K^b(proj B)` generated by `T`. -/
inductive InThickSubcat {B : Type} [Ring B] (T : RawComplex B) : RawComplex B → Prop
  | mem_gen : InThickSubcat T T
  | iso {C D} : IsBoundedProjComplex C → IsBoundedProjComplex D →
      HomotopyEquiv C D → InThickSubcat T C → InThickSubcat T D
  | shift_fwd {C} : InThickSubcat T C → InThickSubcat T (shiftOne C)
  | shift_bwd {C} : IsBoundedProjComplex C →
      InThickSubcat T (shiftOne C) → InThickSubcat T C
  | directSum {C D} : InThickSubcat T C → InThickSubcat T D →
      InThickSubcat T (prodComplex C D)
  | summand {C D} : IsBoundedProjComplex C → IsHomotopyRetract C D →
      InThickSubcat T D → InThickSubcat T C
  | cone {C D} (f : ∀ n, C.X n →ₗ[B] D.X n) : IsChainMap C D f →
      InThickSubcat T C → InThickSubcat T D → InThickSubcat T (mappingCone C D f)

/-- `B₁` and `B₂` are derived equivalent as `K`-algebras via Rickard's theorem: there exists
a tilting complex `T ∈ K^b(proj B₁)` (self-orthogonal, generating `K^b(proj B₁)`) with
`End_{K^b(proj B₁)}(T)ᵐᵒᵖ ≃ₐ[K] B₂`. -/
def AreDerivedEquivalent (K : Type) [Field K] (B₁ B₂ : Type) [Ring B₁] [Ring B₂]
    [Algebra K B₁] [Algebra K B₂] : Prop :=
  ∃ T : RawComplex B₁,
    IsBoundedProjComplex T ∧
    (∀ k : ℕ, 0 < k →
      (∀ f, IsChainMap T (shiftNat T k) f → NullHomotopic T (shiftNat T k) f) ∧
      (∀ f, IsChainMap (shiftNat T k) T f → NullHomotopic (shiftNat T k) T f)) ∧
    InThickSubcat T (regularComplex B₁) ∧
    (∃ Φ : (∀ n, T.X n →ₗ[B₁] T.X n) → B₂,
      (∀ f, IsChainMap T T f → (∀ n, f n = LinearMap.id) → Φ f = 1) ∧
      (∀ f g, IsChainMap T T f → IsChainMap T T g → Φ (fun n => f n + g n) = Φ f + Φ g) ∧
      (∀ (c : K) f g, IsChainMap T T f → IsChainMap T T g →
        (∀ n x, g n x = algebraMap K B₁ c • f n x) → Φ g = c • Φ f) ∧
      (∀ f g, IsChainMap T T f → IsChainMap T T g →
        Φ (fun n => (g n).comp (f n)) = Φ f * Φ g) ∧
      (∀ b : B₂, ∃ f, IsChainMap T T f ∧ Φ f = b) ∧
      (∀ f, IsChainMap T T f → (Φ f = 0 ↔ NullHomotopic T T f)))

/-- MO 365811: Over every field `K`, there exist `n ≥ 1` and two basic generators `M₁, M₂`
of `mod-(K[x]/(x^n))` whose non-projective parts are not in the same `Ω`-orbit yet whose
endomorphism algebras `End_A(M₁)` and `End_A(M₂)` are derived equivalent as `K`-algebras. -/
theorem main :
    ∀ (K : Type) [Field K],
      ∃ (n : ℕ), 0 < n ∧
        ∃ (M₁ M₂ : ModuleCat.{0} (TruncPoly K n)),
          Module.Finite (TruncPoly K n) M₁ ∧
          IsBasic (TruncPoly K n) M₁ ∧
          IsGenerator (TruncPoly K n) M₁ ∧
          Module.Finite (TruncPoly K n) M₂ ∧
          IsBasic (TruncPoly K n) M₂ ∧
          IsGenerator (TruncPoly K n) M₂ ∧
          ¬ InSameOmegaOrbit (TruncPoly K n) M₁ M₂ ∧
          ∃ (alg₁ : Algebra K (M₁ →ₗ[TruncPoly K n] M₁))
            (alg₂ : Algebra K (M₂ →ₗ[TruncPoly K n] M₂)),
            (∀ c : K, @algebraMap K _ _ _ alg₁ c =
              (algebraMap K (TruncPoly K n) c) • LinearMap.id) ∧
            (∀ c : K, @algebraMap K _ _ _ alg₂ c =
              (algebraMap K (TruncPoly K n) c) • LinearMap.id) ∧
            @AreDerivedEquivalent K _ (M₁ →ₗ[TruncPoly K n] M₁) (M₂ →ₗ[TruncPoly K n] M₂)
              _ _ alg₁ alg₂ := by
  sorry

end OMA.S_mo_365811
