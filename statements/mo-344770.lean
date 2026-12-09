import Mathlib

/-!
# MathOverflow 344770: Basic example in the theory of adic spaces

Source: https://mathoverflow.net/questions/344770

Question (MathOverflow 344770):
Does there exist an example of Huber pairs `(A, A°)` and `(B, B⁺)` such that `Spa(B, B⁺)` is a
rational open of `Spa(A, A°)` and `B⁺ ≠ B°`, with `A` Tate and sheafy? In particular, can such
examples occur when `A` is perfect of characteristic `p`?

Formalization notes:
- A Tate Huber ring is a topological commutative ring `A` admitting a ring of definition `A₀` and a
  pseudo-uniformizer `ϖ ∈ Aˣ ∩ A₀` such that `{ϖ^m A₀ | m : ℕ}` is a neighborhood basis of `0`.
- `powerBoundedSet A` is `A°`, the set of elements whose powers form a bounded subset of `A`.
- A ring of integral elements `A⁺` is an open, integrally closed subring of `A` contained in `A°`.
- Points of `Spa(A, A⁺)` are continuous valuations `v : Valuation A Γ` (in the standard Huber sense
  that `{x | v x < v a}` is open whenever `v a ≠ 0`) with `v(a) ≤ 1` for all `a ∈ A⁺`.
- Rational localizations `(B, B⁺, φ)` of `(A, A⁺)` at `(T, s)` are defined intrinsically by Huber's
  universal property among complete Hausdorff Tate Huber pairs.
- `IsSheafy A` states that for every ring of integral elements `A⁺` of `A`, rational localizations
  exist and the structure presheaf on rational subsets of `Spa(A, A⁺)` satisfies the sheaf axiom
  (injectivity, gluing, and strictness / topological embedding) for every finite rational cover of
  every rational subset.
- `main` asserts the existence of a complete, sheafy, perfect characteristic-`p` Tate ring `A` and
  a rational localization `(B, B⁺)` of `(A, A°)` with `B⁺ ≠ B°`.
-/

namespace OMA.S_mo_344770

/-- A Tate Huber ring: a topological commutative ring admitting a subring of definition `A₀` and a
pseudo-uniformizer `ϖ ∈ Aˣ ∩ A₀` such that `{ϖ^m A₀ | m : ℕ}` is a neighborhood basis of `0`. -/
def IsTateRing (A : Type u) [CommRing A] [TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
  ∃ (A₀ : Subring A) (ϖ : Aˣ),
    (ϖ : A) ∈ A₀ ∧
    Filter.HasBasis (nhds (0 : A)) (fun _ : ℕ => True)
      (fun m => {x : A | ∃ a ∈ A₀, x = (ϖ : A) ^ m * a})

/-- A complete Hausdorff Tate Huber ring (first-countable, so sequential Cauchy completeness
coincides with completeness in the additive uniformity). -/
def IsCompleteTateRing (A : Type u) [CommRing A] [TopologicalSpace A] : Prop :=
  IsTateRing A ∧
  T2Space A ∧
  ∀ u : ℕ → A,
    (∀ U ∈ nhds (0 : A), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, u m - u n ∈ U) →
    ∃ L : A, Filter.Tendsto u Filter.atTop (nhds L)

/-- A subset `S` of a topological ring `A` is bounded if for every neighborhood `U` of `0` there is
a neighborhood `V` of `0` with `V * S ⊆ U`. -/
def IsBounded {A : Type u} [CommRing A] [TopologicalSpace A] (S : Set A) : Prop :=
  ∀ U ∈ nhds (0 : A), ∃ V ∈ nhds (0 : A), ∀ v ∈ V, ∀ s ∈ S, v * s ∈ U

/-- The set `A°` of power-bounded elements of a topological ring `A`. -/
def powerBoundedSet (A : Type u) [CommRing A] [TopologicalSpace A] : Set A :=
  {x : A | IsBounded {y : A | ∃ n : ℕ, y = x ^ n}}

/-- `Aplus` is a ring of integral elements of `A`: an open, integrally closed subring of `A`
contained in `A°`. -/
def IsRingOfIntegralElements (A : Type u) [CommRing A] [TopologicalSpace A]
    (Aplus : Subring A) : Prop :=
  IsOpen (Aplus : Set A) ∧
  (Aplus : Set A) ⊆ powerBoundedSet A ∧
  ∀ x : A, IsIntegral Aplus x → x ∈ Aplus

/-- Continuity of a valuation on a topological ring `A` (Huber's condition, invariant under
equivalence of valuations and enlarging the value group). -/
def IsContinuousValuation {A : Type u} [CommRing A] [TopologicalSpace A]
    {Γ : Type v} [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ) : Prop :=
  ∀ a : A, v a ≠ 0 → IsOpen {x : A | v x < v a}

/-- A continuous valuation representing a point of the adic spectrum `Spa(A, A⁺)`. -/
structure SpaPoint (A : Type u) [CommRing A] [TopologicalSpace A] (Aplus : Subring A) where
  Γ : Type u
  inst : LinearOrderedCommGroupWithZero Γ
  val : Valuation A Γ
  continuous : IsContinuousValuation val
  bounded : ∀ a ∈ Aplus, val a ≤ 1

/-- Membership of a point `x ∈ Spa(A, A⁺)` in the rational subset `U(T/s)`. -/
def InRational {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    (T : Set A) (s : A) (x : SpaPoint A Aplus) : Prop :=
  letI := x.inst
  x.val s ≠ 0 ∧ ∀ t ∈ T, x.val t ≤ x.val s

/-- Pointwise product of two subsets of a ring (used for intersections of rational subsets). -/
def setMul {A : Type u} [Mul A] (S T : Set A) : Set A :=
  {x : A | ∃ a ∈ S, ∃ b ∈ T, x = a * b}

/-- Huber's universal property characterizing the rational localization `(B, B⁺, φ)` of a Tate
Huber pair `(A, A⁺)` at `(T, s)`. -/
def IsRationalLoc (A : Type u) [CommRing A] [TopologicalSpace A] (Aplus : Subring A)
    (T : Set A) (s : A)
    (B : Type u) [CommRing B] [TopologicalSpace B] (Bplus : Subring B)
    (φ : A →+* B) : Prop :=
  IsCompleteTateRing B ∧
  IsRingOfIntegralElements B Bplus ∧
  Continuous φ ∧
  (∀ a ∈ Aplus, φ a ∈ Bplus) ∧
  (∃ u : Bˣ, (u : B) = φ s ∧ ∀ t ∈ T, φ t * ((u⁻¹ : Bˣ) : B) ∈ Bplus) ∧
  ∀ (C : Type u) [CommRing C] [TopologicalSpace C] (Cplus : Subring C) (ψ : A →+* C),
    IsCompleteTateRing C →
    IsRingOfIntegralElements C Cplus →
    Continuous ψ →
    (∀ a ∈ Aplus, ψ a ∈ Cplus) →
    (∃ v : Cˣ, (v : C) = ψ s ∧ ∀ t ∈ T, ψ t * ((v⁻¹ : Cˣ) : C) ∈ Cplus) →
    ∃! χ : B →+* C, Continuous χ ∧ (∀ b ∈ Bplus, χ b ∈ Cplus) ∧ χ.comp φ = ψ

/-- `A` is a sheafy Tate ring: for every ring of integral elements `A⁺` of `A`, rational
localizations exist and the structure presheaf on rational subsets of `Spa(A, A⁺)` is a sheaf of
topological rings (injectivity, gluing, and strict embedding for every finite rational cover of
every rational subset). -/
def IsSheafy (A : Type u) [CommRing A] [TopologicalSpace A] : Prop :=
  ∀ (Aplus : Subring A), IsRingOfIntegralElements A Aplus →
    (∀ (T : Set A) (s : A), T.Finite → Ideal.span T = ⊤ →
      ∃ (B : Type u) (_ : CommRing B) (_ : TopologicalSpace B) (Bplus : Subring B) (φ : A →+* B),
        IsRationalLoc A Aplus T s B Bplus φ) ∧
    (∀ (T₀ : Set A) (s₀ : A), T₀.Finite → Ideal.span T₀ = ⊤ →
      ∀ (m : ℕ) (T : Fin m → Set A) (s : Fin m → A),
        (∀ i, (T i).Finite ∧ Ideal.span (T i) = ⊤) →
        (∀ x : SpaPoint A Aplus,
          InRational T₀ s₀ x ↔ ∃ i, InRational (T i) (s i) x) →
      ∀ (B : Type u) [CommRing B] [TopologicalSpace B] (Bplus : Subring B) (φ : A →+* B),
        IsRationalLoc A Aplus T₀ s₀ B Bplus φ →
      ∀ (Bi : Fin m → Type u) [∀ i, CommRing (Bi i)] [∀ i, TopologicalSpace (Bi i)]
        (Biplus : ∀ i, Subring (Bi i)) (φi : ∀ i, A →+* Bi i),
        (∀ i, IsRationalLoc A Aplus (T i) (s i) (Bi i) (Biplus i) (φi i)) →
      ∀ (Bij : Fin m → Fin m → Type u) [∀ i j, CommRing (Bij i j)]
        [∀ i j, TopologicalSpace (Bij i j)]
        (Bijplus : ∀ i j, Subring (Bij i j)) (φij : ∀ i j, A →+* Bij i j),
        (∀ i j, IsRationalLoc A Aplus (setMul (insert (s i) (T i)) (insert (s j) (T j)))
          (s i * s j) (Bij i j) (Bijplus i j) (φij i j)) →
      ∃ (res : ∀ i, B →+* Bi i)
        (resL : ∀ i j, Bi i →+* Bij i j)
        (resR : ∀ i j, Bi j →+* Bij i j),
        (∀ i, Continuous (res i) ∧ (∀ b ∈ Bplus, res i b ∈ Biplus i) ∧ (res i).comp φ = φi i) ∧
        (∀ i j, Continuous (resL i j) ∧ (∀ b ∈ Biplus i, resL i j b ∈ Bijplus i j) ∧
          (resL i j).comp (φi i) = φij i j) ∧
        (∀ i j, Continuous (resR i j) ∧ (∀ b ∈ Biplus j, resR i j b ∈ Bijplus i j) ∧
          (resR i j).comp (φi j) = φij i j) ∧
        (∀ b₁ b₂ : B, (∀ i, res i b₁ = res i b₂) → b₁ = b₂) ∧
        (∀ sec : ∀ i, Bi i,
          (∀ i j, resL i j (sec i) = resR i j (sec j)) →
          ∃ b : B, ∀ i, res i b = sec i) ∧
        (∀ U ∈ nhds (0 : B), ∃ V : ∀ i, Set (Bi i),
          (∀ i, V i ∈ nhds (0 : Bi i)) ∧
          ∀ b : B, (∀ i, res i b ∈ V i) → b ∈ U))

/-- There exists a complete, sheafy Tate ring `A` which is perfect of prime characteristic `p`,
together with a rational localization `(B, B⁺)` of `(A, A°)` such that `B⁺ ≠ B°`. -/
theorem main :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (p : ℕ)
      (Aplus : Subring A) (T : Set A) (s : A)
      (B : Type) (_ : CommRing B) (_ : TopologicalSpace B)
      (Bplus : Subring B) (φ : A →+* B),
      IsCompleteTateRing A ∧
      IsSheafy A ∧
      Nat.Prime p ∧ CharP A p ∧ PerfectRing A p ∧
      (Aplus : Set A) = powerBoundedSet A ∧
      IsRingOfIntegralElements A Aplus ∧
      T.Finite ∧ Ideal.span T = ⊤ ∧
      IsRationalLoc A Aplus T s B Bplus φ ∧
      (Bplus : Set B) ≠ powerBoundedSet B := by
  sorry

end OMA.S_mo_344770
