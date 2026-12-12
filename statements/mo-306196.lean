import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace OMA.S_mo_306196

noncomputable section

/-- A 1-cocycle of the additive monoid `ℕ` with values in a group `G` acted on by `φ : G →* G`. -/
def IsMonoidOneCocycle (G : Type) [Group G] (φ : G →* G) (c : ℕ → G) : Prop :=
  c 0 = 1 ∧ ∀ m n : ℕ, c (m + n) = c m * (φ^[m]) (c n)

/-- Two 1-cocycles `c₁, c₂ : ℕ → G` are cohomologous in `H¹(ℕ, G)` when related by a coboundary. -/
def IsCohomologous (G : Type) [Group G] (φ : G →* G) (c₁ c₂ : ℕ → G) : Prop :=
  ∃ B : G, ∀ n : ℕ, c₂ n = B⁻¹ * c₁ n * (φ^[n]) B

/-- Triviality of the pointed monoid cohomology set `H¹(ℕ, G) = 1`. -/
def HasTrivialMonoidH1 (G : Type) [Group G] (φ : G →* G) : Prop :=
  ∀ c : ℕ → G, IsMonoidOneCocycle G φ c → IsCohomologous G φ c (fun _ => 1)

/-- A field `K` is separably closed if every nonconstant separable polynomial over `K` has a root. -/
def IsSeparablyClosedField (K : Type) [Field K] : Prop :=
  ∀ f : Polynomial K, 1 ≤ f.natDegree → f.Separable → ∃ x : K, f.eval x = 0

/-- Restriction of a group endomorphism `φ` to an invariant subgroup `H`. -/
def restrictEndo {G : Type} [Group G] (φ : G →* G) (H : Subgroup G)
    (hH : ∀ g ∈ H, φ g ∈ H) : H →* H where
  toFun g := ⟨φ g.1, hH g.1 g.2⟩
  map_one' := Subtype.ext φ.map_one
  map_mul' x y := Subtype.ext (φ.map_mul x.1 y.1)

/-- Coordinatewise endomorphism on a split torus `Fin d → Kˣ`. -/
def torusEndo (d : ℕ) {K : Type} [Field K] (φ : K →+* K) :
    (Fin d → Kˣ) →* (Fin d → Kˣ) where
  toFun v i := Units.map φ.toMonoidHom (v i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

/-- Upper-triangular matrix predicate (Borel subgroup `B_n`). -/
def IsUpperTriangular {n : ℕ} {K : Type} [CommRing K] (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

/-- Upper-unitriangular matrix predicate (maximal unipotent subgroup `U_n`). -/
def IsUnitriangular {n : ℕ} {K : Type} [CommRing K] (M : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUpperTriangular M ∧ ∀ i : Fin n, M i i = 1

/-- Orthogonal matrix predicate (`O_n`: `Mᵀ * M = 1`). -/
def IsOrthogonal {n : ℕ} {K : Type} [CommRing K] (M : Matrix (Fin n) (Fin n) K) : Prop :=
  M.transpose * M = 1

/-- Monoid cohomology `H¹(ℕ, G(k_E^sep)) = 1` for linear algebraic groups under Frobenius.
Covers: (1) cocycle / Lang-map characterization `B = A · φ(B)`;
(2) extension, quotient, and product closure;
(3) triviality for `𝔾_a`, `𝔾_m`, and all split tori `𝔾_m^d` over any separably closed field of char `p`;
(4) triviality for all unipotent groups `U_n` and Borel subgroups `B_n`;
(5) unconditional triviality for `GL_2` and `SL_2`, plus for all `n ≥ 1` that `GL_n` implies
    `SL_n` and `PGL_n` and is equivalent to every étale `φ`-module admitting an invariant basis;
(6) necessity of connectedness: nontrivial constant groups and disconnected orthogonal groups `O_n`
    in odd characteristic have nontrivial `H¹(ℕ, -)`. -/
theorem main :
    (∀ (G : Type) [Group G] (φ : G →* G),
      HasTrivialMonoidH1 G φ ↔ ∀ A : G, ∃ B : G, B = A * φ B) ∧
    (∀ (N G Q : Type) [Group N] [Group G] [Group Q]
      (φN : N →* N) (φG : G →* G) (φQ : Q →* Q)
      (ι : N →* G) (π : G →* Q),
      Function.Injective ι →
      Function.Surjective π →
      (∀ g : G, g ∈ π.ker ↔ ∃ x : N, ι x = g) →
      (∀ x : N, ι (φN x) = φG (ι x)) →
      (∀ g : G, π (φG g) = φQ (π g)) →
      HasTrivialMonoidH1 N φN →
      HasTrivialMonoidH1 Q φQ →
      HasTrivialMonoidH1 G φG) ∧
    (∀ (G Q : Type) [Group G] [Group Q] (φG : G →* G) (φQ : Q →* Q) (π : G →* Q),
      Function.Surjective π →
      (∀ g : G, π (φG g) = φQ (π g)) →
      HasTrivialMonoidH1 G φG →
      HasTrivialMonoidH1 Q φQ) ∧
    (∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] (φ₁ : G₁ →* G₁) (φ₂ : G₂ →* G₂),
      HasTrivialMonoidH1 (G₁ × G₂) (φ₁.prodMap φ₂) ↔
      HasTrivialMonoidH1 G₁ φ₁ ∧ HasTrivialMonoidH1 G₂ φ₂) ∧
    (∀ (K : Type) [Field K] (p r : ℕ) [ExpChar K p],
      Nat.Prime p → 1 ≤ r → IsSeparablyClosedField K →
      let φ := iterateFrobenius K p r;
      HasTrivialMonoidH1 (Multiplicative K) (AddMonoidHom.toMultiplicative φ.toAddMonoidHom) ∧
      HasTrivialMonoidH1 Kˣ (Units.map φ.toMonoidHom) ∧
      (∀ d : ℕ, HasTrivialMonoidH1 (Fin d → Kˣ) (torusEndo d φ))) ∧
    (∀ (K : Type) [Field K] (p r : ℕ) [ExpChar K p],
      Nat.Prime p → 1 ≤ r → IsSeparablyClosedField K →
      let φ := iterateFrobenius K p r;
      ∀ n : ℕ,
        (∃ (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
          (hU : ∀ g ∈ U, Matrix.GeneralLinearGroup.map φ g ∈ U),
          (∀ g, g ∈ U ↔ IsUnitriangular g.val) ∧
          HasTrivialMonoidH1 U (restrictEndo (Matrix.GeneralLinearGroup.map φ) U hU)) ∧
        (∃ (B : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
          (hB : ∀ g ∈ B, Matrix.GeneralLinearGroup.map φ g ∈ B),
          (∀ g, g ∈ B ↔ IsUpperTriangular g.val) ∧
          HasTrivialMonoidH1 B (restrictEndo (Matrix.GeneralLinearGroup.map φ) B hB))) ∧
    (∀ (K : Type) [Field K] (p r : ℕ) [ExpChar K p],
      Nat.Prime p → 1 ≤ r → IsSeparablyClosedField K →
      let φ := iterateFrobenius K p r;
      HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin 2) K)
        (Matrix.GeneralLinearGroup.map φ) ∧
      HasTrivialMonoidH1 (Matrix.SpecialLinearGroup (Fin 2) K)
        (Matrix.SpecialLinearGroup.map φ) ∧
      (∀ n : ℕ, 1 ≤ n →
        (HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K)
          (Matrix.GeneralLinearGroup.map φ) →
          HasTrivialMonoidH1 (Matrix.SpecialLinearGroup (Fin n) K)
            (Matrix.SpecialLinearGroup.map φ) ∧
          ∃ (φP : (Matrix.GeneralLinearGroup (Fin n) K ⧸
              Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K)) →*
              (Matrix.GeneralLinearGroup (Fin n) K ⧸
              Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K))),
            (∀ g, φP (QuotientGroup.mk g) =
              QuotientGroup.mk (Matrix.GeneralLinearGroup.map φ g)) ∧
            HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K ⧸
              Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K)) φP) ∧
        (HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K)
          (Matrix.GeneralLinearGroup.map φ) ↔
          ∀ A : Matrix.GeneralLinearGroup (Fin n) K,
            ∃ B : Matrix.GeneralLinearGroup (Fin n) K,
              ∀ j : Fin n,
                A.val.mulVec (fun i => φ (B.val i j)) = fun i => B.val i j))) ∧
    (∀ (F : Type) [Group F] [Nontrivial F], ¬ HasTrivialMonoidH1 F (MonoidHom.id F)) ∧
    (∀ (K : Type) [Field K] (p r : ℕ) [ExpChar K p],
      Nat.Prime p → p ≠ 2 → 1 ≤ r →
      let φ := iterateFrobenius K p r;
      ∀ n : ℕ, 1 ≤ n →
        ∃ (O : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
          (hO : ∀ g ∈ O, Matrix.GeneralLinearGroup.map φ g ∈ O),
          (∀ g, g ∈ O ↔ IsOrthogonal g.val) ∧
          ¬ HasTrivialMonoidH1 O (restrictEndo (Matrix.GeneralLinearGroup.map φ) O hO)) := by
  sorry

end

end OMA.S_mo_306196
