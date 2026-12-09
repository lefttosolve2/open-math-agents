import Mathlib

/-!
# Automorphisms of Nilmanifolds

Source: https://mathoverflow.net/questions/164460

Let `g` be an `n`-dimensional rational nilpotent Lie algebra with nilpotency step `s`
(`lowerCentralSeries ℚ g g s = ⊥`), equipped with a `ℚ`-basis `b : Module.Basis (Fin n) ℚ g`.
Its simply connected nilpotent Lie group `G` is modeled in exponential coordinates on `g` (over
`ℚ`) and on `Fin n → ℝ` (via `ℝ ⊗[ℚ] g` over `ℝ`) by the exact Baker-Campbell-Hausdorff (BCH)
group law `bch s` (Dynkin's finite formula).

This statement resolves every part of MO 164460:
1. `(g, bch s)` and `(Fin n → ℝ, realBCH b s)` are groups, and `(Fin n → ℝ, realBCH b s)` is a
   smooth (`C^∞`) real Lie group.
2. Hyperbolicity is completely unnecessary: there exists a positive integer `M` (giving a diagonal
   sublattice `Γ₀ = {(M z₁, ..., M zₙ) : zᵢ ∈ ℤ} ⊆ ℤ^n` with equal rational scalings `qᵢ = M`)
   such that `Γ₀` is simultaneously a `ℤ`-Lie subalgebra of `g` and a subgroup under `bch s`, its
   real image `Γ_ℝ ⊆ Fin n → ℝ` is a discrete cocompact subgroup of `G`, and **every** Lie algebra
   automorphism `A : g ≃ₗ⁅ℚ⁆ g` whose matrix in basis `b` lies in `GL(n, ℤ)` (in particular
   `SL(n, ℤ)`), hyperbolic or not, satisfies `A(Γ₀) = Γ₀` already with `m = 1`, extends to a `C^∞`
   Lie group automorphism of `G` preserving `Γ_ℝ`, and induces a homeomorphism of the compact
   nilmanifold `Γ_ℝ \ G`.
3. For any diagonal sublattice `Γ₀ = {(q₁ z₁, ..., qₙ zₙ) : zᵢ ∈ ℤ}` with arbitrary positive
   integer scalings `qᵢ > 0` and any `A` with matrix in `GL(n, ℤ)` (without hyperbolicity), there
   exists `m > 0` such that `A^[m](Γ₀) = Γ₀`.
4. Clarifying the OP's side remark: if `A` is hyperbolic (no complex eigenvalue on the unit
   circle), then no nonzero vector `q : Fin n → ℚ` satisfies `A^m(q) = q` for any `m > 0`.
-/

namespace OMA.S_mo_164460

open scoped TensorProduct Matrix

/-- Convolution (word-concatenation) product on formal noncommutative series `List α → ℚ`. -/
def wordMul {α : Type*} (f g : List α → ℚ) (w : List α) : ℚ :=
  ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i)

/-- Iterated convolution power `f^{*n}` on `List α → ℚ`. -/
def wordPow {α : Type*} (f : List α → ℚ) : ℕ → (List α → ℚ)
  | 0 => fun w => if w = [] then 1 else 0
  | n + 1 => wordMul f (wordPow f n)

/-- Formal exponential series `exp(e_b)` of a generator `b : Bool`. -/
def expGen (b : Bool) (w : List Bool) : ℚ :=
  if w.all (· == b) then (1 : ℚ) / (w.length.factorial : ℚ) else 0

/-- Formal series `exp(X) * exp(Y)` on words over `Bool` (`false = X`, `true = Y`). -/
def expProd : List Bool → ℚ :=
  wordMul (expGen false) (expGen true)

/-- Positive-degree part `exp(X) * exp(Y) - 1`. -/
def expProdPos (w : List Bool) : ℚ :=
  if w = [] then 0 else expProd w

/-- Exact rational coefficient of a word `w` in `log(exp(X) * exp(Y))`. -/
def logExpProd (w : List Bool) : ℚ :=
  ∑ n ∈ Finset.Icc 1 w.length, ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * wordPow expProdPos n w

/-- Left-normed iterated Lie bracket evaluation of a word over `Bool` (`false ↦ x`, `true ↦ y`). -/
def evalWord {L : Type*} [LieRing L] (x y : L) : List Bool → L
  | [] => 0
  | b :: bs => bs.foldl (fun acc c => ⁅acc, if c then y else x⁆) (if b then y else x)

/-- All nonempty words of length `≤ s` over `Bool`. -/
def wordsUpTo (s : ℕ) : Finset (List Bool) :=
  (Finset.Icc 1 s).biUnion fun k =>
    (Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset Bool)).image List.ofFn

/-- Dynkin's explicit Baker-Campbell-Hausdorff product up to nilpotency step `s`. -/
def bch {L : Type*} [LieRing L] [Module ℚ L] (s : ℕ) (x y : L) : L :=
  ∑ w ∈ wordsUpTo s, (logExpProd w / (w.length : ℚ)) • evalWord x y w

/-- A subset `S ⊆ g` is a `ℤ`-Lie subalgebra (closed under `0`, `+`, `-`, and `⁅·, ·⁆`). -/
def IsIntLieSubalgebra {g : Type*} [LieRing g] (S : Set g) : Prop :=
  (0 : g) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ x ∈ S, -x ∈ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)

/-- A subset `S ⊆ g` is a subgroup under the BCH group law `bch s`. -/
def IsBCHSubgroup {g : Type*} [LieRing g] [Module ℚ g] (s : ℕ) (S : Set g) : Prop :=
  (0 : g) ∈ S ∧ (∀ x ∈ S, -x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, bch s x y ∈ S)

/-- The integer coordinate lattice `ℤ^n ⊂ g` with respect to a `ℚ`-basis `b`. -/
def coordLattice {n : ℕ} {g : Type*} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) : Set g :=
  {x | ∀ i, ∃ z : ℤ, b.repr x i = (z : ℚ)}

/-- The diagonal sublattice `{(q₁ z₁, ..., qₙ zₙ) : zᵢ ∈ ℤ}` in basis `b`. -/
def diagSublattice {n : ℕ} {g : Type*} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (q : Fin n → ℚ) : Set g :=
  {x | ∃ z : Fin n → ℤ, x = ∑ i, (q i * (z i : ℚ)) • b i}

/-- Coordinate embedding of `g` into `Fin n → ℝ` via a `ℚ`-basis `b`. -/
noncomputable def realEmbed {n : ℕ} {g : Type*} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (x : g) : Fin n → ℝ :=
  fun i => (b.repr x i : ℝ)

/-- Real BCH group law on `Fin n → ℝ` transported from `ℝ ⊗[ℚ] g` via `b.baseChange ℝ`. -/
noncomputable def realBCH {n : ℕ} {g : Type*} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  let e := (b.baseChange ℝ).equivFun
  e (bch s (e.symm x) (e.symm y))

/-- Realification of a `ℚ`-Lie algebra automorphism `A` in basis `b`. -/
noncomputable def realAuto {n : ℕ} {g : Type*} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) (x : Fin n → ℝ) : Fin n → ℝ :=
  (LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)).map (algebraMap ℚ ℝ) *ᵥ x

/-- A subset `Γ ⊆ Fin n → ℝ` is a subgroup under `realBCH b s`. -/
def IsRealBCHSubgroup {n : ℕ} {g : Type*} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (Γ : Set (Fin n → ℝ)) : Prop :=
  (0 : Fin n → ℝ) ∈ Γ ∧ (∀ x ∈ Γ, -x ∈ Γ) ∧ (∀ x ∈ Γ, ∀ y ∈ Γ, realBCH b s x y ∈ Γ)

/-- Left-coset relation on `G = (Fin n → ℝ, realBCH b s)` defining the nilmanifold `Γ \ G`. -/
def nilmanifoldRel {n : ℕ} {g : Type*} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (Γ : Set (Fin n → ℝ))
    (x y : Fin n → ℝ) : Prop :=
  ∃ γ ∈ Γ, y = realBCH b s γ x

/-- `A` has integer matrix entries and determinant `±1` in basis `b` (`GL(n, ℤ)`, incl. `SL`). -/
def HasIntUnimodularMatrix {n : ℕ} {g : Type*} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℤ,
    IsUnit M.det ∧ LinearMap.toMatrix b b (A : g →ₗ[ℚ] g) = M.map (algebraMap ℤ ℚ)

/-- `A` is hyperbolic: its complexified matrix has no eigenvalue of modulus `1`. -/
def IsHyperbolic {n : ℕ} {g : Type*} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) : Prop :=
  ∀ (lam : ℂ) (v : Fin n → ℂ), v ≠ 0 →
    (LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)).map (algebraMap ℚ ℂ) *ᵥ v = lam • v → ‖lam‖ ≠ 1

theorem main :
    ∀ (n : ℕ) (g : Type) [LieRing g] [LieAlgebra ℚ g]
      (b : Module.Basis (Fin n) ℚ g) (s : ℕ),
      LieModule.lowerCentralSeries ℚ g g s = ⊥ →
      -- (1) BCH group laws on `g` and smooth Lie group structure on `G = (Fin n → ℝ, realBCH b s)`
      ((∀ x y z : g, bch s (bch s x y) z = bch s x (bch s y z)) ∧
       (∀ x : g, bch s x 0 = x ∧ bch s 0 x = x) ∧
       (∀ x : g, bch s x (-x) = 0 ∧ bch s (-x) x = 0) ∧
       (∀ x y z : Fin n → ℝ,
          realBCH b s (realBCH b s x y) z = realBCH b s x (realBCH b s y z)) ∧
       (∀ x : Fin n → ℝ, realBCH b s x 0 = x ∧ realBCH b s 0 x = x) ∧
       (∀ x : Fin n → ℝ, realBCH b s x (-x) = 0 ∧ realBCH b s (-x) x = 0) ∧
       ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin n → ℝ) => realBCH b s p.1 p.2) ∧
       ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => -x)) ∧
      -- (2) Uniform diagonal sublattice `Γ₀ = M · ℤ^n`, invariant under EVERY `A ∈ GL(n, ℤ)`
      --     with `m = 1` and NO hyperbolicity assumption
      (∃ M : ℕ, 0 < M ∧
        let q : Fin n → ℚ := fun _ => (M : ℚ)
        let Γ₀ : Set g := diagSublattice b q
        let Γ_ℝ : Set (Fin n → ℝ) := realEmbed b '' Γ₀
        Γ₀ ⊆ coordLattice b ∧
        IsIntLieSubalgebra Γ₀ ∧
        IsBCHSubgroup s Γ₀ ∧
        IsRealBCHSubgroup b s Γ_ℝ ∧
        DiscreteTopology Γ_ℝ ∧
        CompactSpace (Quot (nilmanifoldRel b s Γ_ℝ)) ∧
        ∀ A : g ≃ₗ⁅ℚ⁆ g, HasIntUnimodularMatrix b A →
          A '' Γ₀ = Γ₀ ∧
          ContDiff ℝ (⊤ : ℕ∞) (realAuto b A) ∧
          ContDiff ℝ (⊤ : ℕ∞) (realAuto b A.symm) ∧
          (∀ x : Fin n → ℝ, realAuto b A (realAuto b A.symm x) = x) ∧
          (∀ x : Fin n → ℝ, realAuto b A.symm (realAuto b A x) = x) ∧
          (∀ x y : Fin n → ℝ,
            realAuto b A (realBCH b s x y) = realBCH b s (realAuto b A x) (realAuto b A y)) ∧
          realAuto b A '' Γ_ℝ = Γ_ℝ ∧
          ∃ fA : Homeomorph (Quot (nilmanifoldRel b s Γ_ℝ)) (Quot (nilmanifoldRel b s Γ_ℝ)),
            ∀ x : Fin n → ℝ, fA (Quot.mk _ x) = Quot.mk _ (realAuto b A x)) ∧
      -- (3) Arbitrary positive-integer diagonal sublattice preserved by some power `A^[m]`
      (∀ (q : Fin n → ℕ), (∀ i, 0 < q i) →
        ∀ A : g ≃ₗ⁅ℚ⁆ g, HasIntUnimodularMatrix b A →
          ∃ m : ℕ, 0 < m ∧
            (A^[m]) '' diagSublattice b (fun i => (q i : ℚ)) =
              diagSublattice b (fun i => (q i : ℚ))) ∧
      -- (4) Refutation of the OP's side remark `A^m(q₁, ..., qₙ) = (q₁, ..., qₙ)` for hyperbolic A
      (∀ A : g ≃ₗ⁅ℚ⁆ g, IsHyperbolic b A →
        ∀ (q : Fin n → ℚ), q ≠ 0 → ∀ m : ℕ, 0 < m →
          ((LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)) ^ m) *ᵥ q ≠ q) := by
  sorry

end OMA.S_mo_164460
