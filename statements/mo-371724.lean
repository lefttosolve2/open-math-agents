import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Symmetric Quiver Algebras and Trivial Extensions (`mo-371724`)

Formalization of the concrete algebraic theory and obstructions answering MathOverflow 371724
(*An intelligent ant living on a symmetric quiver algebra - Does it have a way to find out
whether it lives on a trivial extension?*):

1. **Trivial extension algebra `TrivExt K B`**: For any algebra `B` over a field `K`, the
   trivial extension `T(B) = B ⊕ D(B)` (`D(B) = Module.Dual K B`) with multiplication
   `(a, q) * (a', q') = (a * a', a · q' + q · a')` is an associative unital `K`-algebra.
2. **Every trivial extension is a symmetric Frobenius algebra**: The canonical `K`-linear
   trace form `λ(a, q) = q(1)` is symmetric (`λ(u * v) = λ(v * u)`) and nondegenerate
   (`(∀ v, λ(u * v) = 0) → u = 0`).
3. **Positive example (`K[x]/(x²) ≅ T(K)`)**: The dual-number algebra `DualNumbers K`
   (`K[x]/(x²)`) is explicitly isomorphic as a `K`-algebra to `TrivExt K K`.
4. **Negative example & parity obstruction (`K[x]/(x³) ≇ T(B)`)**: The 3-dimensional
   truncated polynomial algebra `TruncPoly3 K` (`K[x]/(x³)`) is a symmetric Frobenius algebra
   (via `τ(a₀, a₁, a₂) = a₂`), yet is NOT isomorphic as a `K`-algebra to `TrivExt K B` for ANY
   `K`-algebra `B` (since `dim_K T(B) = 2 dim_K B` is always even while `dim_K K[x]/(x³) = 3`).
5. **Derived-equivalence Cartan parity obstruction**: For any Cartan matrix `C : Fin r → Fin r → ℤ`,
   the Cartan matrix `C + Cᵀ` of a trivial extension `T(B)` defines an even quadratic form
   `∑ i, ∑ j, v i * (C i j + C j i) * v j` on `ℤ^r`; hence no unimodular congruence of
   `C + Cᵀ` can ever represent an odd Cartan invariant such as `3` (the Cartan invariant of
   `K[x]/(x³)`).
-/

namespace OMA.S_mo_371724

universe u

/-- Left `B`-action on `D(B) = Module.Dual K B`: `(a • q)(x) = q(x * a)`. -/
def dualLeftAct {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (a : B) (q : Module.Dual K B) : Module.Dual K B where
  toFun x := q (x * a)
  map_add' x y := by rw [add_mul, map_add]
  map_smul' c x := by rw [Algebra.smul_mul_assoc, map_smul]; rfl

/-- Right `B`-action on `D(B) = Module.Dual K B`: `(q • a)(x) = q(a * x)`. -/
def dualRightAct {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (q : Module.Dual K B) (a : B) : Module.Dual K B where
  toFun x := q (a * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' c x := by rw [Algebra.mul_smul_comm, map_smul]; rfl

/-- Underlying type of the trivial extension algebra `T(B) = B ⊕ D(B)`. -/
structure TrivExt (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] where
  fst : B
  snd : Module.Dual K B

/-- Multiplication on `T(B) = B ⊕ D(B)`: `(a, q)(a', q') = (a * a', a · q' + q · a')`. -/
def trivExtMul {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (u v : TrivExt K B) : TrivExt K B :=
  ⟨u.fst * v.fst, dualLeftAct u.fst v.snd + dualRightAct u.snd v.fst⟩

/-- Canonical trace functional `λ(a, q) = q(1)` on `T(B)`. -/
def trivExtTrace {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (u : TrivExt K B) : K :=
  u.snd 1

/-- The 2-dimensional algebra `K[x]/(x²)` of dual numbers over `K`. -/
structure DualNumbers (K : Type u) [Field K] where
  a0 : K
  a1 : K

/-- Multiplication on `K[x]/(x²)`: `(a₀ + a₁ x)(b₀ + b₁ x) = a₀ b₀ + (a₀ b₁ + a₁ b₀) x`. -/
def dualNumMul {K : Type u} [Field K] (u v : DualNumbers K) : DualNumbers K :=
  ⟨u.a0 * v.a0, u.a0 * v.a1 + u.a1 * v.a0⟩

/-- The 3-dimensional symmetric algebra `K[x]/(x³)` over `K`. -/
structure TruncPoly3 (K : Type u) [Field K] where
  a0 : K
  a1 : K
  a2 : K

/-- Multiplication on `K[x]/(x³)`. -/
def truncPoly3Mul {K : Type u} [Field K] (u v : TruncPoly3 K) : TruncPoly3 K :=
  ⟨u.a0 * v.a0, u.a0 * v.a1 + u.a1 * v.a0, u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0⟩

/-- A `K`-algebra isomorphism between `DualNumbers K` and `TrivExt K K`. -/
def IsDualNumTrivExtIso (K : Type u) [Field K]
    (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K) : Prop :=
  (∀ x, g (f x) = x) ∧
  (∀ y, f (g y) = y) ∧
  (∀ x y, f (dualNumMul x y) = trivExtMul (f x) (f y)) ∧
  (∀ c x, f ⟨c * x.a0, c * x.a1⟩ = ⟨c * (f x).fst, c • (f x).snd⟩) ∧
  (∀ x y, f ⟨x.a0 + y.a0, x.a1 + y.a1⟩ = ⟨(f x).fst + (f y).fst, (f x).snd + (f y).snd⟩)

/-- A `K`-linear bijection between `TruncPoly3 K` and `TrivExt K B` (witnessing `K`-algebra
    isomorphism implies `K`-linear isomorphism). -/
def IsTruncPoly3LinearEquiv {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K) : Prop :=
  (∀ x, g (f x) = x) ∧
  (∀ y, f (g y) = y) ∧
  (∀ x y, f ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2⟩ =
    ⟨(f x).fst + (f y).fst, (f x).snd + (f y).snd⟩) ∧
  (∀ c x, f ⟨c * x.a0, c * x.a1, c * x.a2⟩ =
    ⟨c • (f x).fst, c • (f x).snd⟩)

/-- Main theorem (`mo-371724`):
    1. **Associativity & unit of `T(B)`**: `trivExtMul` is associative with two-sided unit
       `⟨1, 0⟩`, and the ideal `0 ⊕ D(B)` has square zero (`trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩`).
    2. **Symmetric Frobenius property of `T(B)`**: `trivExtTrace` is symmetric
       (`trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u)`) and nondegenerate
       (`(∀ v, trivExtTrace (trivExtMul u v) = 0) → u = ⟨0, 0⟩`).
    3. **Positive example**: For every field `K`, `K[x]/(x²)` is isomorphic as a `K`-algebra to
       `TrivExt K K`.
    4. **Negative example (`K[x]/(x³)`)**: For every field `K`, `TruncPoly3 K` is a symmetric
       Frobenius algebra (via `τ(a₀, a₁, a₂) = a₂`), yet there is NO `K`-algebra `B` admitting a
       `K`-linear isomorphism (hence no `K`-algebra isomorphism) `TruncPoly3 K ≅ TrivExt K B`.
    5. **Derived-equivalence Cartan parity obstruction**: For every `r : ℕ`, every Cartan matrix
       `C : Fin r → Fin r → ℤ`, and every vector `v : Fin r → ℤ`, the Cartan quadratic form
       `∑ i, ∑ j, v i * (C i j + C j i) * v j` of `T(B)` is even, and therefore can never equal
       `3` (the Cartan invariant of `K[x]/(x³)`). -/
theorem main :
    (∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v w : TrivExt K B,
        trivExtMul (trivExtMul u v) w = trivExtMul u (trivExtMul v w)) ∧
      (∀ u : TrivExt K B, trivExtMul ⟨1, 0⟩ u = u ∧ trivExtMul u ⟨1, 0⟩ = u) ∧
      (∀ q q' : Module.Dual K B, trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩)) ∧
    (∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v : TrivExt K B,
        trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u)) ∧
      (∀ u : TrivExt K B,
        (∀ v : TrivExt K B, trivExtTrace (trivExtMul u v) = 0) → u = ⟨0, 0⟩)) ∧
    (∀ (K : Type u) [Field K],
      ∃ (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K),
        IsDualNumTrivExtIso K f g) ∧
    (∀ (K : Type u) [Field K],
      (∀ u v : TruncPoly3 K, (truncPoly3Mul u v).a2 = (truncPoly3Mul v u).a2) ∧
      (∀ u : TruncPoly3 K, (∀ v : TruncPoly3 K, (truncPoly3Mul u v).a2 = 0) → u = ⟨0, 0, 0⟩) ∧
      (∀ (B : Type u) [Ring B] [Algebra K B]
        (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K),
        ¬ IsTruncPoly3LinearEquiv f g)) ∧
    (∀ (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ),
      Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ∧
      (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ≠ 3) := by
  sorry

end OMA.S_mo_371724
