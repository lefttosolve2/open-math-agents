import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_342149

/-!
# Coherent Cohomological Dimension and Surjective Affine Morphisms (MO-342149)

Given a surjective affine morphism `f : X → Y` of quasiprojective varieties, the coherent
cohomological dimension satisfies `cd(X) ≤ cd(Y)` (by Leray / Čech degeneration for affine
morphisms), but the equality `cd(X) = cd(Y)` is **FALSE** in general.

We formalize both the general inequality and the canonical Jouanolou counterexample
`f_n : X_n → ℙ^n` (specifically `f_1 : X_1 → ℙ^1` with `cd(X_1) = 0 < 1 = cd(ℙ^1)`):

1. **Affine Leray / Čech invariance (`cd(X) ≤ cd(Y)`)**: any isomorphism of cochain complexes
   (in particular `C^•(f⁻¹(U), F) ≃ C^•(U, f_* F)` for an affine morphism `f`) preserves exactness
   at every degree.
2. **Jouanolou's affine quadric `X_1 = {A ∈ M_2(k) | A² = A, tr(A) = 1} ≃ {u² + v w = u} ⊂ 𝔸³`**:
   the image morphism `f : X_1 → ℙ^1` is surjective and affine, with explicit `𝔸²`-trivializations
   over the standard affine cover `{U_0, U_1}` of `ℙ^1` glued by `(t, b) ↦ (t⁻¹, (1 - b t) t)`.
3. **Strict cohomological dimension drop `cd(X_1) = 0 < 1 = cd(ℙ^1)`**:
   - On `ℙ^1`, `Ȟ¹({U_0, U_1}, O(-2)) ≠ 0` (witnessed by `t⁻¹ ∉ k[t] + t⁻² k[t⁻¹]`).
   - On `X_1`, the coordinate operators satisfy `u² + v w = u`, and for **every** abelian group `M`
     the Čech differential `d⁰ : M[t, b] ⊕ M[s, c] → M[t, t⁻¹, b]` on `{f⁻¹(U_0), f⁻¹(U_1)}` is
     surjective, so `Ȟ¹(X_1, M̃) = 0`.
4. **Arbitrary dimension `n` Jouanolou torsor `f_n : X_n → ℙ^n`**:
   `X_n = {A ∈ M_{n+1}(k) | A² = A, tr(A) = 1}` maps surjectively onto `ℙ^n` with explicit
   `𝔸^{2n}`-charts over every standard affine open `U_i ⊂ ℙ^n`.
-/

/-- Recursive finite sum over `Fin n`. -/
def finSum {α : Type} [AddCommMonoid α] : {n : ℕ} → (Fin n → α) → α
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

/-- Matrix multiplication on `Fin n → Fin n → k`. -/
def matMul {k : Type} [Field k] {n : ℕ}
    (A B : Fin n → Fin n → k) (i j : Fin n) : k :=
  finSum (fun r => A i r * B r j)

/-- Matrix trace on `Fin n → Fin n → k`. -/
def matTrace {k : Type} [Field k] {n : ℕ} (A : Fin n → Fin n → k) : k :=
  finSum (fun i => A i i)

/-- Explicit `2 × 2` matrix from four entries. -/
def mat2 {k : Type} (a b c d : k) : Fin 2 → Fin 2 → k
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨0, _⟩, ⟨1, _⟩ => b
  | ⟨1, _⟩, ⟨0, _⟩ => c
  | ⟨1, _⟩, ⟨1, _⟩ => d

/-- `r`-fold iteration of an endomap. -/
def iter {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => x
  | r + 1, x => f (iter f r x)

/-- Bounded-support predicate for 1-variable Laurent polynomials `ℤ → k`. -/
def BoundedSupport1 {k : Type} [Zero k] (f : ℤ → k) : Prop :=
  ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → f n = 0

/-- Bounded-support predicate for `M`-valued Laurent-polynomial cochains `ℤ → ℕ → M` (`M[t, t⁻¹, b]`). -/
def BoundedSupport2 {M : Type} [Zero M] (f : ℤ → ℕ → M) : Prop :=
  ∃ N K : ℕ, ∀ (n : ℤ) (m : ℕ), (N < n.natAbs ∨ K < m) → f n m = 0

/-- Multiplication by `t` on `ℤ → ℕ → M`. -/
def shiftT {M : Type} (f : ℤ → ℕ → M) (n : ℤ) (m : ℕ) : M :=
  f (n - 1) m

/-- Multiplication by `s = t⁻¹` on `ℤ → ℕ → M`. -/
def shiftS {M : Type} (f : ℤ → ℕ → M) (n : ℤ) (m : ℕ) : M :=
  f (n + 1) m

/-- Multiplication by `b` on `ℤ → ℕ → M`. -/
def shiftB {M : Type} [Zero M] (f : ℤ → ℕ → M) (n : ℤ) : ℕ → M
  | 0 => 0
  | m + 1 => f n m

/-- Multiplication by `c = (1 - b t) t = t - b t²` on `ℤ → ℕ → M`. -/
def mulC {M : Type} [AddCommGroup M] (f : ℤ → ℕ → M) (n : ℤ) (m : ℕ) : M :=
  shiftT f n m - shiftB (shiftT (shiftT f)) n m

/-- Multiplication by `u = 1 - b t` on `ℤ → ℕ → M`. -/
def mulU {M : Type} [AddCommGroup M] (f : ℤ → ℕ → M) (n : ℤ) (m : ℕ) : M :=
  f n m - shiftB (shiftT f) n m

/-- Membership in `M[t, b] = Γ(f⁻¹(U_0), M̃)` inside `M[t, t⁻¹, b]`. -/
def inChart0 {M : Type} [Zero M] (f : ℤ → ℕ → M) : Prop :=
  BoundedSupport2 f ∧ ∀ n : ℤ, n < 0 → ∀ m : ℕ, f n m = 0

/-- Membership in `M[s, c] = Γ(f⁻¹(U_1), M̃)` inside `M[t, t⁻¹, b]` via `s = t⁻¹`, `c = t - b t²`. -/
def inChart1 {M : Type} [AddCommGroup M] (f : ℤ → ℕ → M) : Prop :=
  ∃ (N K : ℕ) (coeff : ℕ → ℕ → M),
    ∀ n m,
      f n m =
        finSum (fun i : Fin N =>
          finSum (fun j : Fin K =>
            iter shiftS i.val
              (iter mulC j.val
                (fun n' m' => if n' = 0 ∧ m' = 0 then coeff i.val j.val else 0)) n m))

theorem main :
    -- Part 1: Cochain-isomorphism exactness invariance (Leray / Čech degeneration cd(X) ≤ cd(Y))
    (∀ (A B C A' B' C' : Type) [Zero C] [Zero C']
        (d₁ : A → B) (d₂ : B → C) (d₁' : A' → B') (d₂' : B' → C')
        (eA : A → A') (eB : B → B') (eC : C → C'),
      (∀ a', ∃ a, eA a = a') →
      (∀ b', ∃ b, eB b = b') →
      (∀ b₁ b₂, eB b₁ = eB b₂ → b₁ = b₂) →
      (∀ c₁ c₂, eC c₁ = eC c₂ → c₁ = c₂) →
      eC 0 = 0 →
      (∀ a, d₁' (eA a) = eB (d₁ a)) →
      (∀ b, d₂' (eB b) = eC (d₂ b)) →
      ((∀ b', d₂' b' = 0 → ∃ a', d₁' a' = b') ↔ (∀ b, d₂ b = 0 → ∃ a, d₁ a = b))) ∧
    -- Part 2: Jouanolou's affine quadric X_1 ⊂ 𝔸³ and surjective affine morphism f : X_1 → ℙ¹
    (∀ (k : Type) [Field k],
      (∀ a b c d : k,
        (matMul (mat2 a b c d) (mat2 a b c d) = mat2 a b c d ∧ matTrace (mat2 a b c d) = 1) ↔
          (d = 1 - a ∧ a * a + b * c = a)) ∧
      (∀ x₀ x₁ : k, (x₀ ≠ 0 ∨ x₁ ≠ 0) →
        ∃ u v w : k,
          u * u + v * w = u ∧
          (u * x₀ + v * x₁ = x₀ ∧ w * x₀ + (1 - u) * x₁ = x₁) ∧
          u * x₁ = w * x₀ ∧ v * x₁ = (1 - u) * x₀) ∧
      (∀ t b : k,
        let u := 1 - b * t
        let v := b
        let w := (1 - b * t) * t
        u * u + v * w = u ∧ u * 1 + v * t = 1 ∧ w * 1 + (1 - u) * t = t) ∧
      (∀ s c : k,
        let u := c * s
        let v := (1 - c * s) * s
        let w := c
        u * u + v * w = u ∧ u * s + v * 1 = s ∧ w * s + (1 - u) * 1 = 1) ∧
      (∀ t b : k, t ≠ 0 →
        let s := t⁻¹
        let c := (1 - b * t) * t
        s ≠ 0 ∧ s⁻¹ = t ∧ (1 - c * s) * s = b ∧ c * s = 1 - b * t)) ∧
    -- Part 3: Strict cohomological dimension drop cd(X_1) = 0 < 1 = cd(ℙ¹)
    ((∀ (k : Type) [Field k],
        ∃ r : ℤ → k, BoundedSupport1 r ∧
          ¬ ∃ p q : ℤ → k,
            BoundedSupport1 p ∧ (∀ n < 0, p n = 0) ∧
            BoundedSupport1 q ∧ (∀ n > -2, q n = 0) ∧
            ∀ n, r n = p n - q n) ∧
     (∀ (M : Type) [AddCommGroup M] (f : ℤ → ℕ → M),
        (∀ n m, mulU (mulU f) n m + shiftB (mulC f) n m = mulU f n m) ∧
        (∀ n m, shiftS (mulC f) n m = mulC (shiftS f) n m)) ∧
     (∀ (M : Type) [AddCommGroup M] (f : ℤ → ℕ → M),
        BoundedSupport2 f →
        ∃ g₀ g₁ : ℤ → ℕ → M, inChart0 g₀ ∧ inChart1 g₁ ∧ ∀ n m, f n m = g₀ n m - g₁ n m)) ∧
    -- Part 4: Arbitrary dimension n Jouanolou affine 𝔸ⁿ-torsor f_n : X_n → ℙⁿ
    (∀ (k : Type) [Field k] (n : ℕ),
      (∀ (v : Fin (n + 1) → k) (i : Fin (n + 1)), v i ≠ 0 →
        ∃ A : Fin (n + 1) → Fin (n + 1) → k,
          matMul A A = A ∧ matTrace A = 1 ∧
          (∀ a, finSum (fun b => A a b * v b) = v a) ∧
          (∀ b, ∃ c : k, ∀ a, A a b = c * v a)) ∧
      (∀ (v w : Fin (n + 1) → k),
        finSum (fun j => w j * v j) = 1 →
        let A : Fin (n + 1) → Fin (n + 1) → k := fun a b => v a * w b
        matMul A A = A ∧ matTrace A = 1 ∧
        ∀ a, finSum (fun b => A a b * v b) = v a)) := by
  sorry

end OMA.S_mo_342149
