import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs

namespace OMA.S_mo_483643

/-!
# Bertini's theorem at a fixed point (`mo-483643`)

Let $f : \mathbb{P}^n \to \mathbb{P}^n$ ($n \ge 2$) be a surjective endomorphism over a field $K$
of characteristic $0$ (such as $\mathbb{C}$), with critical value locus $R$, and fix a regular
value $P \notin R$. For lines $\ell$ passing through $P$ (parametrized by $\mathbb{P}^{n-1}$ via
the radial projection $\pi_P : \mathbb{P}^n \setminus \{P\} \to \mathbb{P}^{n-1}$), is the
scheme-theoretic preimage $f^{-1}(\ell)$ a smooth curve for generic $\ell \ni P$?

The answer is **yes**, via a two-part reduction:
1. **General Jacobian & Radial-Projection Bertini Reduction (Part 1)**:
   - Every nonzero direction $v \in K^n \setminus \{0\}$ defines a line $\ell_v = \{P + t v\}$
     cut out by a surjective linear map $L : K^n \to_l K^{n-1}$ with $\ker L = K \cdot v$.
   - The scheme-theoretic fiber $f^{-1}(\ell_v)$ is smooth at $x$ (i.e. $L \circ J_f(x)$ is
     surjective) if and only if $\operatorname{im}(J_f(x)) + K \cdot v = K^n$.
   - **Automatic smoothness at $f^{-1}(P)$**: Because $P \notin R$ (so $J_f(x)$ is surjective at
     every $x \in f^{-1}(P)$), $f^{-1}(\ell_v)$ is automatically smooth at every $x \in f^{-1}(P)$
     for *every* line $\ell_v \ni P$.
   - **Exact reduction away from $f^{-1}(P)$**: When $P \notin R$, $f^{-1}(\ell_v)$ is smooth
     everywhere if and only if $[v] \in \mathbb{P}^{n-1}$ is a regular value of the radial
     projection composite $\pi_P \circ f$ on $U = K^n \setminus f^{-1}(P)$, i.e.
     $\operatorname{im}(J_f(x)) + K \cdot (f(x) - P) = K^n$ for all $x \in f^{-1}(\ell_v) \setminus f^{-1}(P)$.
   - **Failure at singular critical points**: If $J_f(x) = 0$ at some $x \in f^{-1}(P)$ (when
     $P \in R$), then $f^{-1}(\ell_v)$ is singular at $x$ for *every* line $\ell_v \ni P$.
2. **Concrete Projective Endomorphism Family $f_d(x_1, \dots, x_n) = (x_1^d, \dots, x_n^d)$ (Part 2)**:
   For all $n \ge 2$, $d \ge 2$, and any field $K$:
   - When $(d : K) \neq 0$, the critical value locus is $R = \{ y \mid \exists i, y_i = 0 \}$.
   - For any fixed $P \notin R$, the explicit Zariski-open locus
     $V_P = \{ v \neq 0 \mid \forall i \neq j, p_i v_j \neq p_j v_i \}$ guarantees that
     $f_d^{-1}(\ell_v)$ is smooth at *every* point $x \in f_d^{-1}(\ell_v)$, and $V_P$ is
     nonempty whenever $\operatorname{char} K = 0$.
   - Sharpness: at $P = 0 \in R$, $f_d^{-1}(\ell_v)$ is singular at $0$ for *every* line
     $\ell_v \ni 0$; and in characteristic $p > 0$ with $(d : K) = 0$ (Frobenius),
     $f_d^{-1}(\ell_v)$ is singular everywhere for *every* $P$ and *every* line $\ell_v \ni P$.
-/

/-- A linear map $L : K^n \to_l K^{n-1}$ defines the equations of the line in direction $v$. -/
def DefinesLine {K : Type*} [Field K] {n : ℕ} (v : Fin n → K)
    (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K)) : Prop :=
  Function.Surjective L ∧ ∀ w : Fin n → K, L w = 0 ↔ ∃ c : K, w = c • v

/-- The affine line $\ell_{P, v} = \{ P + t v \mid t \in K \}$ through $P$ in direction $v$. -/
def OnLine {K : Type*} [Field K] {n : ℕ} (P v y : Fin n → K) : Prop :=
  ∃ t : K, y = P + t • v

/-- Smoothness (transversality) of $f^{-1}(\ell)$ at $x$: the Jacobian $L \circ J_f(x)$ is surjective. -/
def IsSmoothAt {K : Type*} [Field K] {n : ℕ}
    (J : (Fin n → K) → (Fin n → K) →ₗ[K] (Fin n → K))
    (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K))
    (x : Fin n → K) : Prop :=
  Function.Surjective (L.comp (J x))

/-- Regularity of the radial projection composite $\pi_P \circ f$ at $x$:
    $\operatorname{im}(J_f(x)) + K \cdot (f(x) - P) = K^n$. -/
def IsRadialRegularAt {K : Type*} [Field K] {n : ℕ}
    (f : (Fin n → K) → (Fin n → K))
    (J : (Fin n → K) → (Fin n → K) →ₗ[K] (Fin n → K))
    (P x : Fin n → K) : Prop :=
  ∀ w : Fin n → K, ∃ u : Fin n → K, ∃ c : K, J x u + c • (f x - P) = w

/-- The $d$-th power affine endomorphism $f_d(x_1, \dots, x_n) = (x_1^d, \dots, x_n^d)$. -/
def powerEndo (K : Type*) [Field K] (n d : ℕ) (x : Fin n → K) : Fin n → K :=
  fun i => (x i) ^ d

/-- The Jacobian linear map $J_{f_d}(x) = \operatorname{diag}(d x_1^{d-1}, \dots, d x_n^{d-1})$ of $f_d$. -/
def powerEndoJac (K : Type*) [Field K] (n d : ℕ) (x : Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun u := fun i => (d : K) * (x i) ^ (d - 1) * u i
  map_add' u₁ u₂ := by
    funext i
    exact mul_add _ _ _
  map_smul' c u := by
    funext i
    change (d : K) * (x i) ^ (d - 1) * (c * u i) = c * ((d : K) * (x i) ^ (d - 1) * u i)
    rw [← mul_assoc, mul_comm ((d : K) * (x i) ^ (d - 1)) c, mul_assoc, mul_assoc]

/-- The explicit Zariski-open good-direction locus $V_P = \{ v \neq 0 \mid \forall i \neq j, p_i v_j \neq p_j v_i \}$. -/
def GoodPowerDirection {K : Type*} [Field K] {n : ℕ} (P v : Fin n → K) : Prop :=
  v ≠ 0 ∧ ∀ i j : Fin n, i ≠ j → P i * v j ≠ P j * v i

theorem main :
    -- Part 1: General Jacobian & radial-projection Bertini reduction at a fixed point P
    (∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
      -- (1a) Every nonzero direction v admits a defining linear system L : K^n →ₗ K^(n-1)
      (∀ v : Fin n → K, v ≠ 0 → ∃ L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K), DefinesLine v L) ∧
      -- (1b) Exact transversality equivalence for any Jacobian J and line defining map L
      (∀ (J : (Fin n → K) → (Fin n → K) →ₗ[K] (Fin n → K))
         (v : Fin n → K) (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K)) (x : Fin n → K),
        DefinesLine v L →
        (IsSmoothAt J L x ↔ ∀ w : Fin n → K, ∃ u : Fin n → K, ∃ c : K, J x u + c • v = w)) ∧
      -- (1c) Automatic smoothness at every x ∈ f⁻¹(P) when P is a regular value of f
      (∀ (f : (Fin n → K) → (Fin n → K))
         (J : (Fin n → K) → (Fin n → K) →ₗ[K] (Fin n → K))
         (P v : Fin n → K) (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K)),
        DefinesLine v L →
        (∀ x : Fin n → K, f x = P → Function.Surjective (J x)) →
        (∀ x : Fin n → K, f x = P → IsSmoothAt J L x)) ∧
      -- (1d) Exact reduction: when P ∉ R, smoothness of f⁻¹(ℓ_v) everywhere ↔ radial regularity on U = K^n \ f⁻¹(P)
      (∀ (f : (Fin n → K) → (Fin n → K))
         (J : (Fin n → K) → (Fin n → K) →ₗ[K] (Fin n → K))
         (P v : Fin n → K) (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K)),
        DefinesLine v L →
        (∀ x : Fin n → K, f x = P → Function.Surjective (J x)) →
        ((∀ x : Fin n → K, OnLine P v (f x) → IsSmoothAt J L x) ↔
         (∀ x : Fin n → K, OnLine P v (f x) → f x ≠ P → IsRadialRegularAt f J P x))) ∧
      -- (1e) Failure at vanishing-Jacobian points in f⁻¹(P): singular for EVERY line through P
      (∀ (f : (Fin n → K) → (Fin n → K))
         (J : (Fin n → K) → (Fin n → K) →ₗ[K] (Fin n → K))
         (P x₀ : Fin n → K),
        f x₀ = P → J x₀ = 0 →
        ∀ (v : Fin n → K) (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K)),
          DefinesLine v L → ¬ IsSmoothAt J L x₀)) ∧
    -- Part 2: Concrete projective endomorphism family f_d(x_1,...,x_n) = (x_1^d,...,x_n^d)
    (∀ (K : Type) [Field K] (n d : ℕ), 2 ≤ n → 2 ≤ d →
      -- (2a) Exact critical point characterization when (d : K) ≠ 0
      ((d : K) ≠ 0 →
        ∀ x : Fin n → K, Function.Surjective (powerEndoJac K n d x) ↔ ∀ i : Fin n, x i ≠ 0) ∧
      -- (2b) Full Bertini at any regular value P ∉ R: every direction in the open locus V_P gives a smooth fiber everywhere
      ((d : K) ≠ 0 →
        ∀ P : Fin n → K, (∀ i : Fin n, P i ≠ 0) →
        ∀ v : Fin n → K, GoodPowerDirection P v →
        ∀ L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K), DefinesLine v L →
        ∀ x : Fin n → K, OnLine P v (powerEndo K n d x) →
          IsSmoothAt (powerEndoJac K n d) L x) ∧
      -- (2c) Nonemptiness of the open locus V_P in characteristic 0
      (CharZero K →
        ∀ P : Fin n → K, (∀ i : Fin n, P i ≠ 0) →
        ∃ v : Fin n → K, GoodPowerDirection P v) ∧
      -- (2d) Sharpness at P = 0 ∈ R: singular at 0 for EVERY line through 0
      (∀ (v : Fin n → K) (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K)),
        DefinesLine v L →
        OnLine (0 : Fin n → K) v (powerEndo K n d 0) ∧
        ¬ IsSmoothAt (powerEndoJac K n d) L 0) ∧
      -- (2e) Positive-characteristic Frobenius obstruction: if (d : K) = 0, singular at EVERY point for EVERY P and line
      ((d : K) = 0 →
        ∀ (v : Fin n → K) (L : (Fin n → K) →ₗ[K] (Fin (n - 1) → K)) (x : Fin n → K),
          DefinesLine v L → ¬ IsSmoothAt (powerEndoJac K n d) L x)) := by
  sorry

end OMA.S_mo_483643
