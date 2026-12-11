import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_338171

/-!
# Rationality of Eisenstein series $g_2$ and $g_3$ for elliptic curves over number fields (`mo-338171`)

Let $K$ be a field of characteristic $\neq 2, 3$ (e.g., a number field) with an embedding
$\iota : K \hookrightarrow L$ (e.g., $K \hookrightarrow \mathbb{C}$), and let $E/K$ be an
elliptic curve with a nonzero $K$-rational invariant differential $\eta \in H^0(E, \Omega^1_{E/K})$.
Is it necessarily true that the Eisenstein invariants $g_2(\Lambda_\eta)$ and $g_3(\Lambda_\eta)$
of the period lattice $\Lambda_\eta$ lie in $K$?

The answer is **yes**:
1. **General Weierstrass model to canonical $(g_2, g_3)$ normal form over $K$**:
   Every general Weierstrass equation $y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ over $K$
   reduces over $K$ (via $X = x + b_2/12$, $Y = 2 y + a_1 x + a_3$, preserving the canonical
   invariant differential $\omega_0 = dx/(2y + a_1 x + a_3) = dX/Y$) to
   $Y^2 = 4 X^3 - g_2(W) X - g_3(W)$ with $g_2(W) = c_4/12 \in K$, $g_3(W) = c_6/216 \in K$,
   and exact discriminant $\Delta(W) = g_2(W)^3 - 27 g_3(W)^2$.
   Under every admissible $K$-isomorphism $(x, y) \mapsto (u^2 x' + r, u^3 y' + u^2 s x' + t)$
   ($u \in K^\times$), these invariants transform homogeneously as $g_2(W') = u^{-4} g_2(W)$,
   $g_3(W') = u^{-6} g_3(W)$, and $\Delta(W') = u^{-12} \Delta(W)$.
2. **Rationality of $g_2(\Lambda_\eta), g_3(\Lambda_\eta)$ and exact scaling dichotomy**:
   - Because $\dim_K H^0(E, \Omega^1_{E/K}) = 1$, any nonzero $K$-rational invariant differential
     is $\eta = \iota(\lambda) \omega_0$ for some $\lambda \in K^\times$, scaling the period lattice
     to $\Lambda_\eta = \iota(\lambda) \Lambda_0$, hence
     $g_2(\Lambda_\eta) = \iota(\lambda)^{-4} \iota(g_2(W)) \in \iota(K)$ and
     $g_3(\Lambda_\eta) = \iota(\lambda)^{-6} \iota(g_3(W)) \in \iota(K)$.
   - Any $\mathrm{GL}_2(\mathbb{Z})$ change of homology basis preserves the $\mathbb{Z}$-lattice
     $\Lambda = \mathbb{Z}\omega_1 + \mathbb{Z}\omega_2$, so $g_2(\Lambda), g_3(\Lambda)$ do not
     depend on the choice of basis of $H_1(E(\mathbb{C}), \mathbb{Z})$.
   - For an arbitrary scaling $\mu \in L^\times$ (not necessarily in $K^\times$),
     $(\mu^{-4} \iota(g_2(W)) \in \iota(K) \wedge \mu^{-6} \iota(g_3(W)) \in \iota(K))$ holds
     iff $\mu^2 \in \iota(K)$ (when $g_2, g_3 \neq 0$), $\mu^6 \in \iota(K)$ (when $g_2 = 0, g_3 \neq 0$),
     or $\mu^4 \in \iota(K)$ (when $g_2 \neq 0, g_3 = 0$). Whenever $\mu^2 \notin \iota(K)$, there
     exists a nonsingular elliptic curve $W/K$ for which rationality fails, showing $K$-rationality
     of $\eta$ is essential.
-/

/-- A general Weierstrass model $y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ over $K$. -/
structure WeierstrassCurve (K : Type*) where
  a₁ : K
  a₂ : K
  a₃ : K
  a₄ : K
  a₆ : K

/-- The defining Weierstrass polynomial $y^2 + a_1 x y + a_3 y - (x^3 + a_2 x^2 + a_4 x + a_6)$. -/
def evalWeierstrass {K : Type*} [CommRing K] (W : WeierstrassCurve K) (x y : K) : K :=
  y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

/-- Tate's invariant $b_2 = a_1^2 + 4 a_2$. -/
def invB2 {K : Type*} [CommRing K] (W : WeierstrassCurve K) : K :=
  W.a₁ ^ 2 + 4 * W.a₂

/-- Tate's invariant $b_4 = 2 a_4 + a_1 a_3$. -/
def invB4 {K : Type*} [CommRing K] (W : WeierstrassCurve K) : K :=
  2 * W.a₄ + W.a₁ * W.a₃

/-- Tate's invariant $b_6 = a_3^2 + 4 a_6$. -/
def invB6 {K : Type*} [CommRing K] (W : WeierstrassCurve K) : K :=
  W.a₃ ^ 2 + 4 * W.a₆

/-- Tate's invariant $c_4 = b_2^2 - 24 b_4$. -/
def invC4 {K : Type*} [CommRing K] (W : WeierstrassCurve K) : K :=
  invB2 W ^ 2 - 24 * invB4 W

/-- Tate's invariant $c_6 = -b_2^3 + 36 b_2 b_4 - 216 b_6$. -/
def invC6 {K : Type*} [CommRing K] (W : WeierstrassCurve K) : K :=
  -(invB2 W ^ 3) + 36 * invB2 W * invB4 W - 216 * invB6 W

/-- The canonical Eisenstein parameter $g_2(W) = c_4 / 12 \in K$ for $\omega_0 = dx / (2y + a_1 x + a_3)$. -/
def eisensteinG2 {K : Type*} [Field K] (W : WeierstrassCurve K) : K :=
  invC4 W / 12

/-- The canonical Eisenstein parameter $g_3(W) = c_6 / 216 \in K$ for $\omega_0 = dx / (2y + a_1 x + a_3)$. -/
def eisensteinG3 {K : Type*} [Field K] (W : WeierstrassCurve K) : K :=
  invC6 W / 216

/-- The Weierstrass discriminant $\Delta(W) = (c_4^3 - c_6^2) / 1728$. -/
def weierstrassDisc {K : Type*} [Field K] (W : WeierstrassCurve K) : K :=
  (invC4 W ^ 3 - invC6 W ^ 2) / 1728

/-- Admissible Weierstrass change of coordinates $(x, y) = (u^2 x' + r, u^3 y' + u^2 s x' + t)$. -/
def transformCurve {K : Type*} [Field K] (W : WeierstrassCurve K) (u r s t : K) :
    WeierstrassCurve K where
  a₁ := (W.a₁ + 2 * s) / u
  a₂ := (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) / u ^ 2
  a₃ := (W.a₃ + r * W.a₁ + 2 * t) / u ^ 3
  a₄ := (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) / u ^ 4
  a₆ := (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) / u ^ 6

/-- The $\mathbb{Z}$-lattice $\mathbb{Z}\omega_1 + \mathbb{Z}\omega_2 \subset L$ generated by two periods. -/
def LatticeSpan {L : Type*} [CommRing L] (ω₁ ω₂ : L) : Set L :=
  { z | ∃ m n : ℤ, z = (m : L) * ω₁ + (n : L) * ω₂ }

/-- Unimodularity condition $\det \begin{pmatrix} a & b \\ c & d \end{pmatrix} = \pm 1$ for $\mathrm{GL}_2(\mathbb{Z})$. -/
def IsGL2Z (a b c d : ℤ) : Prop :=
  a * d - b * c = 1 ∨ a * d - b * c = -1

theorem main :
    -- Part 1: General Weierstrass reduction to Y² = 4X³ - g₂X - g₃ and admissible transformation covariance
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∀ W : WeierstrassCurve K,
        -- (1a) Exact short-Weierstrass polynomial identity over K with X = x + b₂/12, Y = 2y + a₁x + a₃
        (∀ x y : K,
          4 * evalWeierstrass W x y =
            (2 * y + W.a₁ * x + W.a₃) ^ 2 -
            (4 * (x + invB2 W / 12) ^ 3 - eisensteinG2 W * (x + invB2 W / 12) - eisensteinG3 W)) ∧
        -- (1b) Exact discriminant identity g₂(W)³ - 27 g₃(W)² = Δ(W)
        (eisensteinG2 W ^ 3 - 27 * eisensteinG3 W ^ 2 = weierstrassDisc W) ∧
        -- (1c) Exact covariance under every admissible K-transformation (u, r, s, t) with u ≠ 0
        (∀ u r s t : K, u ≠ 0 →
          (∀ x' y' : K,
            u ^ 6 * evalWeierstrass (transformCurve W u r s t) x' y' =
              evalWeierstrass W (u ^ 2 * x' + r) (u ^ 3 * y' + u ^ 2 * s * x' + t)) ∧
          eisensteinG2 (transformCurve W u r s t) = u⁻¹ ^ 4 * eisensteinG2 W ∧
          eisensteinG3 (transformCurve W u r s t) = u⁻¹ ^ 6 * eisensteinG3 W ∧
          weierstrassDisc (transformCurve W u r s t) = u⁻¹ ^ 12 * weierstrassDisc W)) ∧
    -- Part 2: Rationality of g₂(Λ_η), g₃(Λ_η) for any field embedding ι : K ↪ L (e.g. K ↪ ℂ)
    (∀ (K L : Type) [Field K] [Field L] (ι : K →+* L), (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      -- (2a) Main affirmative answer: every K-rational invariant differential η = ι(λ) ω₀ yields g₂, g₃ ∈ ι(K)
      (∀ (W : WeierstrassCurve K) (lam : K), lam ≠ 0 →
        (ι lam)⁻¹ ^ 4 * ι (eisensteinG2 W) ∈ Set.range ι ∧
        (ι lam)⁻¹ ^ 6 * ι (eisensteinG3 W) ∈ Set.range ι) ∧
      -- (2b) Basis independence: any GL₂(ℤ) change of homology basis preserves the period lattice Λ
      (∀ (ω₁ ω₂ : L) (a b c d : ℤ), IsGL2Z a b c d →
        LatticeSpan ((a : L) * ω₁ + (b : L) * ω₂) ((c : L) * ω₁ + (d : L) * ω₂) =
        LatticeSpan ω₁ ω₂) ∧
      -- (2c) Exact rationality criterion for arbitrary scaling μ ∈ L×
      (∀ (W : WeierstrassCurve K) (μ : L), μ ≠ 0 →
        (eisensteinG2 W ≠ 0 → eisensteinG3 W ≠ 0 →
          ((μ⁻¹ ^ 4 * ι (eisensteinG2 W) ∈ Set.range ι ∧
            μ⁻¹ ^ 6 * ι (eisensteinG3 W) ∈ Set.range ι) ↔ μ ^ 2 ∈ Set.range ι)) ∧
        (eisensteinG2 W = 0 → eisensteinG3 W ≠ 0 →
          ((μ⁻¹ ^ 4 * ι (eisensteinG2 W) ∈ Set.range ι ∧
            μ⁻¹ ^ 6 * ι (eisensteinG3 W) ∈ Set.range ι) ↔ μ ^ 6 ∈ Set.range ι)) ∧
        (eisensteinG2 W ≠ 0 → eisensteinG3 W = 0 →
          ((μ⁻¹ ^ 4 * ι (eisensteinG2 W) ∈ Set.range ι ∧
            μ⁻¹ ^ 6 * ι (eisensteinG3 W) ∈ Set.range ι) ↔ μ ^ 4 ∈ Set.range ι))) ∧
      -- (2d) Sharpness: if μ² ∉ ι(K), some nonsingular elliptic curve W/K loses rationality under scaling by μ
      (∀ μ : L, μ ≠ 0 → μ ^ 2 ∉ Set.range ι →
        ∃ W : WeierstrassCurve K,
          weierstrassDisc W ≠ 0 ∧
          ¬ (μ⁻¹ ^ 4 * ι (eisensteinG2 W) ∈ Set.range ι ∧
             μ⁻¹ ^ 6 * ι (eisensteinG3 W) ∈ Set.range ι))) := by
  sorry

end OMA.S_mo_338171
