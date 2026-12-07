import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Certain limits of normal completely positive idempotents

Source: https://mathoverflow.net/questions/299598

Asked by Bob Powers: let `L_n` be a sequence of normal completely positive mappings of `B(H)`
into itself of norm strictly less than `1` such that `L_n(L_m(A)) -> L_m(A)` in the strong
operator topology as `n -> infinity`, and such that `Q_n = sum_{k >= 0} L_n^k` satisfies `Q_n - Q_m`
completely positive for `n > m`. If `K` is a point-ultraweak limit point of `(L_n)` whose
range is a factor `M`, must `M` be a type I factor?
-/

namespace OMA.S_mo_299598

/-- A `k x k` operator matrix `A : Fin k -> Fin k -> B(H)` is positive in `M_k(B(H))` if it is
conjugate-symmetric and induces a nonnegative quadratic form on `H^k`. -/
def IsPositiveOpMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k : ℕ} (A : Fin k → Fin k → (H →L[ℂ] H)) : Prop :=
  (∀ i j : Fin k, A j i = (A i j).adjoint) ∧
    ∀ v : Fin k → H,
      0 ≤ (∑ i : Fin k, ∑ j : Fin k, @inner ℂ H _ (v i) (A i j (v j))).re

/-- A bounded linear map `Phi : B(H) -> B(H)` is completely positive if all of its matrix
amplifications `Phi^{(k)} : M_k(B(H)) -> M_k(B(H))` preserve positivity. -/
def IsCompletelyPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (k : ℕ) (A : Fin k → Fin k → (H →L[ℂ] H)),
    IsPositiveOpMatrix A → IsPositiveOpMatrix (fun i j => Φ (A i j))

/-- A linear functional `omega : B(H) -> C` is ultraweakly continuous (normal) if it admits a
representation `omega(A) = sum' r, <u r, A (v r)>` with square-summable `u, v : N -> H`. -/
def IsUltraweakFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  ∃ u v : ℕ → H,
    Summable (fun r => ‖u r‖ ^ 2) ∧
    Summable (fun r => ‖v r‖ ^ 2) ∧
    ∀ A : H →L[ℂ] H, ω A = ∑' r : ℕ, @inner ℂ H _ (u r) (A (v r))

/-- A bounded linear map `Phi : B(H) -> B(H)` is normal (ultraweakly continuous) if pullback along
`Phi` preserves ultraweakly continuous linear functionals on `B(H)`. -/
def IsNormalMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
    IsUltraweakFunctional ω → IsUltraweakFunctional (ω.comp Φ.toLinearMap)

/-- The Neumann-series operator `Q_Phi = sum' k, Phi^k` on `B(H)` (converging in operator norm when
`||Phi|| < 1`, with `Q_Phi(A) = sum' k, (Phi^[k])(A)`). -/
noncomputable def resolventMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ∑' k : ℕ, Φ ^ k

/-- A bounded linear map `K : B(H) -> B(H)` is a point-ultraweak limit point (cluster point) of
`L : N -> B(H) -> B(H)` if `omega(L_n(A)) -> omega(K(A))` for all `A in B(H)` and all ultraweakly
continuous functionals `omega` along some nontrivial filter `F <= Filter.atTop`. -/
def IsUltraweakClusterPt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∃ F : Filter ℕ, F.NeBot ∧ F ≤ Filter.atTop ∧
    ∀ (A : H →L[ℂ] H) (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsUltraweakFunctional ω →
        Filter.Tendsto (fun n => ω (L n A)) F (nhds (ω (K A)))

/-- A von Neumann algebra `M <= B(H)` is a factor if `(1 : B(H)) != 0` and its center `M inter M'`
consists solely of complex scalar multiples of the identity operator. -/
def IsFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  (1 : H →L[ℂ] H) ≠ 0 ∧
    ∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)

/-- An operator `p in B(H)` is a minimal projection of a von Neumann algebra `M <= B(H)` if `p in M`
is a nonzero self-adjoint projection and every self-adjoint projection `q in M` with `q <= p`
satisfies `q = 0` or `q = p`. -/
def IsMinimalProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q : H →L[ℂ] H, q ∈ M → IsStarProjection q → q ≤ p → q = 0 ∨ q = p

/-- A von Neumann algebra `M <= B(H)` is a type I factor if it is a factor containing a minimal
projection. -/
def IsTypeIFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧ ∃ p : H →L[ℂ] H, IsMinimalProjection M p

/-- If `(L_n)` is a sequence of normal completely positive maps on `B(H)` with `||L_n|| < 1`,
`L_n(L_m(A)) -> L_m(A)` in the strong operator topology as `n -> infinity`, and `Q_n - Q_m`
completely positive for `n > m` (where `Q_n = sum' k, L_n^k`), and `K` is a point-ultraweak limit
point of `(L_n)` whose range is a factor `M`, must `M` be a type I factor? -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
      (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
      (M : VonNeumannAlgebra H),
      (∀ n : ℕ, IsNormalMap (L n)) →
      (∀ n : ℕ, IsCompletelyPositive (L n)) →
      (∀ n : ℕ, ‖L n‖ < 1) →
      (∀ (m : ℕ) (A : H →L[ℂ] H) (x : H),
        Filter.Tendsto (fun n => L n (L m A) x) Filter.atTop (nhds (L m A x))) →
      (∀ m n : ℕ, m < n → IsCompletelyPositive (resolventMap (L n) - resolventMap (L m))) →
      IsUltraweakClusterPt L K →
      Set.range K = (M : Set (H →L[ℂ] H)) →
      IsFactor M →
      IsTypeIFactor M := by
  sorry

end OMA.S_mo_299598
