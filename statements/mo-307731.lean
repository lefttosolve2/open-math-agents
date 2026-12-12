import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp radius scaling of the Sobolev trace constant on balls
Source: https://mathoverflow.net/questions/307731
Credit: user127450 (question), @siddsg7 (argument and proof).

The displayed estimate in the question repeats the boundary norm on
the right. We follow the immediately preceding sentence and take
W^{k,p}(B_R) → W^{k-1,p}(∂B_R), k ≥ 1, 1 ≤ p < ∞.
We allow any output order m < k. Take m = k−1 for n ≥ 2. In dimension
one the boundary consists of two points, so take m = 0 for every k.
Norm conventions matter in a question about changing the radius.
Use the maximum of the Lᵖ norms of derivatives up to the given order,
including order zero. On spheres take derivatives along the normalized
rotation fields (xᵢ∂ⱼ - xⱼ∂ᵢ)/R. These span the tangent bundle and
give the standard tangential Sobolev norm. Test on smooth functions,
which determine the operator norm by density.

We work throughout with p-th powers. The sharp order of the norm is
max(1, R^(-1/p - max(m-1,0))). In particular it stays bounded as the
radius grows. For small R the first derivative of a linear function
already has higher angular derivatives growing like inverse powers of R.
-/

namespace OMA.S_mo_307731
open MeasureTheory Metric
open scoped ContDiff

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Word (n : ℕ) := List (Fin n × Fin n)
variable {n : ℕ}

def act (R : ℝ) (v : E n → ℝ) : Word n → E n → ℝ
  | [] => v
  | (i,j) :: w => fun x =>
    fderiv ℝ (act R v w) x
      (R⁻¹ • (x i • EuclideanSpace.single j 1 - x j • EuclideanSpace.single i 1))

def bulk (R p : ℝ) (v : E n → ℝ) (j : ℕ) : ℝ :=
  ∫ x in ball (0 : E n) R, ‖iteratedFDeriv ℝ j v x‖ ^ p

def surf (R p : ℝ) (v : E n → ℝ) (w : Word n) (j : ℕ) : ℝ :=
  R ^ (n - 1) * ∫ x, ‖iteratedFDeriv ℝ j (act R v w) (R • (x : E n))‖ ^ p
    ∂(volume : Measure (E n)).toSphere

def Bound (n m k : ℕ) (R p C : ℝ) : Prop :=
  ∀ (v : E n → ℝ), ContDiff ℝ ∞ v → ∀ b : ℝ, 0 ≤ b →
    (∀ j ≤ k, bulk R p v j ≤ b) →
    ∀ w : Word n, w.length ≤ m → surf R p v w 0 ≤ C * b

def scale (m : ℕ) (R p : ℝ) : ℝ :=
  max 1 R⁻¹ * (max 1 (R⁻¹ ^ p)) ^ (m - 1)

/-- The geometric ingredients used below. The bulk identity is the
divergence theorem for (x/R)|Dʲv|ᵖ. The remainder d is the weak radial
derivative of the scalar |Dʲv|ᵖ paired with x/R, bounded a.e. by
p|Dʲv|^(p−1)|Dʲ⁺¹v| by the chain rule for locally Lipschitz norms.
The product rule uses that the rotation field X satisfies |X| ≤ 1,
‖DX‖ ≤ 1/R and D²X = 0. One may take K = (m+1)^p.

The exponential identity is the divergence theorem applied to e^{p xᵢ}
times the i-th coordinate vector. The constant and linear tests use
the elementary volume, surface area and coordinate moment formulas.
For xᵢ, the same rotation repeatedly alternates coordinates with a
factor 1/R per step. The two coordinates have identical spherical
moments. The constant a can be the minimum of one and the integral
of |xᵢ|ᵖ over the unit sphere divided by unit ball volume. -/
structure BallFacts (n m : ℕ) (R p K a : ℝ) : Prop where
  coeff : ((m : ℝ)+1) ^ p ≤ K
  volumeInt : ∀ (v : E n → ℝ), ContDiff ℝ ∞ v → ∀ j,
    IntegrableOn (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ p) (ball (0 : E n) R)
  boundaryInt : ∀ (v : E n → ℝ), ContDiff ℝ ∞ v → ∀ w j,
    Integrable (fun x : sphere (0 : E n) 1 =>
      ‖iteratedFDeriv ℝ j (act R v w) (R • (x : E n))‖ ^ p)
      (volume : Measure (E n)).toSphere
  gauss : ∀ (v : E n → ℝ), ContDiff ℝ ∞ v → ∀ j ≤ m,
    ∃ d : E n → ℝ, IntegrableOn d (ball (0 : E n) R) ∧
      (∀ᵐ x ∂volume.restrict (ball (0 : E n) R),
        d x ≤ p * (‖iteratedFDeriv ℝ j v x‖ ^ (p-1) * ‖iteratedFDeriv ℝ (j+1) v x‖)) ∧
      surf R p v [] j = n * R⁻¹ * bulk R p v j + ∫ x in ball (0 : E n) R, d x
  leibniz : ∀ (v : E n → ℝ), ContDiff ℝ ∞ v → ∀ w : Word n, ∀ i j, ∀ l ≤ m,
    ∀ x : E n, ‖x‖ = R →
    ‖iteratedFDeriv ℝ l (act R v ((i,j)::w)) x‖ ≤
    ‖iteratedFDeriv ℝ (l+1) (act R v w) x‖ +
      l * (R⁻¹ * ‖iteratedFDeriv ℝ l (act R v w) x‖)
  exponential : ∀ i : Fin n, let v := fun x : E n => Real.exp (x i)
    ContDiff ℝ ∞ v ∧ 0 < bulk R p v 0 ∧ (∀ j, bulk R p v j = bulk R p v 0) ∧
    Integrable (fun x : sphere (0 : E n) 1 =>
      ‖iteratedFDeriv ℝ 0 v (R • (x : E n))‖ ^ p * (x : E n) i)
      (volume : Measure (E n)).toSphere ∧
    p * bulk R p v 0 = R ^ (n-1) * ∫ x : sphere (0 : E n) 1,
      ‖iteratedFDeriv ℝ 0 v (R • (x : E n))‖ ^ p * (x : E n) i
      ∂(volume : Measure (E n)).toSphere
  constant : let v := fun _ : E n => (1 : ℝ)
    0 < bulk R p v 0 ∧ (∀ j, bulk R p v j ≤ bulk R p v 0) ∧
    surf R p v [] 0 = n * R⁻¹ * bulk R p v 0
  coordinate : ∀ i : Fin n, R ≤ 1 →
    let v := fun x : E n => x i
    ContDiff ℝ ∞ v ∧ 0 < bulk R p v 1 ∧ (∀ l, bulk R p v l ≤ bulk R p v 1) ∧
    bulk R p v 1 = R ^ n * (volume.real (ball (0 : E n) 1))
  moment : ∀ i : Fin n, a * volume.real (ball (0 : E n) 1) ≤
    ∫ x : sphere (0 : E n) 1, |(x : E n) i| ^ p ∂(volume : Measure (E n)).toSphere
  rotate : ∀ i j : Fin n, i ≠ j → ∀ h : ℕ, ∃ l : Fin n,
    ∀ x : sphere (0 : E n) 1,
      ‖act R (fun z : E n => z i) (List.replicate (h+1) (i,j)) (R • (x : E n))‖ =
        R⁻¹ ^ h * |(x : E n) l|

def Claim : Prop :=
  ∀ (n m k : ℕ) (p K a : ℝ), 1 ≤ n → (m = 0 ∨ 2 ≤ n) → m < k →
     1 ≤ p → 1 ≤ K → 0 < a → a ≤ 1 →
    ∀ R : ℝ, 0 < R → BallFacts n m R p K a →
    Bound n m k R p ((2*K)^m * (n + 2*p) * scale m R p) ∧
    ∀ C : ℝ, Bound n m k R p C → a * scale m R p ≤ C

end

theorem main : Claim := by
  sorry

end OMA.S_mo_307731
