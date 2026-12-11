import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Computability.RecursiveIn
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Topology.Order.LiminfLimsup

namespace OMA.S_mo_474295

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- Singleton oracle family `{χ_A}` encoding `A ⊆ ℕ` (`1` if `n ∈ A`, `0` otherwise). -/
noncomputable def oracleSet (A : Set ℕ) : Set (ℕ →. ℕ) :=
  {fun n => Part.some (@ite ℕ (n ∈ A) (Classical.propDecidable _) 1 0)}

/-- A machine `M : List (Fin a) →. α` is prefix-free if no halting program is a
prefix of another distinct halting program. -/
def IsPrefixFree {α : Type*} (a : ℕ) (M : List (Fin a) →. α) : Prop :=
  ∀ p q : List (Fin a), (M p).Dom → (M q).Dom → p <+: q → p = q

/-- `U` is an additively optimal (universal) plain oracle-`A` machine over the `a`-ary
alphabet `List (Fin a)`. -/
def IsOptimalPlainOracle {α : Type*} [Primcodable α] (a : ℕ) (A : Set ℕ)
    (U : List (Fin a) →. α) : Prop :=
  RecursiveIn (oracleSet A) U ∧
    ∀ M : List (Fin a) →. α, RecursiveIn (oracleSet A) M →
      ∃ c : ℕ, ∀ (p : List (Fin a)) (y : α), y ∈ M p →
        ∃ q : List (Fin a), y ∈ U q ∧ q.length ≤ p.length + c

/-- `U` is an additively optimal (universal) prefix-free oracle-`A` machine over the
`a`-ary alphabet `List (Fin a)`. -/
def IsOptimalPrefixOracle {α : Type*} [Primcodable α] (a : ℕ) (A : Set ℕ)
    (U : List (Fin a) →. α) : Prop :=
  RecursiveIn (oracleSet A) U ∧ IsPrefixFree a U ∧
    ∀ M : List (Fin a) →. α, RecursiveIn (oracleSet A) M → IsPrefixFree a M →
      ∃ c : ℕ, ∀ (p : List (Fin a)) (y : α), y ∈ M p →
        ∃ q : List (Fin a), y ∈ U q ∧ q.length ≤ p.length + c

/-- Kolmogorov complexity `K^U(y) ∈ ℕ∞`: shortest program length generating `y`. -/
noncomputable def kolm {α : Type*} (a : ℕ) (U : List (Fin a) →. α) (y : α) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ p : List (Fin a), y ∈ U p ∧ (p.length : ℕ∞) = m }

/-- Sign-magnitude encoding of `ℤ` into `Bool × ℕ` (`true` denotes negative). -/
def intToSigned (z : ℤ) : Bool × ℕ :=
  if z < 0 then (true, z.natAbs) else (false, z.natAbs)

/-- Real value of a sign-magnitude integer. -/
def signedToReal (s : Bool × ℕ) : ℝ :=
  if s.1 then -(s.2 : ℝ) else (s.2 : ℝ)

/-- Canonical `Primcodable` encoding of rationals as `(numerator, denominator - 1)`. -/
abbrev RatCode := (Bool × ℕ) × ℕ

/-- Real value of an encoded rational `(s, d) ↦ s / (d + 1)`. -/
noncomputable def ratCodeToReal (q : RatCode) : ℝ :=
  signedToReal q.1 / ((q.2 : ℝ) + 1)

/-- Truncation of `x = (x₁, x₂) ∈ ℝ²` to precision `b⁻ʳ` in base `b` (`b = 10` decimal,
`b = 2` binary). -/
noncomputable def truncPair (b r : ℕ) (x : ℝ × ℝ) : (Bool × ℕ) × (Bool × ℕ) :=
  (intToSigned ⌊(b : ℝ) ^ r * x.1⌋, intToSigned ⌊(b : ℝ) ^ r * x.2⌋)

/-- Kolmogorov complexity `K_r^U(x)` via base-`b` coordinate truncation at `r` digits,
measured in `a`-ary program length. -/
noncomputable def kolmTrunc (a b : ℕ)
    (U : List (Fin a) →. (Bool × ℕ) × (Bool × ℕ)) (r : ℕ) (x : ℝ × ℝ) : ℕ∞ :=
  kolm a U (truncPair b r x)

/-- Lutz-Lutz Kolmogorov complexity `K_r^U(x)` at precision `b⁻ʳ`: minimum `a`-ary
program length over all rational points `q ∈ ℚ²` in the closed Euclidean ball of radius
`b⁻ʳ` centered at `x`. -/
noncomputable def kolmBall (a b : ℕ)
    (U : List (Fin a) →. RatCode × RatCode) (r : ℕ) (x : ℝ × ℝ) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ q : RatCode × RatCode,
    (ratCodeToReal q.1 - x.1) ^ 2 + (ratCodeToReal q.2 - x.2) ^ 2 ≤ ((b : ℝ) ^ r)⁻¹ ^ 2 ∧
    kolm a U q = m }

/-- Standard 2-dimensional Brownian motion: two independent 1-dimensional Brownian
motions (`ProbabilityTheory.IsBrownianReal`). -/
def IsBrownian2D {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ × ℝ) (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => (B t ω).1) P ∧
  IsBrownianReal (fun t ω => (B t ω).2) P ∧
  ∀ I : Finset ℝ≥0,
    IndepFun (fun ω => I.restrict (fun t => (B t ω).1))
      (fun ω => I.restrict (fun t => (B t ω).2)) P

/-- Almost surely along a 2-dimensional Brownian motion path `B : ℝ≥0 → ℝ²`, for every
oracle `A ⊆ ℕ`, every program alphabet base `a ≥ 2`, every precision base `b ≥ 2`, and every
additively optimal plain or prefix-free oracle-`A` machine `U`, Lebesgue-almost every
`t ∈ [0, 1]` yields a point `x = B(t)` whose normalized Kolmogorov complexity (under both
base-`b` coordinate truncation and Lutz-Lutz closed Euclidean ball approximation at radius
`b⁻ʳ`) is finite and converges to (hence has liminf equal to) `2`. In particular, whenever
`a = b` (including binary bits `b = 2` and decimal digits `b = 10`), there exists `x ∈ range B`
with `liminf_{r → ∞} K_r^A(x) / r = 2`. The first two conjuncts witness surjectivity of
`ratCodeToReal` onto `ℚ` and existence of optimal plain and prefix-free oracle machines. -/
theorem main :
    (∀ q : ℚ, ∃ c : RatCode, ratCodeToReal c = (q : ℝ)) ∧
    (∀ {α : Type} [Primcodable α] (a : ℕ), 2 ≤ a → ∀ (A : Set ℕ),
      (∃ U : List (Fin a) →. α, IsOptimalPlainOracle a A U) ∧
      (∃ U : List (Fin a) →. α, IsOptimalPrefixOracle a A U)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ × ℝ),
      IsBrownian2D B P →
      ∀ᵐ ω ∂P,
        ∀ (A : Set ℕ) (a b : ℕ), 2 ≤ a → 2 ≤ b →
          (∀ U : List (Fin a) →. (Bool × ℕ) × (Bool × ℕ),
            (IsOptimalPlainOracle a A U ∨ IsOptimalPrefixOracle a A U) →
            (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
              (∀ r : ℕ, kolmTrunc a b U r (B t.toNNReal ω) ≠ ⊤) ∧
              Tendsto (fun r : ℕ =>
                ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop (nhds 2) ∧
              liminf (fun r : ℕ =>
                ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop = 2) ∧
            (a = b → ∃ x ∈ Set.range (fun t : ℝ≥0 => B t ω),
              Tendsto (fun r : ℕ => ((kolmTrunc a b U r x).toNat : ℝ) / (r : ℝ)) atTop (nhds 2) ∧
              liminf (fun r : ℕ => ((kolmTrunc a b U r x).toNat : ℝ) / (r : ℝ)) atTop = 2)) ∧
          (∀ U : List (Fin a) →. RatCode × RatCode,
            (IsOptimalPlainOracle a A U ∨ IsOptimalPrefixOracle a A U) →
            (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
              (∀ r : ℕ, kolmBall a b U r (B t.toNNReal ω) ≠ ⊤) ∧
              Tendsto (fun r : ℕ =>
                ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop (nhds 2) ∧
              liminf (fun r : ℕ =>
                ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop = 2) ∧
            (a = b → ∃ x ∈ Set.range (fun t : ℝ≥0 => B t ω),
              Tendsto (fun r : ℕ => ((kolmBall a b U r x).toNat : ℝ) / (r : ℝ)) atTop (nhds 2) ∧
              liminf (fun r : ℕ => ((kolmBall a b U r x).toNat : ℝ) / (r : ℝ)) atTop = 2))) := by
  sorry

end OMA.S_mo_474295
