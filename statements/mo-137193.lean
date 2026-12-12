import Mathlib

/-!
# An analytic local martingale outside the natural Brownian filtration

Source: https://mathoverflow.net/questions/137193
Question by Alexander Shamov, CC BY-SA.
Credit: @treybeathard-jpg

The source allows a continuous filtration carrying Brownian motion
without requiring its initial σ-algebra to be trivial. On a product
extension, reveal an independent fair sign at time zero. For complex
Brownian motion with independent real coordinates of variance t, use
the sign times f(B_t), where f(z)=exp(z²)−1. The signed entire
derivatives are the successive integrands in the holomorphic Itô
formula.

The statement checks the analytic and harmonic derivative identities,
the Brownian product enlargement, almost-sure path continuity and
zero initial value. At every positive time the signed value has no
measurable version from even the full Brownian base, and at time one
it fails every Lᵖ condition for p≥1.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_137193

noncomputable section

def base (z : ℂ) : ℂ := Complex.exp (z^2) - 1

def tower : ℕ → ℂ → ℂ
  | 0 => base
  | n+1 => deriv (tower n)

def signed (b : Bool) (z : ℂ) : ℂ := if b then z else -z

def coin : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac true + (1/2 : ℝ≥0∞) • Measure.dirac false

def standard : Measure ℝ := gaussianReal 0 1

def gaussianPlane : Measure (ℝ × ℝ) := standard.prod standard

def complexValue (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

def witness {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) (p : Bool × Ω) : ℂ :=
  signed p.1 (tower n (complexValue (B₁ t p.2, B₂ t p.2)))

theorem main :
    (∀ (b : Bool) (n : ℕ) (z : ℂ),
      HasDerivAt (fun w => signed b (tower n w)) (signed b (tower (n+1) z)) z ∧
      InnerProductSpace.HarmonicAt (fun w => signed b (tower n w)) z) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B₁ B₂ : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B₁ P → IsBrownianReal B₂ P →
      (∀ t, IndepFun (B₁ t) (B₂ t) P) →
      IndepFun (Prod.fst : Bool × Ω → Bool) Prod.snd (coin.prod P) ∧
      IsBrownianReal (fun (t : ℝ≥0) (a : Bool × Ω) => B₁ t a.2) (coin.prod P) ∧
      IsBrownianReal (fun (t : ℝ≥0) (a : Bool × Ω) => B₂ t a.2) (coin.prod P) ∧
      (∀ᵐ a ∂(coin.prod P), witness B₁ B₂ 0 0 a = 0) ∧
      (∀ n : ℕ, ∀ᵐ a ∂(coin.prod P), Continuous (fun t => witness B₁ B₂ n t a)) ∧
      (∀ t : ℝ≥0, t ≠ 0 →
        ¬ ∃ g : Bool × Ω → ℂ,
          @Measurable (Bool × Ω) ℂ (MeasurableSpace.comap Prod.snd inferInstance) inferInstance g ∧
          witness B₁ B₂ 0 t =ᵐ[coin.prod P] g) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → ¬ MemLp (witness B₁ B₂ 0 1) p (coin.prod P) := by
  sorry

end
end OMA.S_mo_137193
