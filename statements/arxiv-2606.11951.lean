import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Probability.Distributions.Gaussian.Real

namespace OMA.S_arxiv_2606_11951

open MeasureTheory ProbabilityTheory Set

noncomputable abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

def L2Unit : Type :=
  Lp ℝ 2 unitMeasure

noncomputable instance instNormedAddCommGroupL2Unit : NormedAddCommGroup L2Unit :=
  inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 unitMeasure))

noncomputable instance instInnerProductSpaceL2Unit : InnerProductSpace ℝ L2Unit :=
  inferInstanceAs (InnerProductSpace ℝ (Lp ℝ 2 unitMeasure))

instance instCompleteSpaceL2Unit : CompleteSpace L2Unit :=
  inferInstanceAs (CompleteSpace (Lp ℝ 2 unitMeasure))

noncomputable instance instMeasurableSpaceL2Unit : MeasurableSpace L2Unit :=
  borel L2Unit

instance instBorelSpaceL2Unit : BorelSpace L2Unit :=
  ⟨rfl⟩

noncomputable def toL2Unit (f : ℝ → ℝ) : L2Unit :=
  @dite L2Unit (MemLp f 2 unitMeasure) (Classical.propDecidable _)
    (fun hf => hf.toLp f) (fun _ => 0)

def bridgeCov (s t : ℝ) : ℝ :=
  min s t - s * t

def IsBrownianBridgeProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ω, ContinuousOn (B ω) (Icc 0 1) ∧ B ω 0 = 0 ∧ B ω 1 = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω => B ω t)) ∧
    ∀ (m : ℕ) (t : Fin m → ℝ) (c : Fin m → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      P.map (fun ω => ∑ i, c i * B ω (t i)) =
        gaussianReal 0 (∑ i, ∑ j, c i * c j * bridgeCov (t i) (t j)).toNNReal

def IsReflectedBrownianBridgeLaw (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (P : Measure Ω) (B : Ω → ℝ → ℝ),
      IsBrownianBridgeProcess P B ∧
        μ = P.map (fun ω => toL2Unit (fun x => |B ω x|))

def IsC1Bounded (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ (∃ M : ℝ, ∀ y, |g y| ≤ M) ∧ ∃ M' : ℝ, ∀ y, ‖fderiv ℝ g y‖ ≤ M'

def IsCylinderFCb1 (F : L2Unit → ℝ) : Prop :=
  ∃ (k : ℕ) (ℓ : Fin k → L2Unit) (g : (Fin k → ℝ) → ℝ),
    IsC1Bounded k g ∧ ∀ z : L2Unit, F z = g (fun i => inner ℝ (ℓ i) z)

def IsCompactlySupportedSmooth (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo (0 : ℝ) 1

noncomputable def ibpfBoundary (μ : Measure L2Unit) (h : ℝ → ℝ) (F : L2Unit → ℝ) : ℝ :=
  (∫ z : L2Unit, fderiv ℝ F z (toL2Unit h) ∂μ) +
    ∫ z : L2Unit, F z * inner ℝ (toL2Unit (iteratedDeriv 2 h)) z ∂μ

/-- Open problem (Martin Grothaus and Nicolas Renner, *On Skorokhod Problems for Reflected and
Singular Stochastic Heat Equations*, `arXiv:2606.11951v1`, Abstract and Section 1, 2026): does
there exist a Hilbert space `H` densely embedded in `L^2(0, 1)` (containing `C_c^∞(0, 1)`) and
an `H'`-valued Borel vector measure `V` of bounded variation on `L^2(0, 1)` representing the
distributional right-hand side `ibpfBoundary μ h F` of the Grothaus-Vosshall integration by parts
formula with respect to the reflected Brownian bridge law `μ` on `L^2(0, 1)` for all test
directions `h` and all cylinder functionals `F ∈ FC_b^1(L^2(0, 1))`? -/
theorem main :
    ∀ μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ →
      ∃ (H : Type) (instN : NormedAddCommGroup H),
        letI : NormedAddCommGroup H := instN
        ∃ (instI : InnerProductSpace ℝ H) (_ : CompleteSpace H),
          letI : InnerProductSpace ℝ H := instI
          ∃ (j : H →L[ℝ] L2Unit) (V : VectorMeasure L2Unit (StrongDual ℝ H)),
            Function.Injective j ∧ DenseRange j ∧
              (∀ h : ℝ → ℝ, IsCompactlySupportedSmooth h → toL2Unit h ∈ range j) ∧
              IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ H) V) ∧
              ∀ (h : ℝ → ℝ) (u : H), IsCompactlySupportedSmooth h → j u = toL2Unit h →
                ∀ F : L2Unit → ℝ, IsCylinderFCb1 F →
                  ibpfBoundary μ h F = (∫ᵛ z, F z ∂•V) u := by
  sorry

end OMA.S_arxiv_2606_11951
