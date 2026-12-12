import Mathlib

/-!
# Capacity for positivity-preserving nonregular forms

Source: https://mathoverflow.net/questions/279339
Credit: @treybeathard-jpg

The graph formulation allows an algebraic inclusion into L². A continuous
inclusion gives the ordinary form energy plus the L² mass. The second part
uses two independent Sobolev intervals inside the original unsplit topology.
-/

namespace OMA.S_mo_279339

open Set Filter MeasureTheory
open scoped ENNReal Topology

abbrev L2 {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ
abbrev Bilinear (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  H →L[ℝ] H →L[ℝ] ℝ

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure X}

abbrev Inclusion (μ : Measure X) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  H →ₗ[ℝ] L2 μ

def Coercive (a : Bilinear H) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : H, c * ‖u‖^2 ≤ a u u

def PartsOrthogonal (j : Inclusion μ H) (a : Bilinear H) : Prop :=
  ∀ u : H, ∃ up un : H,
    (j up : X → ℝ) =ᵐ[μ] (fun x => max (j u x) 0) ∧
    (j un : X → ℝ) =ᵐ[μ] (fun x => max (-j u x) 0) ∧ a up un = 0

def CompactCore (j : Inclusion μ H) : Set H :=
  {u | ∃ f : X → ℝ, Continuous f ∧ HasCompactSupport f ∧ (j u : X → ℝ) =ᵐ[μ] f}

def UniformCore (j : Inclusion μ H) : Prop :=
  ∀ (f : X → ℝ), Continuous f → HasCompactSupport f → ∀ ε : ℝ, 0 < ε →
    ∃ (u : H) (g : X → ℝ), Continuous g ∧ HasCompactSupport g ∧
      (j u : X → ℝ) =ᵐ[μ] g ∧ ∀ x, |f x - g x| < ε

/-- Closed graph relation. A nontrivial vertical fiber is removed by the infimum over the fiber. -/
def GraphRelation (j : Inclusion μ H) : Set (H × L2 μ) :=
  closure (range fun u : H => (u, j u))

noncomputable def RelaxedEnergy (j : Inclusion μ H) (a : Bilinear H) (f : L2 μ) : ℝ≥0∞ :=
  ⨅ h : {u : H // (u, f) ∈ GraphRelation j}, ENNReal.ofReal (a h.1 h.1 + ‖f‖^2)

noncomputable def OpenCapacity (j : Inclusion μ H) (a : Bilinear H) (U : Set X) : ℝ≥0∞ :=
  ⨅ f : {f : L2 μ // ∀ᵐ x ∂μ.restrict U, 1 ≤ f x}, RelaxedEnergy j a f.1

noncomputable def Capacity (j : Inclusion μ H) (a : Bilinear H) (A : Set X) : ℝ≥0∞ :=
  ⨅ U : {U : Set X // IsOpen U ∧ A ⊆ U}, OpenCapacity j a U.1

def QuasiContinuous (C : Set X → ℝ≥0∞) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set X, IsOpen U ∧ C U < ε ∧ ContinuousOn f Uᶜ

def IsCoreLimit (j : Inclusion μ H) (a : Bilinear H) (f : L2 μ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ u ∈ CompactCore j, RelaxedEnergy j a (f - j u) < ε

def CapacityProperties (j : Inclusion μ H) (a : Bilinear H) : Prop :=
  Capacity j a ∅ = 0 ∧ Monotone (Capacity j a) ∧ (∀ U : Set X, IsOpen U →
    Capacity j a U = OpenCapacity j a U) ∧
    (∀ A : Set X, μ A ≤ Capacity j a A) ∧
    (∀ A : ℕ → Set X, Capacity j a (⋃ i, A i) ≤ ∑' i, Capacity j a (A i)) ∧
    (∀ A B : Set X, Capacity j a (A ∪ B) + Capacity j a (A ∩ B) ≤
      Capacity j a A + Capacity j a B) ∧
    (∀ K : Set X, IsCompact K → Capacity j a K < ⊤) ∧
    (∀ A : ℕ → Set X, Monotone A → Capacity j a (⋃ i, A i) = ⨆ i, Capacity j a (A i)) ∧
    (∀ K : ℕ → Set X, Antitone K → (∀ i, IsCompact (K i)) →
      Capacity j a (⋂ i, K i) = ⨅ i, Capacity j a (K i)) ∧
    (∀ f : L2 μ, IsCoreLimit j a f →
      ∃ v : X → ℝ, (f : X → ℝ) =ᵐ[μ] v ∧ QuasiContinuous (Capacity j a) v) ∧
    (Continuous j → ∀ u : H, RelaxedEnergy j a (j u) = ENNReal.ofReal (a u u + ‖j u‖^2))

abbrev Interval := Icc (-1 : ℝ) 1
noncomputable abbrev IntervalMeasure : Measure Interval := Measure.comap Subtype.val volume
noncomputable abbrev LeftMeasure : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 0)
noncomputable abbrev RightMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
abbrev IntervalData := (ℝ × L2 LeftMeasure) × (ℝ × L2 RightMeasure)

noncomputable def leftValue (u : IntervalData) (x : ℝ) : ℝ :=
  u.1.1 + ∫ z in (-1 : ℝ)..x, u.1.2 z

noncomputable def rightValue (u : IntervalData) (x : ℝ) : ℝ :=
  u.2.1 + ∫ z in (0 : ℝ)..x, u.2.2 z

noncomputable def GlueValue (u : IntervalData) (x : Interval) : ℝ :=
  if x.1 < 0 then leftValue u x.1 else rightValue u x.1

noncomputable def IntervalForm (u v : IntervalData) : ℝ :=
  (∫ x in (-1 : ℝ)..0, leftValue u x * leftValue v x + u.1.2 x * v.1.2 x) +
  ∫ x in (0 : ℝ)..1, rightValue u x * rightValue v x + u.2.2 x * v.2.2 x

/-- The gap at zero belongs to the domain, but no modification is quasi-continuous on the original interval. -/
def SplitIntervalObstruction : Prop :=
  ∃ (j : Inclusion IntervalMeasure IntervalData) (a : Bilinear IntervalData),
    Function.Injective j ∧ Continuous j ∧ Coercive a ∧ PartsOrthogonal j a ∧ UniformCore j ∧
    ¬ Dense (CompactCore j) ∧
    (∀ u : IntervalData, (j u : Interval → ℝ) =ᵐ[IntervalMeasure] GlueValue u) ∧
    (∀ u v, a u v = IntervalForm u v) ∧
    (∀ U : Set Interval, IsOpen U → U.Nonempty → (1 / 2 : ℝ≥0∞) ≤ Capacity j a U) ∧
    ¬ ∃ v : Interval → ℝ, (j ((0, 0), (1, 0)) : Interval → ℝ) =ᵐ[IntervalMeasure] v ∧
      QuasiContinuous (Capacity j a) v

theorem main :
    (∀ (X H : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (μ : Measure X) (j : Inclusion μ H) (a : Bilinear H),
      Function.Injective j → Coercive a → PartsOrthogonal j a → UniformCore j →
      CapacityProperties j a) ∧ SplitIntervalObstruction := by
  sorry

end OMA.S_mo_279339
