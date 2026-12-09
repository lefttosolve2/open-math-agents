import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lifting a semicommutative von Neumann algebra into an algebra of operator-valued functions

Source: https://mathoverflow.net/questions/450790 (asked by P. P. Tuong).

Given a complete probability space `(Ω, μ)` and a von Neumann algebra `M` acting on a complex
Hilbert space `H`, let `WeakStarLinfty μ M` denote the space of essentially bounded functions
`f : Ω → M` such that `ω ↦ φ (f ω)` is measurable for every `φ` in the predual `M_*` of
ultraweakly continuous linear functionals on `M`. Under the canonical identification of the
von Neumann algebra tensor product `L^∞(Ω, μ) \overline{⊗} M` with the quotient of
`WeakStarLinfty μ M` modulo `{f | ∀ φ ∈ M_*, essSup_ω |φ (f ω)| = 0}`, does there necessarily
exist a mapping `ρ : L^∞(Ω, μ) \overline{⊗} M → WeakStarLinfty μ M` such that for all `x, y`,
`c ∈ ℂ`, and `ω ∈ Ω`:
1. `ρ x` belongs to the equivalence class `x`,
2. `(ρ (x + c • y)) ω = (ρ x) ω + c • (ρ y) ω`,
3. `(ρ (x * y)) ω = (ρ x) ω * (ρ y) ω`,
4. `(ρ 1) ω = 1`,
5. `(ρ (star x)) ω = star ((ρ x) ω)`?
-/

namespace OMA.S_mo_450790

/-- Membership in the predual `M_*` of a concrete von Neumann algebra `M ⊆ B(H)`: the ultraweakly
continuous bounded linear functionals `φ : M →L[ℂ] ℂ`, characterized as
`φ a = ∑' n, inner (v n) (a (u n))` with `∑' n, ‖u n‖ ^ 2 < ∞` and `∑' n, ‖v n‖ ^ 2 < ∞`. -/
def IsInPredual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (φ : M.toStarSubalgebra →L[ℂ] ℂ) : Prop :=
  ∃ u v : ℕ → H, Summable (fun n => ‖u n‖ ^ 2) ∧ Summable (fun n => ‖v n‖ ^ 2) ∧
    ∀ a : M.toStarSubalgebra,
      HasSum (fun n => @inner ℂ H _ (v n) ((a : H →L[ℂ] H) (u n))) (φ a)

/-- The space `mathscr L^∞_*(Ω, M)` of essentially bounded weak*-measurable functions `f : Ω → M`,
requiring `essSup_ω ‖f ω‖_M < ∞` and measurability of `ω ↦ φ (f ω)` for every `φ ∈ M_*`. -/
def WeakStarLinfty {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Type :=
  {f : Ω → M.toStarSubalgebra //
    essSup (fun ω => (‖f ω‖₊ : ENNReal)) μ < ⊤ ∧
      ∀ φ : M.toStarSubalgebra →L[ℂ] ℂ, IsInPredual M φ → Measurable (fun ω => φ (f ω))}

/-- Bounded measurable scalar multiplication operators `g ⊗ 1_H` on `L²(Ω, μ; H)`. -/
def IsScalarMultOp {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : MeasureTheory.Lp H 2 μ →L[ℂ] MeasureTheory.Lp H 2 μ) : Prop :=
  ∃ (g : Ω → ℂ) (C : ℝ), Measurable g ∧ (∀ ω, ‖g ω‖ ≤ C) ∧
    ∀ ξ : MeasureTheory.Lp H 2 μ,
      (T ξ : Ω → H) =ᵐ[μ] fun ω => g ω • (ξ : Ω → H) ω

/-- Constant fiber operators `1_{L^∞(Ω)} ⊗ a` (`a ∈ M`) on `L²(Ω, μ; H)`. -/
def IsFiberOp {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (T : MeasureTheory.Lp H 2 μ →L[ℂ] MeasureTheory.Lp H 2 μ) : Prop :=
  ∃ a : M.toStarSubalgebra, ∀ ξ : MeasureTheory.Lp H 2 μ,
    (T ξ : Ω → H) =ᵐ[μ] fun ω => (a : H →L[ℂ] H) ((ξ : Ω → H) ω)

/-- Generating set `(L^∞(Ω, μ) ⊗ 1_H) ∪ (1_{L^∞(Ω)} ⊗ M)` in `B(L²(Ω, μ; H))`. -/
def tensorGenerators {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    Set (MeasureTheory.Lp H 2 μ →L[ℂ] MeasureTheory.Lp H 2 μ) :=
  {T | IsScalarMultOp μ T ∨ IsFiberOp μ M T}

/-- The von Neumann algebra tensor product `L^∞(Ω, μ) \overline{⊗} M`, realized on
`L²(Ω, μ; H) ≅ L²(Ω, μ) \widehat{⊗} H` as the double commutant of `tensorGenerators μ M`. -/
noncomputable def tensorVonNeumannAlgebra {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : VonNeumannAlgebra (MeasureTheory.Lp H 2 μ) :=
  VonNeumannAlgebra.commutant
    { toStarSubalgebra := StarSubalgebra.centralizer ℂ (tensorGenerators μ M)
      centralizer_centralizer' :=
        Set.centralizer_centralizer_centralizer
          (tensorGenerators μ M ∪ star (tensorGenerators μ M)) }

/-- Membership of `f ∈ WeakStarLinfty μ M` in the equivalence class of
`x ∈ L^∞(Ω, μ) \overline{⊗} M` under the canonical identification with
`WeakStarLinfty μ M / {h | ∀ φ ∈ M_*, essSup_ω |φ (h ω)| = 0}` via `L¹(Ω, μ; M_*)` duality. -/
def Represents {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (f : WeakStarLinfty μ M)
    (x : (tensorVonNeumannAlgebra μ M).toStarSubalgebra) : Prop :=
  ∀ ξ η : MeasureTheory.Lp H 2 μ,
    @inner ℂ (MeasureTheory.Lp H 2 μ) _ η
        ((x : MeasureTheory.Lp H 2 μ →L[ℂ] MeasureTheory.Lp H 2 μ) ξ) =
      ∫ ω, @inner ℂ H _ ((η : Ω → H) ω)
        (((f.1 ω : M.toStarSubalgebra) : H →L[ℂ] H) ((ξ : Ω → H) ω)) ∂μ

/-- Does there necessarily exist, for every complete probability space `(Ω, μ)` and every von
Neumann algebra `M`, a mapping `ρ : L^∞(Ω, μ) \overline{⊗} M → WeakStarLinfty μ M` selecting a
representative of each class and preserving `ℂ`-linear combinations, products, `1`, and `*` at
every point `ω ∈ Ω`? -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] [μ.IsComplete]
      (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H),
      ∃ ρ : (tensorVonNeumannAlgebra μ M).toStarSubalgebra → WeakStarLinfty μ M,
        (∀ x : (tensorVonNeumannAlgebra μ M).toStarSubalgebra, Represents μ M (ρ x) x) ∧
        (∀ (x y : (tensorVonNeumannAlgebra μ M).toStarSubalgebra) (c : ℂ) (ω : Ω),
          (ρ (x + c • y)).1 ω = (ρ x).1 ω + c • (ρ y).1 ω) ∧
        (∀ (x y : (tensorVonNeumannAlgebra μ M).toStarSubalgebra) (ω : Ω),
          (ρ (x * y)).1 ω = (ρ x).1 ω * (ρ y).1 ω) ∧
        (∀ ω : Ω, (ρ 1).1 ω = 1) ∧
        (∀ (x : (tensorVonNeumannAlgebra μ M).toStarSubalgebra) (ω : Ω),
          (ρ (star x)).1 ω = star ((ρ x).1 ω)) := by
  sorry

end OMA.S_mo_450790
