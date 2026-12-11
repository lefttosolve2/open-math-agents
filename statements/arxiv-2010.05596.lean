import Mathlib

/-!
# Rational uniformization of the degenerate Gauss spectral curve

Kohei Iwaki and Omar Kidwai, *Topological recursion and uncoupled BPS
structures I: BPS spectrum and free energies*, Example 2.8,
equations (2.20), (2.28), and (2.30)–(2.31).
https://arxiv.org/abs/2010.05596

The displayed rational functions parametrize the punctured spectral curve
with the mass parameters of Assumption 2.5. The inverse is also holomorphic,
and negating the parameter induces the covering involution.
-/

namespace OMA.S_arxiv_2010_05596

def parameterDomain (m₁ mInf : ℂ) : Set ℂ :=
  {z | z ^ 2 ≠ m₁ ^ 2 ∧ z ^ 2 ≠ mInf ^ 2}

def spectralCurve (m₁ mInf : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧
    p.2 ^ 2 = (mInf ^ 2 * p.1 - (mInf ^ 2 - m₁ ^ 2)) / (p.1 * (p.1 - 1) ^ 2)}

noncomputable def parametrization (m₁ mInf z : ℂ) : ℂ × ℂ :=
  ((m₁ ^ 2 - mInf ^ 2) / (z ^ 2 - mInf ^ 2), -(z * (z ^ 2 - mInf ^ 2)) / (z ^ 2 - m₁ ^ 2))

noncomputable def parameter (p : ℂ × ℂ) : ℂ := (p.1 - 1) * p.2

theorem main :
    ∀ (m₁ mInf : ℂ), m₁ * mInf * (m₁ + mInf) * (m₁ - mInf) ≠ 0 →
    Set.BijOn (parametrization m₁ mInf) (parameterDomain m₁ mInf) (spectralCurve m₁ mInf) ∧
    Set.InvOn parameter (parametrization m₁ mInf) (parameterDomain m₁ mInf)
      (spectralCurve m₁ mInf) ∧
    AnalyticOnNhd ℂ (parametrization m₁ mInf) (parameterDomain m₁ mInf) ∧
    AnalyticOnNhd ℂ parameter (spectralCurve m₁ mInf) ∧
    (∀ z ∈ parameterDomain m₁ mInf,
      parametrization m₁ mInf (-z) =
        ((parametrization m₁ mInf z).1, -(parametrization m₁ mInf z).2)) := by
  sorry

end OMA.S_arxiv_2010_05596
