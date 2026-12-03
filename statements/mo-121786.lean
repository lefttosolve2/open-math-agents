import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Ring

/-!
# Characterizing the dual of W₀^{s,p}
Source: https://mathoverflow.net/questions/121786

For a bounded open set Ω with smooth boundary, use the intrinsic Gagliardo space
W^{s,p}(Ω). Its graph consists of (u, D u), where
D u(x,y) = (u(x) - u(y)) / ‖x-y‖^{s + N/p} is in L^p(Ω × Ω).
The graph has the maximum of the two L^p norms, equivalent to the usual Gagliardo
norm. W₀^{s,p}(Ω) is the closure in this graph of the compactly supported smooth
test functions.

The representation in the question's “or something like this” clause is
F = f₀ + D* f₁, with f₀ in L^{p'}(Ω) and f₁ in L^{p'}(Ω × Ω),
where p' is the Hölder conjugate of p. The second integral is the definition of
the adjoint pairing. The statement covers both the space in the title and the
full space mentioned in the body. All functions and functionals are real.
-/

namespace OMA.S_mo_121786

open MeasureTheory Set
open scoped ENat ENNReal Topology

noncomputable section

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

def SmoothBoundary {N : ℕ} (Ω : Set (Space N)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set (Space N), IsOpen U ∧ x ∈ U ∧
    ∃ r : Space N → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r U ∧ r x = 0 ∧
      fderiv ℝ r x ≠ 0 ∧ Ω ∩ U = {y | r y < 0} ∩ U

abbrev domainMeasure {N : ℕ} (Ω : Set (Space N)) : Measure (Space N) :=
  volume.restrict Ω

abbrev pairMeasure {N : ℕ} (Ω : Set (Space N)) : Measure (Space N × Space N) :=
  (domainMeasure Ω).prod (domainMeasure Ω)

def differenceQuotient {N : ℕ} (s : ℝ) (p : ℝ≥0∞) (u : Space N → ℝ)
    (z : Space N × Space N) : ℝ :=
  (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (s + (N : ℝ) / p.toReal)

abbrev Ambient {N : ℕ} (Ω : Set (Space N)) (p : ℝ≥0∞) :=
  Lp ℝ p (domainMeasure Ω) × Lp ℝ p (pairMeasure Ω)

def sobolev {N : ℕ} (Ω : Set (Space N)) (s : ℝ) (p : ℝ≥0∞) :
    Submodule ℝ (Ambient Ω p) where
  carrier := {v | (v.2 : Space N × Space N → ℝ) =ᵐ[pairMeasure Ω]
    differenceQuotient s p v.1}
  zero_mem' := by
    change ((0 : Lp ℝ p (pairMeasure Ω)) : Space N × Space N → ℝ) =ᵐ[pairMeasure Ω]
      differenceQuotient s p (0 : Lp ℝ p (domainMeasure Ω))
    have hz := Lp.coeFn_zero ℝ p (domainMeasure Ω)
    filter_upwards [Lp.coeFn_zero ℝ p (pairMeasure Ω),
      (Measure.quasiMeasurePreserving_fst (μ := domainMeasure Ω)
        (ν := domainMeasure Ω)).ae_eq_comp hz,
      (Measure.quasiMeasurePreserving_snd (μ := domainMeasure Ω)
        (ν := domainMeasure Ω)).ae_eq_comp hz] with z h h₁ h₂
    change (0 : Lp ℝ p (pairMeasure Ω)) z = 0 at h
    change (0 : Lp ℝ p (domainMeasure Ω)) z.1 = 0 at h₁
    change (0 : Lp ℝ p (domainMeasure Ω)) z.2 = 0 at h₂
    rw [h, differenceQuotient, h₁, h₂, sub_self, zero_div]
  add_mem' := by
    intro v w hv hw
    change v.2 =ᵐ[pairMeasure Ω] differenceQuotient s p v.1 at hv
    change w.2 =ᵐ[pairMeasure Ω] differenceQuotient s p w.1 at hw
    change (v.2 + w.2 : Lp ℝ p (pairMeasure Ω)) =ᵐ[pairMeasure Ω]
      differenceQuotient s p (v.1 + w.1 : Lp ℝ p (domainMeasure Ω))
    have h := Lp.coeFn_add v.1 w.1
    filter_upwards [hv, hw, Lp.coeFn_add v.2 w.2,
      (Measure.quasiMeasurePreserving_fst (μ := domainMeasure Ω)
        (ν := domainMeasure Ω)).ae_eq_comp h,
      (Measure.quasiMeasurePreserving_snd (μ := domainMeasure Ω)
        (ν := domainMeasure Ω)).ae_eq_comp h] with z hvz hwz h₂ h₃ h₄
    change (v.2 + w.2) z = v.2 z + w.2 z at h₂
    change (v.1 + w.1) z.1 = v.1 z.1 + w.1 z.1 at h₃
    change (v.1 + w.1) z.2 = v.1 z.2 + w.1 z.2 at h₄
    rw [h₂, hvz, hwz]
    simp only [differenceQuotient, h₃, h₄]
    rw [← add_div]
    congr 1
    ring
  smul_mem' := by
    intro c v hv
    change v.2 =ᵐ[pairMeasure Ω] differenceQuotient s p v.1 at hv
    change (c • v.2 : Lp ℝ p (pairMeasure Ω)) =ᵐ[pairMeasure Ω]
      differenceQuotient s p (c • v.1 : Lp ℝ p (domainMeasure Ω))
    have h := Lp.coeFn_smul c v.1
    filter_upwards [hv, Lp.coeFn_smul c v.2,
      (Measure.quasiMeasurePreserving_fst (μ := domainMeasure Ω)
        (ν := domainMeasure Ω)).ae_eq_comp h,
      (Measure.quasiMeasurePreserving_snd (μ := domainMeasure Ω)
        (ν := domainMeasure Ω)).ae_eq_comp h] with z hvz h₂ h₃ h₄
    change (c • v.2) z = c * v.2 z at h₂
    change (c • v.1) z.1 = c * v.1 z.1 at h₃
    change (c • v.1) z.2 = c * v.1 z.2 at h₄
    rw [h₂, hvz]
    simp only [differenceQuotient, h₃, h₄, ← mul_sub, mul_div_assoc]

def sobolevZero {N : ℕ} (Ω : Set (Space N)) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Submodule ℝ (sobolev Ω s p) :=
  (Submodule.span ℝ {v : sobolev Ω s p | ∃ u : Space N → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
    (((v : Ambient Ω p).1 : Space N → ℝ) =ᵐ[domainMeasure Ω] u)}).topologicalClosure

def Representable {N : ℕ} {Ω : Set (Space N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : E → Ambient Ω p)
    (F : E →L[ℝ] ℝ) : Prop :=
  ∃ f₀ : Lp ℝ p.conjExponent (domainMeasure Ω),
  ∃ f₁ : Lp ℝ p.conjExponent (pairMeasure Ω),
    ∀ u : E, F u =
      (∫ x, f₀ x * (j u).1 x ∂domainMeasure Ω) +
      (∫ z, f₁ z * (j u).2 z ∂pairMeasure Ω)

theorem main :
    ∀ (N : ℕ) (_ : 0 < N) (Ω : Set (Space N)),
    IsOpen Ω → Bornology.IsBounded Ω → SmoothBoundary Ω →
    ∀ (s : ℝ), 0 < s → s < 1 →
    ∀ (p : ℝ≥0∞), ∀ hp : 1 < p, p < ∞ →
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    (∀ F : sobolev Ω s p →L[ℝ] ℝ, Representable Subtype.val F) ∧
    (∀ F : sobolevZero Ω s p →L[ℝ] ℝ,
      Representable (fun (u : sobolevZero Ω s p) => u.val.val) F) := by sorry

end

end OMA.S_mo_121786
