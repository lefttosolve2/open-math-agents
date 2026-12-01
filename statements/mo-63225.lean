import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Eigenfunctions of Gaussian convolution between bounded windows

Source: https://mathoverflow.net/questions/63225
Credit: @pq321

The ambient functions represent real L² classes. The conclusion also works
for locally integrable input on the bounded input window. In whitened
coordinates a nondegenerate centered Gaussian has the kernel below, up to
a constant. Each term uses a polynomial in the two coordinate vectors.
-/

namespace OMA.S_mo_63225
open MeasureTheory
noncomputable section

variable {E : Type*} [MeasurableSpace E] {d : ℕ}

def dot (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i
def weight (x : Fin d → ℝ) : ℝ := Real.exp (-dot x x / 2)
def gaussian (x y : Fin d → ℝ) : ℝ :=
  Real.exp (-(∑ i, (x i - y i)^2) / 2)

def masked (s : Set E) (f : E → ℝ) : E → ℝ := s.indicator f

def applyKernel (μ : Measure E) (v : E → Fin d → ℝ)
    (A B : Set E) (f : E → ℝ) : E → ℝ :=
  masked B (fun y => ∫ x in A, gaussian (v x) (v y) * f x ∂μ)

def term (μ : Measure E) (v : E → Fin d → ℝ)
    (A : Set E) (f : E → ℝ) (k : ℕ) (y : E) : ℝ :=
  ∫ x in A, weight (v x) * weight (v y) * f x *
    (dot (v x) (v y))^k / k.factorial ∂μ

/-- Nonzero eigenfunctions are exactly the lifts of eigenfunctions on
the overlap. Each lift is given by an absolutely convergent expansion
in finite-rank polynomial kernels. The zero function belongs to every
eigenspace as usual. -/
theorem main (μ : Measure E) (v : E → Fin d → ℝ) (hv : ∀ i, Measurable (fun x => v x i))
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (R : ℝ) (hb : ∀ x ∈ A, ∀ i, |v x i| ≤ R)
    (f : E → ℝ) (hf : MemLp f 2 μ) (hfin : μ A ≠ ⊤) (eigenvalue : ℝ) (hne : eigenvalue ≠ 0) :
    (applyKernel μ v A B f =ᵐ[μ] fun y => eigenvalue * f y) ↔
      ∃ g : E → ℝ, IntegrableOn g (A ∩ B) μ ∧
        (applyKernel μ v (A ∩ B) (A ∩ B) g =ᵐ[μ] fun y => eigenvalue * g y) ∧
        (∀ᵐ y ∂μ, y ∈ B →
          HasSum (fun k => term μ v (A ∩ B) g k y) (eigenvalue * f y)) ∧
        (∀ᵐ y ∂μ, y ∉ B → f y = 0) := by
  sorry

end
end OMA.S_mo_63225
