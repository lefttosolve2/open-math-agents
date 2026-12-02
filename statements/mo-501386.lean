import Mathlib

/-!
https://mathoverflow.net/questions/501386

The proposed equivalence compares inclusion of a scalar reproducing kernel
Hilbert space in a local Sobolev space with the same regularity of its kernel
on the product. We use the Hilbert feature representation: the functions are
the inner products with feature vectors and the kernel is their Gram matrix.
The orthogonal complement of the closed feature span contributes only the
zero function. The open Euclidean domain is represented in a finite
dimensional real normed space with Lebesgue measure; its norm and normalization
of Lebesgue measure do not affect local membership. Functions are extended
arbitrarily off the open domain. We use the standard modulus of smoothness
characterization of the Hilbert Sobolev space, equivalently the Besov space
with both indices two. For each compact subset take the L² moduli of finite
differences of order strictly above the smoothness at all sufficiently small
dyadic scales. Their scale-normalized bounds must be square summable.
The question had no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_501386

open MeasureTheory
open scoped ENNReal InnerProductSpace

def diff {E V : Type*} [Add E] [Sub V] (h : E) : ℕ → (E → V) → E → V
  | 0, f => f
  | k+1, f => fun x => diff h k f (x+h) - diff h k f x

def localSob {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (U : Set E) (s : ℝ) (f : E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U →
    MemLp f 2 (μ.restrict K) ∧ ∃ (N : ℕ) (b : ℕ → ℝ), Summable (fun j => (b j)^2) ∧
      ∀ j ≥ N, ∀ h : E, ‖h‖ ≤ (1/2:ℝ)^j →
        eLpNorm (diff h (⌊s⌋₊+1) f) 2 (μ.restrict K) ≤
          ENNReal.ofReal (b j * ((2:ℝ)^(-s))^j)

theorem main : ∀ (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (U : Set E), IsOpen U → ∀ (Φ : E → H) (s : ℝ), 0 < s →
    ((∀ v : H, localSob μ U s (fun x => ⟪v, Φ x⟫_ℝ)) ↔
     localSob (μ.prod μ) (U ×ˢ U) s (fun xy => ⟪Φ xy.2, Φ xy.1⟫_ℝ)) := by sorry

end OMA.S_mo_501386
