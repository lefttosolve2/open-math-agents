import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A single time control for all starting positions
Source: https://mathoverflow.net/questions/433461
Use the Fattorini–Russell moment method. For the finite-interval
biorthogonal estimate see Micu and Zuazua, An introduction to the
controllability of partial differential equations, Theorems 6.4 and 6.7,
https://verso.mat.uam.es/web/ezuazua/documentos_public/archivos/publicaciones/argel.pdf.

Take elapsed horizon T, starting at time zero. Extend g by zero outside
(0,T), so exits after T contribute zero. Use the isometric control
parameter q in L²(0,T/2): set g(t)=q(T/2-t) for 0<t<T/2, zero otherwise.
Thus g(T-τ)=q(τ-T/2) for T/2<τ<T. The delay keeps the exit density
series away from the singular time zero.

For k=(n+1)π the killed transition kernel has sine terms
2 sin(kx) sin(ky) exp(-k²T/2); minus half the derivative at y=1
gives the right exit flux. Hence the expectation E(q,x) has the
expansion below, with Fₙ=2∫ f(y)sin(ky)dy (uniformly bounded by
Cauchy–Schwarz), bₙ=(-1)^n k, dₙ=exp(-k²T/4). Use the continuous
moment functionals Lₙ(q)=∫ exp(-k²s/2)q(s)ds on (0,T/2).
These heat-kernel and biorthogonality facts are the analytic inputs.
We construct the control by a norm convergent series, evaluate all
its moments, and prove cancellation for every x simultaneously.
-/

open Filter MeasureTheory Set

namespace OMA.S_mo_433461

noncomputable abbrev Control (T : ℝ) := Lp ℝ 2 (volume.restrict (Ioo (0:ℝ) (T/2)))

noncomputable def freq (n : ℕ) := ((n:ℝ)+1) * Real.pi
noncomputable def flux (n : ℕ) := (-1:ℝ)^n * freq n
noncomputable def decay (T : ℝ) (n : ℕ) := Real.exp (-(Real.pi^2*T/4) * ((n:ℝ)+1)^2)
noncomputable def weight (T : ℝ) (F : ℕ → ℝ) (n : ℕ) := -(F n / flux n) * decay T n

theorem main : ∀ (T : ℝ), 0 < T → ∀ (F : ℕ → ℝ) (E : Control T → ℝ → ℝ)
    (L : ℕ → Control T →L[ℝ] ℝ) (v : ℕ → Control T) (C M w : ℝ),
    0 ≤ C → 0 ≤ M → (∀ n, |F n| ≤ C) →
    (∀ n q, L n q = ∫ s in Ioo (0:ℝ) (T/2), Real.exp (-(freq n)^2*s/2) * q s) →
    (∀ i j, L i (v j) = if i = j then 1 else 0) →
    (∀ n, ‖v n‖ ≤ M * Real.exp (w*((n:ℝ)+1))) →
    (∀ q x, x ∈ Ioo (0:ℝ) 1 → E q x = ∑' n,
      Real.sin (freq n*x) * (decay T n ^ 2 * F n + flux n * decay T n * L n q)) →
    ∃ q : Control T, HasSum (fun n => weight T F n • v n) q ∧
      (∀ i, L i q = weight T F i) ∧ ∀ x ∈ Ioo (0:ℝ) 1, E q x = 0 := by
  sorry

end OMA.S_mo_433461
