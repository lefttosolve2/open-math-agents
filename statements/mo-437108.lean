import Mathlib

/-!
# Using a maximum principle to deduce regularity

Source: https://mathoverflow.net/questions/437108
Credit: @bufoproover

Let Ω be a bounded domain in ℝ and let T > 0. Suppose that
u ∈ C(0,T; H²(Ω)) ∩ L²(0,T; H³(Ω)) and that
a₁, …, a₅ ∈ C(0,T; H¹(Ω)). Consider the PDE on Ω × [0,T]:

∂ₜu = a₁∂ₓ²u + a₂∂ₓu + a₃u + a₄u² + a₅.

The source notes the weaker regularity
∂ₜu ∈ C(0,T; L²(Ω)) ∩ L²(0,T; H¹(Ω)) and asks how a refined
maximum principle could give ∂ₜu ∈ C(0,T; H¹(Ω)). The theorem states
this proposed regularity upgrade. The source mentions joint C¹ regularity
on [0,T] × 𝕋 via one-dimensional Sobolev embedding as motivation; the
upgrade itself concerns the stated bounded real domain and the open time
interval, and assumes neither periodicity nor endpoint traces.

A domain is a nonempty connected open set. The functions are real-valued,
and the measures are restrictions of Lebesgue measure. An Hᵏ element is
represented by the tuple of spatial L² classes of its successive weak
derivatives of orders 0 through k, where order 0 is the function itself.
The finite product norm is equivalent to the Sobolev norm. Time continuity
is on (0,T), and time L² is Bochner L². The H³ tuple agrees with the H²
tuple in orders 0 through 2 for almost every time. Coefficient indices
0 through 4 in Lean correspond to a₁ through a₅ in that order.

The time derivative is weak with values in spatial L² and is tested
against smooth scalar functions compactly supported in (0,T). The PDE
holds as an equality almost everywhere in space for almost every time
in [0,T]; the time endpoints have measure zero. No initial or boundary
conditions or coefficient sign conditions are assumed. The conclusion
requires a continuous H¹-valued representative whose order-zero class
agrees with the weak time derivative for almost every time in (0,T).
-/

namespace OMA.S_mo_437108

open MeasureTheory Set

noncomputable def spaceMeasure (Ω : TopologicalSpace.Opens ℝ) : Measure ℝ :=
  volume.restrict (Ω : Set ℝ)

noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

def HasWeakDerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D : TopologicalSpace.Opens ℝ) (f g : ℝ → E) : Prop :=
  LocallyIntegrableOn f (D : Set ℝ) volume ∧
  LocallyIntegrableOn g (D : Set ℝ) volume ∧
  ∀ φ : TestFunction D ℝ ⊤,
    (∫ x in (D : Set ℝ), deriv φ.toFun x • f x ∂volume) =
      -(∫ x in (D : Set ℝ), φ.toFun x • g x ∂volume)

def IsSobolevTuple (Ω : TopologicalSpace.Opens ℝ) (k : ℕ)
    (f : Fin (k + 1) → Lp ℝ 2 (spaceMeasure Ω)) : Prop :=
  ∀ j : Fin k, HasWeakDerivOn (E := ℝ) Ω
    (fun x => (f j.castSucc) x) (fun x => (f j.succ) x)

def ContinuousSobolevOn {Ω : TopologicalSpace.Opens ℝ} {k : ℕ}
    (f : ℝ → Fin (k + 1) → Lp ℝ 2 (spaceMeasure Ω)) (s : Set ℝ) : Prop :=
  ContinuousOn f s ∧ ∀ t ∈ s, IsSobolevTuple Ω k (f t)

theorem main : ∀
    (Ω : TopologicalSpace.Opens ℝ)
    (hΩ : IsConnected (Ω : Set ℝ))
    (hbounded : Bornology.IsBounded (Ω : Set ℝ))
    (T : ℝ) (hT : 0 < T)
    (u : ℝ → Fin 3 → Lp ℝ 2 (spaceMeasure Ω))
    (a : Fin 5 → ℝ → Fin 2 → Lp ℝ 2 (spaceMeasure Ω))
    (v : ℝ → Lp ℝ 2 (spaceMeasure Ω))
    (hu : ContinuousSobolevOn (Ω := Ω) (k := 2) u (Ioo 0 T))
    (hu3 : ∃ U : ℝ → Fin 4 → Lp ℝ 2 (spaceMeasure Ω),
      MemLp U 2 (timeMeasure T) ∧
        (∀ᵐ t ∂(timeMeasure T), IsSobolevTuple Ω 3 (U t) ∧
          ∀ j : Fin 3, U t j.castSucc = u t j))
    (ha : ∀ i : Fin 5, ContinuousSobolevOn (Ω := Ω) (k := 1) (a i) (Ioo 0 T))
    (hv : HasWeakDerivOn
      (⟨Ioo 0 T, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) (fun t => u t 0) v)
    (hPDE : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ᵐ x ∂(spaceMeasure Ω),
      (v t) x = (a 0 t 0) x * (u t 2) x + (a 1 t 0) x * (u t 1) x +
        (a 2 t 0) x * (u t 0) x + (a 3 t 0) x * ((u t 0) x) ^ 2 + (a 4 t 0) x),
    ∃ w : ℝ → Fin 2 → Lp ℝ 2 (spaceMeasure Ω),
      ContinuousSobolevOn (Ω := Ω) (k := 1) w (Ioo 0 T) ∧
        (∀ᵐ t ∂(timeMeasure T), w t 0 = v t) := by
  sorry

end OMA.S_mo_437108
