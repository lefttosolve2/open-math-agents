import Mathlib

/-!
# Transport of sections and the mixed curvature formula
Source: https://mathoverflow.net/questions/462984
Credit: @treybeathard-jpg

V is the real vector space of sections. No norm on V is used. C consists of
smooth one-parameter families of sections, T of scalar tests (finite jets at
points, including order zero). We state the calculation for general smooth
linear actions on such families. The time parameter may always be smoothly
cut off by an odd function equal to the identity near zero.

X, Y and Z denote covariant derivatives along the two fields and their
bracket respectively. The individual generator hypothesis is the usual
single-curve formula in the question, with sign reversed for pushforward.
The proof file explains the interpretation of the smoothness hypotheses.
-/

namespace OMA.S_mo_462984
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Vel (T : Set (V →ₗ[ℝ] ℝ)) (f : ℝ → V) (v : V) : Prop :=
  ∀ l ∈ T, HasDerivAt (fun t => l (f t)) (l v) 0

def Mixed (T : Set (V →ₗ[ℝ] ℝ)) (f : ℝ → ℝ → V) (v : V) : Prop :=
  ∃ b : ℝ → V, (∀ t, Vel T (f t) (b t)) ∧ Vel T b v

structure Flow (T : Set (V →ₗ[ℝ] ℝ)) (C : Set (ℝ → V))
    (P : ℝ → V →ₗ[ℝ] V) (X : V →ₗ[ℝ] V) : Prop where
  atZero : ∀ u, P 0 u = u
  inverse : ∀ t u, P (-t) (P t u) = u
  timeDeriv : ∀ u, Vel T (fun t => P t u) (-X u)
  fixedTest : ∀ l ∈ T, ∀ t, l.comp (P t) ∈ T
  spaceTest : ∀ l ∈ T, l.comp X ∈ T
  fixedCurve : ∀ f ∈ C, ∀ t, (fun s => P t (f s)) ∈ C
  spaceCurve : ∀ f ∈ C, (fun s => X (f s)) ∈ C
  diagCurve : ∀ f ∈ C, ∀ a : ℝ, (fun s => P (a*s) (f s)) ∈ C
  joint : ∀ f ∈ C, ∀ l ∈ T,
    DifferentiableAt ℝ (fun z : ℝ × ℝ => l (P z.1 (f z.2))) (0,0)
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      (T : Set (V →ₗ[ℝ] ℝ)) (C : Set (ℝ → V)),
      (∀ u : V, (fun _ : ℝ => u) ∈ C) →
      (∀ u v : V, (∀ l ∈ T, l u = l v) → u = v) →
      ∀ (P Q : ℝ → V →ₗ[ℝ] V) (X Y : V →ₗ[ℝ] V),
        Flow T C P X → Flow T C Q Y →
        ∀ u : V, Vel T (fun t => P (-t) u) (X u) ∧
          Mixed T (fun t s => P (-t) (Q (-s) (P t (Q s u)))) (X (Y u) - Y (X u)) ∧
          ∀ (R : ℝ → V →ₗ[ℝ] V) (Z : V →ₗ[ℝ] V), Flow T C R Z →
            Mixed T (fun t s => R (t*s) (P (-t) (Q (-s) (P t (Q s u)))))
              (X (Y u) - Y (X u) - Z u) := by
  sorry
end OMA.S_mo_462984
