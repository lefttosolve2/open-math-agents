import Mathlib

/-!
# One-sided decomposition of an integral operator

Source: https://mathoverflow.net/questions/88611
The inner upper limit is x, as the asker Victor Liu confirmed in the comments.
The support obstruction is also pointed out by fedja and Will Sawin.

We give necessary and sufficient conditions for kernels with continuous rows
on the unit interval. The identity is pointwise in x for all integrable real
inputs. All integrals are Lebesgue integrals. Only the right factor needs to
be fixed in advance, and it can even be chosen independently of G.
-/

namespace OMA.S_mo_88611

open Set MeasureTheory

/-- At a fixed x, the iterated integral exists and equals the given operator
for every integrable input. -/
def FactorsAt (G L R : ℝ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, IntegrableOn f (Ioc 0 1) →
    (∀ u ∈ Ioc x 1, IntegrableOn (fun v => R u v * f v) (Ioc 0 x)) ∧
    IntegrableOn (fun u => L x u * ∫ v in Ioc 0 x, R u v * f v) (Ioc x 1) ∧
    (∫ v in Ioc 0 1, G x v * f v) =
      ∫ u in Ioc x 1, L x u * ∫ v in Ioc 0 x, R u v * f v

/-- No condition is imposed on the factors in the necessary direction beyond
existence of the integrals. In the converse one universal right kernel with
uniformly bounded continuous rows suffices, and the left rows are integrable. -/
theorem main :
    (∀ (G L R : ℝ → ℝ → ℝ) (x : ℝ), x ∈ Icc 0 1 → ContinuousOn (G x) (Icc 0 1) →
      FactorsAt G L R x → ∀ v ∈ Icc 0 1, x < v ∨ x = 1 → G x v = 0) ∧
    (∃ R : ℝ → ℝ → ℝ, (∀ u, Continuous (R u) ∧ ∀ v, |R u v| ≤ 1) ∧
      ∀ G : ℝ → ℝ → ℝ, (∀ x ∈ Icc 0 1, ContinuousOn (G x) (Icc 0 1)) →
        (∀ x ∈ Icc 0 1, ∀ v ∈ Icc 0 1, x < v ∨ x = 1 → G x v = 0) →
        ∃ L : ℝ → ℝ → ℝ, ∀ x ∈ Icc 0 1,
          IntegrableOn (L x) (Ioc x 1) ∧ FactorsAt G L R x) := by
  sorry

end OMA.S_mo_88611
