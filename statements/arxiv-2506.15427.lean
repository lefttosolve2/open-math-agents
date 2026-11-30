import Mathlib

/-!
# Effect of a constant shift on a Laurent polynomial period

Yang He and Artan Sheshmani, *Geography of Landau-Ginzburg models and threefold
syzygies*, Lemma 2.9.
https://arxiv.org/abs/2506.15427

The exponential period has nth coefficient equal to the constant term of
the nth power of the Laurent polynomial divided by n factorial. Adding
a complex constant a multiplies this period by the formal series exp(at).
-/

namespace OMA.S_arxiv_2506_15427

abbrev Laurent (d : ℕ) := AddMonoidAlgebra ℂ (Fin d → ℤ)

noncomputable def constantTerm (d : ℕ) : Laurent d →ₗ[ℂ] ℂ :=
  (Finsupp.lapply 0).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

noncomputable def period {d : ℕ} (f : Laurent d) : PowerSeries ℂ :=
  PowerSeries.mk fun n => constantTerm d (f ^ n) / (n.factorial : ℂ)

theorem main : ∀ (d : ℕ) (f : Laurent d) (a : ℂ),
    period (f + algebraMap ℂ (Laurent d) a) =
      PowerSeries.rescale a (PowerSeries.exp ℂ) * period f := by
  sorry

end OMA.S_arxiv_2506_15427
