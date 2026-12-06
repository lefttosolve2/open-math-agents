import OMAReductions.R_Transcendental_transcendental_gamma_one_div_R1
import Mathlib

open Real
open Transcendental

theorem OMA.solution : OMA.R_Transcendental_transcendental_gamma_one_div_R1.H1 := by
  intro h2 n hn
  have key : ∀ x : ℝ, (∀ d H : ℕ, ∀ p : Polynomial ℤ, p ≠ 0 → p.natDegree ≤ d →
      (∀ i, (p.coeff i).natAbs ≤ H) → Polynomial.aeval x p ≠ 0) → Transcendental ℚ x := by
    intro x hx halg
    obtain ⟨q, hq, hqx⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg
    refine hx q.natDegree (q.support.sup fun i => (q.coeff i).natAbs) q hq le_rfl (fun i => ?_) hqx
    by_cases hi : i ∈ q.support
    · exact Finset.le_sup (f := fun i => (q.coeff i).natAbs) hi
    · have h0 : q.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
      simp [h0]
  exact key _ (h2 n hn)
