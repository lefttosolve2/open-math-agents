import Mathlib

/-!
For the fixed-parameter question at https://mathoverflow.net/questions/163302.
The term with k = 0 is included. S sends z to −1/z, and the nome at either
argument is exp(2πiz). The Lambert series is only used inside its disk of
absolute convergence. The finite factors make the formulas valid at zeros.
-/

namespace OMA.S_mo_163302

open Complex

noncomputable def poch (a q : ℂ) : ℂ := ∏' k : ℕ, (1 - a*q^k)

noncomputable def initial (a q : ℂ) (N : ℕ) :=
  ∏ k ∈ Finset.range N, (1 - a*q^k)

noncomputable def lambert (a q : ℂ) : ℂ :=
  ∑' m : ℕ, a^(m+1) / (m+1) * (1-q^(m+1))⁻¹

noncomputable def nome (z : UpperHalfPlane) : ℂ := Function.Periodic.qParam 1 z

/-- A fixed-parameter comparison valid for every a and all sufficiently large
cutoffs. Finite prefixes retain vanishing factors at exceptional parameters. -/
theorem main : ∀ (a : ℂ) (z : UpperHalfPlane),
    let q := nome z
    let Q := nome (ModularGroup.S • z)
    (∀ᶠ N : ℕ in Filter.atTop, ‖a*q^N‖ < 1 ∧ ‖a*Q^N‖ < 1) ∧
    ∀ N : ℕ, ‖a*q^N‖ < 1 → ‖a*Q^N‖ < 1 →
      (poch a Q = initial a Q N * poch (a*q^N) q *
        exp (lambert (a*q^N) q - lambert (a*Q^N) Q)) ∧
      poch a Q * initial a q N =
        poch a q * initial a Q N *
          exp (lambert (a*q^N) q - lambert (a*Q^N) Q) := by
  sorry

end OMA.S_mo_163302
