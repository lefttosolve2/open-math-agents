import Mathlib

/-!
# The puncture loop in the profinite surface group

MathOverflow 285933, https://mathoverflow.net/questions/285933.
In Donu Arapura's answer, the fundamental group of the once-punctured
genus g surface is free on g pairs of generators. The puncture loop is the
ordered product of their commutators. We prove the profinite nontriviality
of this word, the group-theoretic conclusion of the answer.
-/

namespace OMA.S_mo_285933

def handleWord (g : ℕ) (i : Fin g) : FreeGroup (Fin g × Bool) :=
  let a := FreeGroup.of (i, false)
  let b := FreeGroup.of (i, true)
  a * b * a⁻¹ * b⁻¹

def punctureWord (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn (handleWord g)).prod

theorem main : ∀ g : ℕ, 0 < g →
    ProfiniteGrp.ProfiniteCompletion.etaFn
      (GrpCat.of (FreeGroup (Fin g × Bool))) (punctureWord g) ≠ 1 := by
  sorry

end OMA.S_mo_285933
