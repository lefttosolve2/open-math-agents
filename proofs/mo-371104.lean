import OMAStatements.S_mo_371104
import Mathlib

/-!
# Proof for MathOverflow 371104

Proves `OMA.S_mo_371104.main`: in any topological space (here `WeakSpace ℝ X`), for any
`f : WeakSpace ℝ X → EReal`, the function
`g x = sSup {a : EReal | x ∉ closure {y | f y ≤ a}}` is the greatest lower semicontinuous
function `≤ f`.
-/

namespace OMA.P_mo_371104

private theorem proof_main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (F : X → EReal), LowerSemicontinuous F →
    let f : WeakSpace ℝ X → EReal := fun x => F ((toWeakSpace ℝ X).symm x)
    let g : WeakSpace ℝ X → EReal :=
      fun x => sSup {a : EReal | x ∉ closure {y | f y ≤ a}}
    IsGreatest {h : WeakSpace ℝ X → EReal | LowerSemicontinuous h ∧ h ≤ f} g := by
  intro X _ _ _ F _ f g
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x c hc
    obtain ⟨a, ha_not, hca⟩ := lt_sSup_iff.mp hc
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ha_not] with z hz
    exact hca.trans_le (le_sSup hz)
  · intro x
    refine sSup_le fun a ha => ?_
    by_contra hlt
    exact ha (subset_closure (not_le.mp hlt).le)
  · rintro h ⟨hlsc, hle⟩ x
    by_contra hlt
    have hlt' : g x < h x := not_le.mp hlt
    obtain ⟨a, hga, hah⟩ := exists_between hlt'
    have hxcl : x ∈ closure {y | f y ≤ a} := by
      by_contra hnot
      exact hga.not_ge (le_sSup hnot)
    obtain ⟨y, hy_h, hy_f⟩ := (mem_closure_iff_nhds.mp hxcl) {y | a < h y} (hlsc x a hah)
    exact (not_lt_of_ge ((hle y).trans hy_f)) hy_h

end OMA.P_mo_371104

/-- Proves `OMA.S_mo_371104.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_371104.main :=
  @OMA.P_mo_371104.proof_main
