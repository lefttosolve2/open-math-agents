import OMAStatements.S_mo_371104
import Mathlib

namespace OMA.P_mo_371104

open Filter Topology

/-- The lower semicontinuous envelope of `f` on an arbitrary topological space, written with
closures of sublevel sets. -/
theorem envelope {T : Type*} [TopologicalSpace T] (f : T → EReal) :
    IsGreatest {h : T → EReal | LowerSemicontinuous h ∧ h ≤ f}
      (fun x => sSup {a : EReal | x ∉ closure {y | f y ≤ a}}) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- lower semicontinuity
    refine lowerSemicontinuous_iff.mpr fun x => lowerSemicontinuousAt_iff.mpr fun y hy => ?_
    obtain ⟨a, ha, hya⟩ := lt_sSup_iff.mp hy
    have hmem : (closure {y | f y ≤ a})ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds ha
    filter_upwards [hmem] with x' hx'
    have hle : a ≤ sSup {a : EReal | x' ∉ closure {y | f y ≤ a}} := le_sSup hx'
    exact lt_of_lt_of_le hya hle
  · -- below f
    intro x
    refine sSup_le fun a ha => ?_
    refine le_of_not_gt fun hlt => ha (subset_closure ?_)
    exact le_of_lt hlt
  · -- greatest
    rintro h ⟨hlsc, hle⟩ x
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    obtain ⟨a, hba, hah⟩ := exists_between hb
    have hev : ∀ᶠ x' in 𝓝 x, a < h x' :=
      lowerSemicontinuousAt_iff.mp (lowerSemicontinuous_iff.mp hlsc x) a hah
    have hnot : x ∉ closure {y | f y ≤ a} := by
      intro hx
      have hfreq : ∃ᶠ x' in 𝓝 x, x' ∈ {y | f y ≤ a} := mem_closure_iff_frequently.mp hx
      obtain ⟨x', hx'1, hx'2⟩ := (hfreq.and_eventually hev).exists
      have h1 : f x' ≤ a := hx'1
      exact absurd (lt_of_lt_of_le hx'2 (hle x')) (not_lt.mpr h1)
    have hag : a ≤ sSup {a : EReal | x ∉ closure {y | f y ≤ a}} := le_sSup hnot
    exact le_of_lt (lt_of_lt_of_le hba hag)

end OMA.P_mo_371104

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F hF
  intro f g
  exact OMA.P_mo_371104.envelope f
