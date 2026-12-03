import OMAStatements.S_mo_371104

namespace OMA.P_mo_371104
open OMA.S_mo_371104

theorem solution :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (F : X → EReal), LowerSemicontinuous F →
    let f : WeakSpace ℝ X → EReal := fun x => F ((toWeakSpace ℝ X).symm x)
    let g : WeakSpace ℝ X → EReal :=
      fun x => sSup {a : EReal | x ∉ closure {y | f y ≤ a}}
    IsGreatest {h : WeakSpace ℝ X → EReal | LowerSemicontinuous h ∧ h ≤ f} g := by
  intro X _ _ _ F _
  dsimp only
  set f : WeakSpace ℝ X → EReal := fun x => F ((toWeakSpace ℝ X).symm x)
  set g : WeakSpace ℝ X → EReal := fun x => sSup {a : EReal | x ∉ closure {y | f y ≤ a}}
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x b hbg
    obtain ⟨a, ha_not, hba⟩ := lt_sSup_iff.mp hbg
    have hopen : IsOpen (closure {y | f y ≤ a})ᶜ := isClosed_closure.isOpen_compl
    have hmem : (closure {y | f y ≤ a})ᶜ ∈ nhds x := hopen.mem_nhds ha_not
    filter_upwards [hmem] with z hz
    change b < sSup {a : EReal | z ∉ closure {y | f y ≤ a}}
    exact lt_of_lt_of_le hba (le_sSup hz)
  · intro x
    refine sSup_le fun a ha => ?_
    have hnot : x ∉ {y | f y ≤ a} := fun h => ha (subset_closure h)
    exact le_of_lt (not_le.mp hnot)
  · rintro h ⟨hlsc, hle⟩ x
    by_contra hlt
    push Not at hlt
    obtain ⟨a, hga, ha⟩ := exists_between hlt
    have hopen : IsOpen {y | a < h y} := hlsc.isOpen_preimage a
    have hx_mem : x ∈ {y | a < h y} := ha
    have hdisj : Disjoint {y | a < h y} {y | f y ≤ a} := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      exact not_lt_of_ge (le_trans (hle y) hy2) hy1
    have hnot_cl : x ∉ closure {y | f y ≤ a} := by
      intro hxcl
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hxcl {y | a < h y} hopen hx_mem
      exact hdisj.le_bot ⟨hy1, hy2⟩
    have hag : a ≤ sSup {a : EReal | x ∉ closure {y | f y ≤ a}} := le_sSup hnot_cl
    exact not_lt_of_ge hag hga

end OMA.P_mo_371104

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := OMA.P_mo_371104.solution
