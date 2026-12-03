import OMAStatements.S_mo_371104
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F _
  have gen : ∀ (f : WeakSpace ℝ X → EReal),
      IsGreatest {h : WeakSpace ℝ X → EReal | LowerSemicontinuous h ∧ h ≤ f}
        (fun x => sSup {a : EReal | x ∉ closure {y | f y ≤ a}}) := by
    intro f
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x c hc
      obtain ⟨a, ha, hca⟩ := lt_sSup_iff.mp hc
      have hopen : IsOpen (closure {y | f y ≤ a})ᶜ := isClosed_closure.isOpen_compl
      filter_upwards [hopen.mem_nhds ha] with z hz
      exact lt_of_lt_of_le hca (le_sSup hz)
    · intro x
      show sSup {a : EReal | x ∉ closure {y | f y ≤ a}} ≤ f x
      apply sSup_le
      intro a ha
      by_contra hlt
      rw [not_le] at hlt
      exact ha (subset_closure hlt.le)
    · rintro h ⟨hlsc, hle⟩ x
      show h x ≤ sSup {a : EReal | x ∉ closure {y | f y ≤ a}}
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨a, hga, hah⟩ := exists_between hlt
      have hxa : x ∈ closure {y | f y ≤ a} := by
        by_contra hx
        exact absurd (le_sSup hx) (not_le.mpr hga)
      have hev : {z | a < h z} ∈ nhds x := hlsc x a hah
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hxa _ hev
      exact absurd (lt_of_lt_of_le hy1 (hle y)) (not_lt.mpr hy2)
  intro f g
  exact gen f
