import OMAStatements.S_mo_342800
import Mathlib

open Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  classical
  rintro ⟨M, t, hc, ι, h⟩
  letI : TopologicalSpace M := t
  letI : SecondCountableTopology M := hc
  have hs (r : ℝ) : ∃ U : Set M, IsOpen U ∧ ι r ∈ U ∧ ∀ s, ι s ∈ U → s = r := by
    obtain ⟨f, hf, he⟩ := h (fun s => if s = r then true else false)
    letI : TopologicalSpace Bool := ⊥
    letI : DiscreteTopology Bool := ⟨rfl⟩
    refine ⟨f ⁻¹' {true}, hf.isOpen_preimage _ (isOpen_discrete _), ?_, ?_⟩
    · change f (ι r) = true
      have hr := congrFun he r
      simpa [Function.comp_def] using hr
    · intro s hmem
      change f (ι s) = true at hmem
      have hr := congrFun he s
      by_contra hn
      simp [hn, hmem] at hr
  have hb (r : ℝ) : ∃ U : countableBasis M, ι r ∈ U.1 ∧ ∀ s, ι s ∈ U.1 → s = r := by
    obtain ⟨U, ho, hr, hh⟩ := hs r
    obtain ⟨V, hV, hrV, hVU⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open hr ho
    exact ⟨⟨V, hV⟩, hrV, fun s hs => hh s (hVU hs)⟩
  choose V hr hv using hb
  have hi : Function.Injective V := by
    intro r s e
    exact hv s r (e ▸ hr r)
  letI : Countable (countableBasis M) := countable_countableBasis M
  exact not_countable (Function.Injective.countable hi)
