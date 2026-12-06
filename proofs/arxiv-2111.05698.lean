import OMAStatements.S_arxiv_2111_05698
import Mathlib

-- Problem: Mutually unbiased bases: polynomial optimization and symmetry
-- Upstream: formal-conjectures statements/arxiv-2111.05698.lean:0 (declaration OMA.S_arxiv_2111_05698.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    rw [← hσ i, ← hσ j]
    exact σ.injective.eq_iff.symm
  · intro H
    classical
    let g : Set.range u → Fin k := fun x => v x.2.choose
    have hg : ∀ i (hx : u i ∈ Set.range u), g ⟨u i, hx⟩ = v i := by
      intro i hx
      exact (H _ _).mp hx.choose_spec
    have ginj : Function.Injective g := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      have hv : v hx.choose = v hy.choose := hxy
      have hx' : u hx.choose = x := hx.choose_spec
      have hy' : u hy.choose = y := hy.choose_spec
      show x = y
      rw [← hx', ← hy']
      exact (H _ _).mpr hv
    let e := (⟨g, ginj⟩ : Set.range u ↪ Fin k).toEquivRange
    refine ⟨e.extendSubtype, fun i => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e (u i) ⟨i, rfl⟩]
    exact hg i ⟨i, rfl⟩

