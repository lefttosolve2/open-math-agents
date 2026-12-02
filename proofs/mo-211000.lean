import OMAStatements.S_mo_211000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    apply MonoidHom.ext
    intro g
    have hm : g ∈ commutator G := h.symm ▸ Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp ((Abelianization.commutator_subset_ker χ) hm)
  · intro h
    apply top_unique
    intro g _
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    by_contra hg
    let a : Additive (Abelianization G) := Additive.ofMul (Abelianization.of g)
    have ha : a ≠ 0 := hg
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr ha
    let χ : G →* ℂ := (show Abelianization G →* ℂ from ψ.toMonoidHom).comp Abelianization.of
    have he := congrArg (fun φ : G →* ℂˣ => ((φ g : ℂˣ) : ℂ)) (h χ.toHomUnits)
    exact hψ he
