import OMAStatements.S_mo_211000
import Mathlib
open OMA.S_mo_211000
namespace OMAAux_S_mo_211000

theorem main_aux :
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ ↔ ∀ χ : G →* ℂˣ, χ = 1  := by
  intro G _ _
  constructor
  · intro h χ
    ext g
    have : g ∈ χ.ker := Abelianization.commutator_subset_ker χ (h ▸ Subgroup.mem_top g)
    rw [MonoidHom.mem_ker] at this
    rw [this, MonoidHom.one_apply]
  · intro h
    rw [eq_top_iff]
    intro g _
    by_contra hg
    have hg' : (Abelianization.of g) ≠ 1 := by
      intro e
      exact hg ((QuotientGroup.eq_one_iff g).mp e)
    have : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ hg'
    have h1 := h (φ.comp Abelianization.of)
    exact hφ (DFunLike.congr_fun h1 g)
end OMAAux_S_mo_211000

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by exact @OMAAux_S_mo_211000.main_aux
