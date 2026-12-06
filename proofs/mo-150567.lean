import OMAStatements.S_mo_150567
import Mathlib
open OMA.S_mo_150567

theorem OMA.solution : type_of% @OMA.S_mo_150567.main := by
  classical
  have key {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (v : V) (hv : Weierstrass G v) : Weierstrass H (e v) := by
    intro w
    obtain ⟨f, hf⟩ := hv (e.symm w)
    refine ⟨f ∘ e.symm, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective x
    convert hf a using 2
    · simp only [pointDiv, genus, ← e.toEquiv.sum_comp, Fintype.card_congr e.toEquiv, e.eq_symm_apply]
      simp [e.map_adj_iff]
    · simp only [lap, ← e.toEquiv.sum_comp]
      simp [e.map_adj_iff]
  intro V W _ _ G H _ _ e v
  exact ⟨key G H e v, fun h => by simpa using key H G e.symm (e v) h⟩
