import OMAStatements.S_mo_152578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  classical
  intro V G n c e hn i j
  constructor
  · rintro ⟨u,v,huv,rfl,rfl⟩ he
    exact (show c u ≠ c v from c.map_rel' huv) (e.injective he)
  · intro hij
    by_contra h
    let k := e.symm j
    have hk : k ≠ i := by
      intro he
      exact hij (he ▸ e.apply_symm_apply j)
    let A := {a : Fin n // a ≠ i}
    let f (u : V) : A := if hu : c u = i then ⟨k,hk⟩ else ⟨c u,hu⟩
    have hf {u v : V} (huv : G.Adj u v) : f u ≠ f v := by
      have huv' : c u ≠ c v := c.map_rel' huv
      intro he
      have he' := congrArg Subtype.val he
      by_cases hu : c u = i <;> by_cases hv : c v = i <;> simp [f,hu,hv] at he'
      · exact huv' (hu.trans hv.symm)
      · exact h ⟨u,v,huv,hu, by rw [← he']; exact e.apply_symm_apply j⟩
      · exact h ⟨v,u,huv.symm,hv, by rw [he']; exact e.apply_symm_apply j⟩
      · exact huv' he'
    let d : G.Coloring (Fin (Fintype.card A)) :=
      { toFun := fun u => Fintype.equivFin A (f u)
        map_rel' := fun huv => (Fintype.equivFin A).injective.ne (hf huv) }
    have hle := hn.trans (SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨d⟩)
    have hN : n ≤ Fintype.card A := by exact_mod_cast hle
    have hlt : Fintype.card A < Fintype.card (Fin n) :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective (by
        intro hs
        obtain ⟨a,ha⟩ := hs i
        exact a.property ha)
    simp at hlt
    omega