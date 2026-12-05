import OMAStatements.S_mo_212540
import Mathlib

open Set

private lemma posSup {w : ℝ → ℝ} (hw : Continuous w) {t : ℝ}
    (h : ∃ s ∈ Icc 0 t, 0 < w s) : 0 < sSup (w '' Icc 0 t) := by
  obtain ⟨s, hs, hp⟩ := h
  exact hp.trans_le (le_csSup (isCompact_Icc.image hw).bddAbove ⟨s, hs, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hm
  let A : Set ℝ := {t | 0 < t ∧ c * |w t| < sSup (w '' Icc 0 t)}
  change sInf A = 0
  have near (e : ℝ) (he : 0 < e) : ∃ t ∈ A, t < e := by
    obtain ⟨t, ht, hte, hwt⟩ := hz e he
    refine ⟨t, ⟨ht, ?_⟩, hte⟩
    simpa [hwt] using posSup hw (hm t ht)
  have lb : 0 ∈ lowerBounds A := fun x hx => hx.1.le
  obtain ⟨u, hu, _⟩ := near 1 one_pos
  apply le_antisymm _ (le_csInf ⟨u, hu⟩ lb)
  by_contra! hp
  obtain ⟨t, ht, hlt⟩ := near _ hp
  exact (not_lt_of_ge (csInf_le ⟨0, lb⟩ ht)) hlt
