import OMAStatements.S_arxiv_2109_09215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  intro L _ _ ⟨a, b, c, hne⟩
  by_contra hcon
  push Not at hcon
  have : Nonempty L := ⟨a⟩
  have : Fintype L := Fintype.ofFinite L
  let _ : OrderBot L := Fintype.toOrderBot L
  apply hne
  refine le_antisymm ?_ le_inf_sup
  obtain ⟨s, hs, hirr⟩ := exists_supIrred_decomposition (a ⊓ (b ⊔ c))
  rw [← hs]
  apply Finset.sup_le
  intro p hp
  have hple : p ≤ a ⊓ (b ⊔ c) := by
    rw [← hs]
    exact Finset.le_sup (f := id) hp
  have hpa : p ≤ a := hple.trans inf_le_left
  have hpbc : p ≤ b ⊔ c := hple.trans inf_le_right
  rcases (hcon p (hirr hp)).2 hpbc with h | h
  · exact (le_inf hpa h).trans le_sup_left
  · exact (le_inf hpa h).trans le_sup_right
