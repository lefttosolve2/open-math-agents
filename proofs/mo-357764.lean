import OMAStatements.S_mo_357764
import Mathlib

open Set
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f hf r
  ext x
  constructor
  · intro hx
    let S : Set ℝ≥0∞ := {s : ℝ≥0∞ | ∃ α : ℝ≥0, s = ↑α ∧ OMA.S_mo_357764.certifies f x α}
    have hsup : r < sSup S := hx
    have hne : S.Nonempty := by
      by_contra hn
      have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
      rw [he, csSup_empty] at hsup
      exact (not_lt_of_ge bot_le) hsup
    have hbdd : BddAbove S := ⟨⊤, fun _ _ => le_top⟩
    obtain ⟨s, hs, hrs⟩ := (lt_csSup_iff hbdd hne).mp hsup
    rcases hs with ⟨α, rfl, hcert⟩
    rcases hcert with ⟨a, b, ha, hab, hb, hxin, C, hH⟩
    refine mem_iUnion.2 ⟨a, ?_⟩
    refine mem_iUnion.2 ⟨b, ?_⟩
    refine mem_iUnion.2 ⟨⟨ha, hab, hb, α, C, hrs, hH⟩, hxin⟩
  · intro hx
    have hx' : ∃ a b : ℝ, ∃ (_ : 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∃ α C : ℝ≥0, r < (α : ℝ≥0∞) ∧ HolderOnWith C α f (Icc a b)), x ∈ Icc a b := by
      simpa only [mem_iUnion] using hx
    rcases hx' with ⟨a, b, ⟨ha, hab, hb, α, C, hrα, hH⟩, hxin⟩
    have hmem : (α : ℝ≥0∞) ∈ {s : ℝ≥0∞ | ∃ α : ℝ≥0, s = ↑α ∧ OMA.S_mo_357764.certifies f x α} := by
      refine ⟨α, rfl, a, b, ha, hab, hb, hxin, C, hH⟩
    exact lt_csSup_of_lt ⟨⊤, fun _ _ => le_top⟩ hmem hrα
