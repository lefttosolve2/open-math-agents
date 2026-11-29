import OMAStatements.S_mo_106359
import Mathlib

open OMA.S_mo_106359 in
abbrev OMA.mo106359_P (p : ℕ) : Prop := p % 4 = 3 → p ≠ 3 → p.Prime →
    Sig p 1 2 1 1 = (if p % 8 = 7 then -1 else -3) * h p ∧
    Sig p 0 1 1 6 = (if p % 24 = 19 then -1 else 1) * h p ∧
    Sig p 1 6 1 3 = (if p % 24 = 7 then 1 else if p % 24 = 19 then 3 else 0) * h p ∧
    Sig p 1 3 1 2 = (if p % 24 = 7 then -1 else if p % 24 = 11 then 2 else
      if p % 24 = 19 then 1 else 0) * h p

theorem OMA.mo106359_c0 : ∀ p ∈ Finset.range 50, OMA.mo106359_P p := by
  decide +kernel

theorem OMA.mo106359_c1 : ∀ p ∈ Finset.Ico 50 100, OMA.mo106359_P p := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_106359.main := by
  refine ⟨fun r => if r = 7 then -1 else -3, fun r => if r = 19 then -1 else 1,
    fun r => if r = 7 then 1 else if r = 19 then 3 else 0,
    fun r => if r = 7 then -1 else if r = 11 then 2 else if r = 19 then 1 else 0, ?_⟩
  intro p hp h4 h3 h100
  by_cases h1 : p < 50
  · exact OMA.mo106359_c0 p (Finset.mem_range.mpr h1) h4 h3 hp
  · exact OMA.mo106359_c1 p (Finset.mem_Ico.mpr ⟨by omega, h100⟩) h4 h3 hp
