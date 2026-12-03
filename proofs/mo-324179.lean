import OMAStatements.S_mo_324179
import Mathlib

open OMA.S_mo_324179

theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ _ _ f hf hsection d hdim
  rcases hsection with ⟨s, hs, hright⟩
  intro ι _ U hopen hcover
  obtain ⟨k, V, hvopen, hvcover, hvrefine, hvmult⟩ :=
    hdim (fun i => f ⁻¹' U i) (fun i => (hopen i).preimage hf)
      (fun x => hcover (f x))
  refine ⟨k, (fun j => s ⁻¹' V j), ?_, ?_, ?_, ?_⟩
  · exact fun j => (hvopen j).preimage hs
  · exact fun y => hvcover (s y)
  · intro j
    obtain ⟨i, hi⟩ := hvrefine j
    refine ⟨i, ?_⟩
    intro y hy
    have h : f (s y) ∈ U i := hi hy
    simpa only [hright y] using h
  · intro y
    exact hvmult (s y)
