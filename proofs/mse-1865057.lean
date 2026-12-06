import OMAStatements.S_mse_1865057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1865057.main := by
  intro A B hA hB hAB
  obtain ⟨y0, hy0⟩ := hB
  obtain ⟨x0, hx0⟩ := hA
  have hbA : BddAbove A := ⟨y0, fun x hx => hAB x hx y0 hy0⟩
  have hbB : BddBelow B := ⟨x0, fun y hy => hAB x0 hx0 y hy⟩
  have hle : sSup A ≤ sInf B :=
    csSup_le ⟨x0, hx0⟩ fun x hx => le_csInf ⟨y0, hy0⟩ fun y hy => hAB x hx y hy
  constructor
  · intro h δ hδ
    obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup ⟨x0, hx0⟩ (show sSup A - δ / 2 < sSup A by linarith)
    obtain ⟨y, hy, hy'⟩ := exists_lt_of_csInf_lt ⟨y0, hy0⟩ (show sInf B < sInf B + δ / 2 by linarith)
    exact ⟨x, hx, y, hy, by linarith⟩
  · intro h
    by_contra hne
    have hlt : sSup A < sInf B := lt_of_le_of_ne hle hne
    obtain ⟨x, hx, y, hy, hxy⟩ := h (sInf B - sSup A) (by linarith)
    have h1 := le_csSup hbA hx
    have h2 := csInf_le hbB hy
    linarith
