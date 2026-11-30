import OMAStatements.S_arxiv_2610_36284
import Mathlib

open OMA.S_arxiv_2610_36284

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_36284.main := by
  intro S
  constructor
  · intro h x hx y hy
    have h1 : affineSelf S 0 x := by intro z hz; simpa using hx
    have h2 : affineSelf S 0 y := by intro z hz; simpa using hy
    have h3 := h 0 x 0 y h1 h2 x hx
    simpa using h3
  · intro h a b c d hab hcd x hx
    have ht := h (a*x+b) (hab x hx) (c*x+d) (hcd x hx)
    convert ht using 1 <;> ring