import OMAStatements.S_mo_159481
import Mathlib

/-!
Proof of mo-159481. The Schröder–Bernstein theorem: Function.Embedding.schroeder_bernstein.
-/

open OMA.S_mo_159481

theorem OMA.solution : type_of% @OMA.S_mo_159481.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
