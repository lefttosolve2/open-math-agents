-- Agent: codex
-- Model: gpt-6.2-astra
-- Author: LocalSymmetry (Gnomon)
-- OEIS A364654, Sudharsan Rajendiran; injectivity conjecture of Don Zagier.
import OMAReductions.R_oeis_a364654_R1

open OMA.S_oeis_a364654

private def possible (z : ZMod 29) : Bool :=
  [0,1,2,5,11,12,13,16,17,18,24,27,28].contains z.val

private theorem residue {n : ℕ} (h : IsTerm n) : possible (n : ZMod 29) := by
  obtain ⟨x,y,h⟩ := h
  have e := congrArg (fun k : ℤ => (k : ZMod 29)) h
  push_cast at e
  have table : ∀ a b : ZMod 29, possible (a^7 + b^7) := by decide
  exact e.symm ▸ table (x : ZMod 29) (y : ZMod 29)

private theorem obstruction {t : ℕ} (h : IsTerm t) (h3 : IsTerm (3*t)) : 29 ∣ t := by
  have disjoint : ∀ z : ZMod 29, possible z → possible (3*z) → z = 0 := by decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  exact disjoint _ (residue h) (by simpa using residue h3)

theorem OMA.solution : OMA.R_oeis_a364654_R1.H1 := by
  rintro s t ht _ hs h hp rfl
  exact (Nat.le_of_dvd hp (obstruction h hs)).not_gt (by omega)
