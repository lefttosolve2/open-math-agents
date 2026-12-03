import OMAStatements.S_mo_487112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487112.main := by
  intro p hp hp2 hmod
  apply Nat.sInf_le
  refine ⟨by omega, ?_⟩
  have h2x : 2 * ((p - 1) / 2) = p - 1 := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    omega
  rw [h2x]
  haveI : Fact p.Prime := ⟨hp⟩
  have hw : ((p - 1).factorial : ℤ) ≡ (-1 : ℤ) [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact ZMod.wilsons_lemma p
  exact hmod.trans hw.symm
