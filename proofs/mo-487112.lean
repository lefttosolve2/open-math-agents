import OMAStatements.S_mo_487112
import Mathlib.NumberTheory.Wilson

-- Problem: smallest positive solution of x! ≡ (2x)! (mod p) (MathOverflow 487112)
-- Upstream: formal-conjectures statements/mo-487112.lean (declaration OMA.S_mo_487112.main)
-- Credit: @yhay81
-- x = (p-1)/2 works: 2x = p - 1 and (p-1)! ≡ -1 (mod p) by Wilson's theorem.

theorem OMA.solution : type_of% @OMA.S_mo_487112.main := by
  intro p hp h2 hx
  apply Nat.sInf_le
  have hodd : p % 2 = 1 := by
    by_contra hc
    have h0 : p % 2 = 0 := by omega
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h2x : 2 * ((p - 1) / 2) = p - 1 := by omega
  refine ⟨by omega, ?_⟩
  rw [h2x]
  have := Fact.mk hp
  have hw : (((p - 1).factorial : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by
    push_cast
    exact ZMod.wilsons_lemma (p := p)
  have hw' := (ZMod.intCast_eq_intCast_iff _ _ p).1 hw
  exact hx.trans hw'.symm
