import OMAReductions.R_oeis_a372707_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic

theorem OMA.solution : OMA.R_oeis_a372707_R1_H1_R1.H2 := by
  intro q p hq _ _ h
  let : Fact q.Prime := ⟨hq⟩
  have h₂ : (2 ^ q : ℕ) ≡ 2 [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.pow_card (2 : ZMod q))
  rw [pow_mul]
  exact (h₂.pow p).trans (h.trans (h₂.symm.add_left p))
