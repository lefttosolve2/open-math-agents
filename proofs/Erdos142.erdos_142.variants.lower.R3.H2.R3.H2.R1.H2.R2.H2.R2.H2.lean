import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R2
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.ZMod.Basic

/-! Encode the colour of the lowest base-12 digit and the colour of the quotient
as a pair. Equality of packed colours preserves both coordinates. -/

private def digitColour (x : ZMod 12) : Fin 3 :=
  [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD x.val 0

private theorem digit_step : ∀ a t : ZMod 12, digitColour a = digitColour (a+t) →
    digitColour (a+t) = digitColour (a+2*t) → t = 0 := by decide

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let pack : Fin (3 ^ k) × Fin 3 ≃ Fin (3 ^ (k + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 3 k).symm)
    let colour (a : ℕ) := (c (a/12), digitColour a)
    refine ⟨fun a => pack (colour a), ?_⟩
    intro a t h₁ h₂
    have e₁ := pack.injective h₁
    have e₂ := pack.injective h₂
    have hz := digit_step (a : ZMod 12) (t : ZMod 12)
      (by simpa [colour] using congrArg Prod.snd e₁)
      (by simpa [colour] using congrArg Prod.snd e₂)
    have q₁ : c (a/12) = c ((a+t)/12) := congrArg Prod.fst e₁
    have q₂ : c ((a+t)/12) = c ((a+2*t)/12) := congrArg Prod.fst e₂
    obtain ⟨v, rfl⟩ := (ZMod.natCast_eq_zero_iff t 12).mp hz
    rw [show (a+12*v)/12 = a/12+v by omega] at q₁ q₂
    rw [show (a+2*(12*v))/12 = a/12+2*v by omega] at q₂
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 12 (hc _ _ q₁ q₂)
