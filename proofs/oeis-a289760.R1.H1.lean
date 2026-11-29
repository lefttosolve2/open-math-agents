import OMAReductions.R_oeis_a289760_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-! The residue 5 is missing from the four-term sums: each sixth power lifts to −1, 0 or 1. -/

private theorem sixthPowerLift (x : ZMod 13) :
    ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ (k : ZMod 13) = x ^ 6 := by
  by_cases hzero : x = 0
  · subst x
    exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hpow : (x ^ 6) ^ 2 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hzero
  rcases sq_eq_one_iff.mp hpow with hpos | hneg
  · exact ⟨1, by norm_num, le_rfl, by simpa using hpos.symm⟩
  · exact ⟨-1, le_rfl, by norm_num, by simpa using hneg.symm⟩

theorem OMA.solution : OMA.R_oeis_a289760_R1.H1 := by
  change Nat.Prime 13 ∧ OMA.S_oeis_a289760.HasMissingResidue 13
  refine ⟨by decide, 5, ?_⟩
  rintro ⟨a, b, c, d, hs⟩
  obtain ⟨ia, ha₁, ha₂, ha⟩ := sixthPowerLift a
  obtain ⟨ib, hb₁, hb₂, hb⟩ := sixthPowerLift b
  obtain ⟨ic, hc₁, hc₂, hc⟩ := sixthPowerLift c
  obtain ⟨id, hd₁, hd₂, hd⟩ := sixthPowerLift d
  have hcast : ((ia + ib + ic + id - 5 : ℤ) : ZMod 13) = 0 := by
    push_cast
    rw [ha, hb, hc, hd, hs, sub_self]
  have hdiv : (13 : ℤ) ∣ ia + ib + ic + id - 5 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  omega
