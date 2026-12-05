import OMAStatements.S_mo_450223
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.PGroup

/-!
Proof of `OMA.S_mo_450223.main`:
If `Fintype.card F % 3 = 1`, then `3 ∣ Fintype.card Fˣ`. By Cauchy's theorem
(`exists_prime_orderOf_dvd_card`), `Fˣ` contains an element `ζ` of order `3`.
Then `ζ ≠ 1` and `ζ³ = 1`, so `ζ² + ζ + 1 = 0` in `F`, giving
`(12 * (2 * ζ + 1))² = 144 * (4 * (ζ² + ζ + 1) - 3) = -432`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hcard
  classical
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have h3 : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 h3
  have hpow : (ζ : F) ^ 3 = 1 := by
    have h1 : ζ ^ 3 = 1 := by simpa [hζ] using pow_orderOf_eq_one ζ
    simpa using congrArg Units.val h1
  have hne : (ζ : F) ≠ 1 := by
    intro h
    have h1 : ζ = 1 := Units.ext h
    rw [h1, orderOf_one] at hζ
    omega
  have hcyc : (ζ : F) ^ 2 + (ζ : F) + 1 = 0 := by
    have hmul : ((ζ : F) - 1) * ((ζ : F) ^ 2 + (ζ : F) + 1) = 0 := by
      calc
        ((ζ : F) - 1) * ((ζ : F) ^ 2 + (ζ : F) + 1) = (ζ : F) ^ 3 - 1 := by ring
        _ = 0 := by rw [hpow, sub_self]
    rcases mul_eq_zero.mp hmul with hsub | h0
    · exact absurd (sub_eq_zero.mp hsub) hne
    · exact h0
  refine ⟨12 * (2 * (ζ : F) + 1), ?_⟩
  have hdiff : 12 * (2 * (ζ : F) + 1) * (12 * (2 * (ζ : F) + 1)) - (-432 : F) =
      576 * ((ζ : F) ^ 2 + (ζ : F) + 1) := by ring
  rw [hcyc, mul_zero, sub_eq_zero] at hdiff
  exact hdiff.symm
