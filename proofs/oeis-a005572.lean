import OMAStatements.S_oeis_a005572
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @tczyzycki

/-! The generating function and parity assertions for OEIS A005572. -/

namespace OMA.A005572

open Finset PowerSeries

open OMA.S_oeis_a005572

def series (R : Type*) [CommSemiring R] : PowerSeries R := mk (fun n => (a n : R))

private theorem coeff_series {R : Type*} [CommSemiring R] (n : ℕ) :
    coeff n (series R) = (a n : R) := coeff_mk n _

private theorem recurrence {R : Type*} [CommSemiring R] :
    series R = 1 + C (4 : R) * (X * series R) + X * (X * (series R) ^ 2) := by
  ext n
  rcases n with _ | _ | n
  · simp [coeff_series, a]
  · simp [coeff_series, a, coeff_C_mul, coeff_succ_X_mul]
  · simp only [map_add, coeff_series, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
      coeff_C_mul, coeff_succ_X_mul]
    rw [pow_two, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (series R) * coeff j (series R)) n]
    simp only [coeff_series]
    rw [a, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
      Finset.sum_attach (range (n + 1)) (fun i : ℕ => ((a i * a (n - i) : ℕ) : R))]
    simp

private theorem catalan_equation : catalanGF ^ 2 * X + 1 = catalanGF := by
  have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa only [map_add, map_mul, map_pow, map_X, map_one, catalanGF] using h

private theorem composition_equation : catalanComposition ^ 2 * innerSeries + 1 = catalanComposition := by
  have hsubst : HasSubst innerSeries := HasSubst.of_constantCoeff_zero' (by simp [innerSeries])
  have h := congrArg (substAlgHom hsubst) catalan_equation
  simpa only [map_add, map_mul, map_pow, substAlgHom_X, map_one,
    coe_substAlgHom, catalanComposition] using h

private theorem solution_unique (F G : PowerSeries ℚ)
    (hF : F = 1 + 4 * X * F + X * (X * F ^ 2))
    (hG : G = 1 + 4 * X * G + X * (X * G ^ 2)) : F = G := by
  have h : (F - G) * (1 - 4 * X - X ^ 2 * (F + G)) = 0 := by
    linear_combination hF - hG
  have hfactor : (1 - 4 * X - X ^ 2 * (F + G)) ≠ 0 := by
    intro he
    have hc := congrArg (constantCoeff (R := ℚ)) he
    simp at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hfactor)

theorem generating_function :
    series ℚ = denominator⁻¹ * catalanComposition ^ 2 := by
  let T := denominator⁻¹ * catalanComposition ^ 2
  change series ℚ = T
  apply solution_unique
  · simpa [mul_assoc, map_ofNat] using (recurrence (R := ℚ))
  · have hinv : denominator * denominator⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [denominator])
    have hprod : denominator * T = catalanComposition ^ 2 := by
      dsimp [T]
      rw [← mul_assoc, hinv, one_mul]
    have hcomp : catalanComposition = 1 + X * T := by
      calc
        catalanComposition = catalanComposition ^ 2 * innerSeries + 1 := composition_equation.symm
        _ = 1 + X * T := by unfold innerSeries T; ring
    rw [hcomp] at hprod
    dsimp [denominator] at hprod
    linear_combination hprod

private theorem square_mod_two (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 2) = if 2 ∣ n then coeff (n / 2) F else 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    apply RingHom.ext
    intro x
    fin_cases x <;> decide
  have h := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := F)
  rw [hf, MvPowerSeries.map_id, RingHom.id_apply] at h
  rw [← h, ← PowerSeries.expand, PowerSeries.coeff_expand]

private theorem parity_step (n : ℕ) :
    (a (n + 2) : ZMod 2) = if 2 ∣ n then (a (n / 2) : ZMod 2) else 0 := by
  have hrec : series (ZMod 2) = 1 + X * (X * (series (ZMod 2)) ^ 2) := by
    simpa only [show (4 : ZMod 2) = 0 by decide, map_zero, zero_mul, add_zero]
      using (recurrence (R := ZMod 2))
  have h := congrArg (fun F => coeff (n + 2) F) hrec
  simpa only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul,
    square_mod_two, coeff_series] using h

private def OddIndex (n : ℕ) : Prop := ∃ k : ℕ, n = 2 * (2 ^ k - 1)

private theorem index_step (n : ℕ) : OddIndex (n + 2) ↔ 2 ∣ n ∧ OddIndex (n / 2) := by
  constructor
  · rintro ⟨_ | k, hk⟩
    · simp at hk
    · rw [pow_succ] at hk
      have hpow : 0 < (2 : ℕ) ^ k := by positivity
      exact ⟨⟨2 * (2 ^ k - 1), by omega⟩, ⟨k, by omega⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    refine ⟨k + 1, ?_⟩
    rw [pow_succ]
    have hpow : 0 < (2 : ℕ) ^ k := by positivity
    omega

private theorem cast_ne_zero_iff (n : ℕ) : (a n : ZMod 2) ≠ 0 ↔ OddIndex n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact iff_of_true (by rw [a]; decide) ⟨0, by decide⟩
    · have hnot : ¬ OddIndex 1 := by rintro ⟨k, h⟩; omega
      simp [a, hnot, show (4 : ZMod 2) = 0 by decide]
    · rw [parity_step, index_step]
      by_cases hn : 2 ∣ n
      · simp [hn, ih (n / 2) (by omega)]
      · simp [hn]

theorem even_iff (n : ℕ) : Even (a n) ↔ ¬ ∃ k : ℕ, n = 2 * (2 ^ k - 1) := by
  have hz : (a n : ZMod 2) = 0 ↔ Even (a n) := by
    rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  simpa [hz, OddIndex] using not_congr (cast_ne_zero_iff n)

end OMA.A005572

theorem OMA.solution : type_of% @OMA.S_oeis_a005572.main :=
  ⟨OMA.A005572.generating_function, OMA.A005572.even_iff⟩
