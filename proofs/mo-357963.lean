import OMAStatements.S_mo_357963
import Mathlib

/-!
# Proof of mo-357963

Proves the five explicit values of `delta` (`6, 4, 1, 12, 17`) and the `mod 4`
congruence for `1 ≤ n ≤ 60` by rewriting `delta n` as a nested `Finset.Ioo`
sum without product allocation (`deltaFast`) and certifying the finite ranges
via `decide +kernel`.
-/

namespace OMA.P_mo_357963

open OMA.S_mo_357963

private def deltaFast (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.Ioo 1 n, ((Finset.Ioo 1 n).filter (fun b => n ∣ a * b)).card

private lemma delta_eq_deltaFast (n : ℕ) : delta n = deltaFast n := by
  simp only [delta, deltaFast, Finset.card_filter, Finset.sum_product]

private lemma val_6 : deltaFast 6 = 4 := by decide +kernel
private lemma val_4 : deltaFast 4 = 1 := by decide +kernel
private lemma val_1 : deltaFast 1 = 0 := by decide +kernel
private lemma val_12 : deltaFast 12 = 17 := by decide +kernel
private lemma val_17 : deltaFast 17 = 0 := by decide +kernel

private lemma mod4_a :
    ∀ n ∈ Finset.Icc 1 35, deltaFast n % 4 = (if 4 ∣ n then 1 else 0) := by
  decide +kernel

private lemma mod4_b :
    ∀ n ∈ Finset.Icc 36 50, deltaFast n % 4 = (if 4 ∣ n then 1 else 0) := by
  decide +kernel

private lemma mod4_c :
    ∀ n ∈ Finset.Icc 51 60, deltaFast n % 4 = (if 4 ∣ n then 1 else 0) := by
  decide +kernel

theorem main_proof : delta 6 = 4 ∧ delta 4 = 1 ∧ delta 1 = 0 ∧ delta 12 = 17 ∧ delta 17 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 60 → delta n % 4 = (if 4 ∣ n then 1 else 0) := by
  simp only [delta_eq_deltaFast]
  refine ⟨val_6, val_4, val_1, val_12, val_17, fun n hn1 hn60 => ?_⟩
  by_cases h35 : n ≤ 35
  · exact mod4_a n (Finset.mem_Icc.mpr ⟨hn1, h35⟩)
  · by_cases h50 : n ≤ 50
    · exact mod4_b n (Finset.mem_Icc.mpr ⟨by omega, h50⟩)
    · exact mod4_c n (Finset.mem_Icc.mpr ⟨by omega, hn60⟩)

end OMA.P_mo_357963

theorem OMA.solution : type_of% @OMA.S_mo_357963.main := OMA.P_mo_357963.main_proof
