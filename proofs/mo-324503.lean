import OMAStatements.S_mo_324503
import Mathlib

/-!
# Proof of mo-324503

Verifies the finite rational product identity `SPP n = TSPP n * TSSCPP2 n`
for all `1 ≤ n ≤ 6` by case splitting on `n` and evaluating each finite
rational product via `decide` / `decide +kernel`.
-/

namespace OMA.P_mo_324503

open OMA.S_mo_324503

private lemma check1 : SPP 1 = TSPP 1 * TSSCPP2 1 := by decide +kernel
private lemma check2 : SPP 2 = TSPP 2 * TSSCPP2 2 := by decide +kernel
private lemma check3 : SPP 3 = TSPP 3 * TSSCPP2 3 := by decide +kernel
private lemma check4 : SPP 4 = TSPP 4 * TSSCPP2 4 := by decide +kernel
private lemma check5 : SPP 5 = TSPP 5 * TSSCPP2 5 := by decide +kernel
private lemma check6 : SPP 6 = TSPP 6 * TSSCPP2 6 := by decide +kernel

theorem main_proof : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → SPP n = TSPP n * TSSCPP2 n := by
  intro n hn1 hn6
  interval_cases n
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6

end OMA.P_mo_324503

theorem OMA.solution : type_of% @OMA.S_mo_324503.main := OMA.P_mo_324503.main_proof
