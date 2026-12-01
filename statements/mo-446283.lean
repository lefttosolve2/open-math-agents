import Mathlib

/-!
# Mean number of subtractions in the Euclidean algorithm

Source: https://mathoverflow.net/questions/446283
Credit: @mcnutt1414

Peter Higgins asks about the mean subtractive Euclidean cost for uniformly
chosen ordered pairs of coprime positive integers with a fixed sum. The
question's comments suggest order of growth `(log n)^2`.

The count includes the last subtraction, which makes one entry zero.
Stopping when both entries are equal subtracts one from each cost and
gives the same proposed order of growth.
-/

namespace OMA.S_mo_446283

open Filter
open scoped Asymptotics

def subtractions (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0
  else if a ≤ b then 1 + subtractions a (b - a)
  else 1 + subtractions (a - b) b
termination_by a + b
decreasing_by all_goals omega

def coprimeSplits (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter (fun a => a.Coprime (n - a))

noncomputable def meanSubtractions (n : ℕ) : ℝ :=
  ((∑ a ∈ coprimeSplits n, subtractions a (n - a)) : ℝ) / (coprimeSplits n).card

theorem main : meanSubtractions =Θ[atTop] (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) := by
  sorry

end OMA.S_mo_446283
