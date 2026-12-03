import OMAStatements.S_arxiv_2610_15234
import Mathlib

/-!
A rational number has denominator prime to p exactly when its image in ℚ_[p] has norm at most 1,
i.e. lies in ℤ_[p]. The p-adic integers form a binomial ring, and binomial coefficients commute
with the ring maps ℚ → ℚ_[p] and ℤ_[p] → ℚ_[p]. Hence the image of choose a n is the image of
choose z n for the p-adic integer z equal to a, so it has norm at most 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p _ a n ha
  have key : ∀ x : ℚ, ‖(x : ℚ_[p])‖ ≤ 1 ↔ ¬ p ∣ x.den := fun x =>
    (Padic.norm_rat_le_one_iff_padicValuation_le_one p).trans Rat.padicValuation_le_one_iff
  rw [← key]
  let z : ℤ_[p] := ⟨(a : ℚ_[p]), (key a).mpr ha⟩
  have h1 : ((Ring.choose a n : ℚ) : ℚ_[p]) = Ring.choose ((a : ℚ) : ℚ_[p]) n :=
    Ring.map_choose (Rat.castHom ℚ_[p]) a n
  have h2 : ((Ring.choose z n : ℤ_[p]) : ℚ_[p]) = Ring.choose (z : ℚ_[p]) n :=
    Ring.map_choose PadicInt.Coe.ringHom z n
  have h3 : ((Ring.choose a n : ℚ) : ℚ_[p]) = ((Ring.choose z n : ℤ_[p]) : ℚ_[p]) := by
    rw [h1, h2]
  rw [h3]
  exact PadicInt.norm_le_one _
