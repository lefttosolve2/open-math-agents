import OMAStatements.S_oeis_a275545
import Mathlib

namespace OMA.S_oeis_a275545

theorem level_neg (c : ℚ) (n : ℕ) : level (-c) n = (level c n).image (fun x => -x) := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    simp only [level, ih, step, Finset.image_union, Finset.image_image]
    congr 1 <;> apply Finset.image_congr <;> intro x hx <;> dsimp only [Function.comp_apply] <;> ring


end OMA.S_oeis_a275545

open OMA.S_oeis_a275545

theorem OMA.solution : type_of% @OMA.S_oeis_a275545.main := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [a]
    have h1 : (level (-1) n).card = (level 1 n).card := by
      rw [show (-1 : ℚ) = -(1 : ℚ) by norm_num, level_neg]
      exact Finset.card_image_of_injective _ (by intro x y h; linarith)
    have h2 : (level (-1) (n+1)).card = (level 1 (n+1)).card := by
      rw [show (-1 : ℚ) = -(1 : ℚ) by norm_num, level_neg]
      exact Finset.card_image_of_injective _ (by intro x y h; linarith)
    rw [h1,h2]