import OMAStatements.S_mo_480102
import Mathlib

open Finset

namespace OMA.P480102

lemma approx_eq {k N M : ℕ} (X : ℝ) (label : Fin N → Fin M) (upper : Fin M → ℝ)
    (w : Fin k → Fin N → ℝ) :
    (∑ b : Fin k → Fin M,
      if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0) =
    ∑ a : Fin k → Fin N,
      if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 := by
  have h1 : ∀ b : Fin k → Fin M, (∏ i, ∑ a : Fin N, if label a = b i then w i a else 0) =
      ∑ a : Fin k → Fin N, if (fun i => label (a i)) = b then ∏ i, w i (a i) else 0 := by
    intro b
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_ite_zero]
    simp only [mem_univ, true_implies, funext_iff]
  simp only [h1]
  rw [show (∑ b : Fin k → Fin M, if (∏ i, upper (b i)) ≤ X then
      ∑ a : Fin k → Fin N, (if (fun i => label (a i)) = b then ∏ i, w i (a i) else 0) else 0) =
      ∑ b : Fin k → Fin M, ∑ a : Fin k → Fin N,
        (if (fun i => label (a i)) = b then
          (if (∏ i, upper (b i)) ≤ X then ∏ i, w i (a i) else 0) else 0) by
    refine sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · refine sum_congr rfl fun a _ => ?_
      split_ifs <;> rfl
    · symm
      refine sum_eq_zero fun a _ => ?_
      split_ifs <;> rfl]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  simp

end OMA.P480102

open OMA.P480102 in
theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w hc hup
  simp only
  rw [approx_eq, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have hpos : ∀ i, (0 : ℝ) < ((a i).val + 1 : ℝ) := fun i => by positivity
  have hxU : (∏ i, ((a i).val + 1 : ℝ)) ≤ ∏ i, upper (label (a i)) :=
    prod_le_prod (fun i _ => (hpos i).le) (fun i _ => (hup (a i)).1)
  have hUc : (∏ i, upper (label (a i))) ≤ c ^ k * ∏ i, ((a i).val + 1 : ℝ) := by
    have : c ^ k * ∏ i, ((a i).val + 1 : ℝ) = ∏ i, (c * ((a i).val + 1 : ℝ)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [this]
    exact prod_le_prod (fun i _ => le_trans (hpos i).le (hup (a i)).1) (fun i _ => (hup (a i)).2)
  by_cases h1 : (∏ i, ((a i).val + 1 : ℝ)) ≤ X
  · by_cases h2 : (∏ i, upper (label (a i))) ≤ X
    · rw [if_pos h1, if_pos h2, sub_self, abs_zero]
      split_ifs <;> simp
    · rw [if_pos h1, if_neg h2, sub_zero, if_pos ⟨by linarith, h1⟩]
  · have h2 : ¬ (∏ i, upper (label (a i))) ≤ X := fun h => h1 (hxU.trans h)
    rw [if_neg h1, if_neg h2, sub_zero, abs_zero]
    split_ifs <;> simp
