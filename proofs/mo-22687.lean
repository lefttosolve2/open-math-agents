import OMAStatements.S_mo_22687
import Mathlib

namespace OMA.Aux22687

theorem hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((fun y : ℝ => y) x) x := by
  intro x
  have h := (hasDerivAt_pow 2 x).div_const 2
  exact h.congr_deriv (by first | (norm_num; done) | (simp; ring) | ring)

theorem wolfe : OMA.S_mo_22687.StrongWolfe (fun y : ℝ => y ^ 2 / 2) (fun y : ℝ => y)
    (1 / 4) (1 / 2) 1 (-(fun y : ℝ => y) 1) (1 / 2) := by
  unfold OMA.S_mo_22687.StrongWolfe
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [abs_of_pos, abs_of_neg]

end OMA.Aux22687

open OMA.Aux22687 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  have h1 := h (fun y : ℝ => y ^ 2 / 2) (fun y : ℝ => y) hd
    ⟨0, fun x => by positivity⟩ ⟨1, by norm_num, fun x y => by simp⟩
    (1 / 4) (1 / 2) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    wolfe (-1 / 2)
  rcases h1 with h1 | ⟨a₁, -, h2⟩
  · norm_num at h1
  · apply h2
    norm_num
