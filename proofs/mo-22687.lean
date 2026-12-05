import OMAStatements.S_mo_22687
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) ((fun x : ℝ => 2 * x) x) x := by
    intro x
    simpa using hasDerivAt_pow 2 x
  have hw : OMA.S_mo_22687.StrongWolfe (fun x : ℝ => x ^ 2) (fun x : ℝ => 2 * x) (1 / 4) (1 / 2) 1
      (-((fun x : ℝ => 2 * x) 1)) (3 / 8) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    have e1 : (fun x : ℝ => 2 * x) (1 + 3 / 8 * -((fun x : ℝ => 2 * x) 1)) *
        -((fun x : ℝ => 2 * x) 1) = -1 := by norm_num
    have e2 : (fun x : ℝ => 2 * x) 1 * -((fun x : ℝ => 2 * x) 1) = -4 := by norm_num
    rw [e1, e2, abs_neg, abs_neg, abs_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have key := h (fun x => x ^ 2) (fun x => 2 * x) hd ⟨0, fun x => sq_nonneg x⟩
    ⟨2, by norm_num, fun x y => by rw [← mul_sub, abs_mul]; norm_num⟩
    (1 / 4) (1 / 2) 1 (3 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw (-1 / 4)
  dsimp only at key
  rcases key with h0 | ⟨a₁, _, hne⟩
  · norm_num at h0
  · apply hne
    norm_num
