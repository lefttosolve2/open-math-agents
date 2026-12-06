import OMAStatements.S_mo_22687

namespace OMA.X_mo_22687

lemma hderiv (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
  have h1 := (hasDerivAt_pow 2 x).div_const 2
  have e : ((2:ℕ):ℝ) * x ^ (2 - 1) / 2 = x := by norm_num
  rw [e] at h1
  exact h1

end OMA.X_mo_22687

open OMA.S_mo_22687 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  have key := h (fun x => x ^ 2 / 2) (fun x => x)
    OMA.X_mo_22687.hderiv
    ⟨0, fun x => by positivity⟩
    ⟨1, by norm_num, fun x y => by simp⟩
    (1 / 4) (1 / 2) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      refine ⟨by norm_num, by norm_num, ?_⟩
      norm_num [abs_of_nonneg])
    (-1)
  simp only at key
  rcases key with h0 | ⟨a, ⟨ha, hdec, -⟩, -⟩
  · norm_num at h0
  · nlinarith [sq_nonneg a]
