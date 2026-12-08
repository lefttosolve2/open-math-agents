import FormalConjectures.ErdosProblems.«292»

open Finset in
theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.two_mul := by
  rintro n ⟨S, hS, hn, hs⟩ h
  simp at hs
  have h1 : 1 ∉ S := fun c => by
    simpa [hs] using single_lt_sum (f := fun k : ℕ => (1 : ℚ) / k) h.ne' c hn
      (by positivity) (by simp)
  refine ⟨insert 2 (S.image (2 * ·)), by grind, by simp [hn], ?_⟩
  norm_num [sum_image, ← sum_mul, h1, hs]
