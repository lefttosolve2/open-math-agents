import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24
import Mathlib

open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24 in
theorem OMA.solution : type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  generalize Real.sqrt 2 = s at hs2 hs0 ⊢
  have hlo : (1.4142 : ℝ) < s := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have hhi : s < (1.4143 : ℝ) := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  obtain ⟨A, hA⟩ : ∃ A : Fin 18 → Fin 3 → ℤ, A = ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 18 → Fin 3 → ℤ, B = ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1], ![-1, 1, 0], ![-1, 0, 1], ![0, -1, 1], ![-1, -1, 0], ![-1, 0, -1], ![0, -1, -1]] := ⟨_, rfl⟩
  have hD1 : ∀ i : Fin 18, A i 0 * B i 0 + A i 1 * B i 1 + A i 2 * B i 2 = 0 ∧
      2 * (A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2) + (B i 0 ^ 2 + B i 1 ^ 2 + B i 2 ^ 2) = 2 := by
    subst hA hB
    decide +kernel
  have hD2 : ∀ i j : Fin 18, i ≠ j →
      (0 ≤ ((A i 0 - A j 0) * (B i 0 - B j 0) + (A i 1 - A j 1) * (B i 1 - B j 1) + (A i 2 - A j 2) * (B i 2 - B j 2)) + 1 ∧ 0 ≤ 10000 * (2 * ((A i 0 - A j 0) ^ 2 + (A i 1 - A j 1) ^ 2 + (A i 2 - A j 2) ^ 2) + ((B i 0 - B j 0) ^ 2 + (B i 1 - B j 1) ^ 2 + (B i 2 - B j 2) ^ 2) - 4) + 28284 * (((A i 0 - A j 0) * (B i 0 - B j 0) + (A i 1 - A j 1) * (B i 1 - B j 1) + (A i 2 - A j 2) * (B i 2 - B j 2)) + 1)) ∨
      (((A i 0 - A j 0) * (B i 0 - B j 0) + (A i 1 - A j 1) * (B i 1 - B j 1) + (A i 2 - A j 2) * (B i 2 - B j 2)) + 1 ≤ 0 ∧ 0 ≤ 10000 * (2 * ((A i 0 - A j 0) ^ 2 + (A i 1 - A j 1) ^ 2 + (A i 2 - A j 2) ^ 2) + ((B i 0 - B j 0) ^ 2 + (B i 1 - B j 1) ^ 2 + (B i 2 - B j 2) ^ 2) - 4) + 28286 * (((A i 0 - A j 0) * (B i 0 - B j 0) + (A i 1 - A j 1) * (B i 1 - B j 1) + (A i 2 - A j 2) * (B i 2 - B j 2)) + 1)) := by
    subst hA hB
    decide +kernel
  obtain ⟨f, hf⟩ : ∃ f : Fin 18 → ℝ × ℝ × ℝ, f = fun i =>
      (((A i 0 : ℝ) + (B i 0 : ℝ) * (s / 2)), ((A i 1 : ℝ) + (B i 1 : ℝ) * (s / 2)), ((A i 2 : ℝ) + (B i 2 : ℝ) * (s / 2))) := ⟨_, rfl⟩
  have hdot : ∀ i, dot (f i) (f i) = 1 := by
    intro i
    obtain ⟨h1, h2⟩ := hD1 i
    have h1' : (A i 0 : ℝ) * (B i 0 : ℝ) + (A i 1 : ℝ) * (B i 1 : ℝ) + (A i 2 : ℝ) * (B i 2 : ℝ) = 0 := by
      exact_mod_cast h1
    have h2' : 2 * ((A i 0 : ℝ) ^ 2 + (A i 1 : ℝ) ^ 2 + (A i 2 : ℝ) ^ 2)
        + ((B i 0 : ℝ) ^ 2 + (B i 1 : ℝ) ^ 2 + (B i 2 : ℝ) ^ 2) = 2 := by
      exact_mod_cast h2
    rw [hf]
    show ((A i 0 : ℝ) + (B i 0 : ℝ) * (s / 2)) * ((A i 0 : ℝ) + (B i 0 : ℝ) * (s / 2)) + ((A i 1 : ℝ) + (B i 1 : ℝ) * (s / 2)) * ((A i 1 : ℝ) + (B i 1 : ℝ) * (s / 2)) + ((A i 2 : ℝ) + (B i 2 : ℝ) * (s / 2)) * ((A i 2 : ℝ) + (B i 2 : ℝ) * (s / 2)) = 1
    linear_combination (1 / 2 : ℝ) * h2' + s * h1'
      + (((B i 0 : ℝ) ^ 2 + (B i 1 : ℝ) ^ 2 + (B i 2 : ℝ) ^ 2) / 4) * hs2
  have hch : ∀ i j : Fin 18, i ≠ j → 2 - s ≤ chordSq (f i) (f j) := by
    intro i j hij
    have h := hD2 i j hij
    have hR : (0 ≤ (((A i 0 : ℝ) - (A j 0 : ℝ)) * ((B i 0 : ℝ) - (B j 0 : ℝ)) + ((A i 1 : ℝ) - (A j 1 : ℝ)) * ((B i 1 : ℝ) - (B j 1 : ℝ)) + ((A i 2 : ℝ) - (A j 2 : ℝ)) * ((B i 2 : ℝ) - (B j 2 : ℝ))) + 1 ∧ 0 ≤ 10000 * (2 * (((A i 0 : ℝ) - (A j 0 : ℝ)) ^ 2 + ((A i 1 : ℝ) - (A j 1 : ℝ)) ^ 2 + ((A i 2 : ℝ) - (A j 2 : ℝ)) ^ 2) + (((B i 0 : ℝ) - (B j 0 : ℝ)) ^ 2 + ((B i 1 : ℝ) - (B j 1 : ℝ)) ^ 2 + ((B i 2 : ℝ) - (B j 2 : ℝ)) ^ 2) - 4) + 28284 * ((((A i 0 : ℝ) - (A j 0 : ℝ)) * ((B i 0 : ℝ) - (B j 0 : ℝ)) + ((A i 1 : ℝ) - (A j 1 : ℝ)) * ((B i 1 : ℝ) - (B j 1 : ℝ)) + ((A i 2 : ℝ) - (A j 2 : ℝ)) * ((B i 2 : ℝ) - (B j 2 : ℝ))) + 1)) ∨
      ((((A i 0 : ℝ) - (A j 0 : ℝ)) * ((B i 0 : ℝ) - (B j 0 : ℝ)) + ((A i 1 : ℝ) - (A j 1 : ℝ)) * ((B i 1 : ℝ) - (B j 1 : ℝ)) + ((A i 2 : ℝ) - (A j 2 : ℝ)) * ((B i 2 : ℝ) - (B j 2 : ℝ))) + 1 ≤ 0 ∧ 0 ≤ 10000 * (2 * (((A i 0 : ℝ) - (A j 0 : ℝ)) ^ 2 + ((A i 1 : ℝ) - (A j 1 : ℝ)) ^ 2 + ((A i 2 : ℝ) - (A j 2 : ℝ)) ^ 2) + (((B i 0 : ℝ) - (B j 0 : ℝ)) ^ 2 + ((B i 1 : ℝ) - (B j 1 : ℝ)) ^ 2 + ((B i 2 : ℝ) - (B j 2 : ℝ)) ^ 2) - 4) + 28286 * ((((A i 0 : ℝ) - (A j 0 : ℝ)) * ((B i 0 : ℝ) - (B j 0 : ℝ)) + ((A i 1 : ℝ) - (A j 1 : ℝ)) * ((B i 1 : ℝ) - (B j 1 : ℝ)) + ((A i 2 : ℝ) - (A j 2 : ℝ)) * ((B i 2 : ℝ) - (B j 2 : ℝ))) + 1)) := by
      exact_mod_cast h
    rw [hf]
    show 2 - s ≤ (((A i 0 : ℝ) + (B i 0 : ℝ) * (s / 2)) - ((A j 0 : ℝ) + (B j 0 : ℝ) * (s / 2))) ^ 2 + (((A i 1 : ℝ) + (B i 1 : ℝ) * (s / 2)) - ((A j 1 : ℝ) + (B j 1 : ℝ) * (s / 2))) ^ 2 + (((A i 2 : ℝ) + (B i 2 : ℝ) * (s / 2)) - ((A j 2 : ℝ) + (B j 2 : ℝ) * (s / 2))) ^ 2
    have e : (((A i 0 : ℝ) + (B i 0 : ℝ) * (s / 2)) - ((A j 0 : ℝ) + (B j 0 : ℝ) * (s / 2))) ^ 2 + (((A i 1 : ℝ) + (B i 1 : ℝ) * (s / 2)) - ((A j 1 : ℝ) + (B j 1 : ℝ) * (s / 2))) ^ 2 + (((A i 2 : ℝ) + (B i 2 : ℝ) * (s / 2)) - ((A j 2 : ℝ) + (B j 2 : ℝ) * (s / 2))) ^ 2
        = (((A i 0 : ℝ) - (A j 0 : ℝ)) ^ 2 + ((A i 1 : ℝ) - (A j 1 : ℝ)) ^ 2 + ((A i 2 : ℝ) - (A j 2 : ℝ)) ^ 2) + (((A i 0 : ℝ) - (A j 0 : ℝ)) * ((B i 0 : ℝ) - (B j 0 : ℝ)) + ((A i 1 : ℝ) - (A j 1 : ℝ)) * ((B i 1 : ℝ) - (B j 1 : ℝ)) + ((A i 2 : ℝ) - (A j 2 : ℝ)) * ((B i 2 : ℝ) - (B j 2 : ℝ))) * s + (((B i 0 : ℝ) - (B j 0 : ℝ)) ^ 2 + ((B i 1 : ℝ) - (B j 1 : ℝ)) ^ 2 + ((B i 2 : ℝ) - (B j 2 : ℝ)) ^ 2) / 2 := by
      linear_combination ((((B i 0 : ℝ) - (B j 0 : ℝ)) ^ 2 + ((B i 1 : ℝ) - (B j 1 : ℝ)) ^ 2 + ((B i 2 : ℝ) - (B j 2 : ℝ)) ^ 2) / 4) * hs2
    rw [e]
    generalize (((A i 0 : ℝ) - (A j 0 : ℝ)) ^ 2 + ((A i 1 : ℝ) - (A j 1 : ℝ)) ^ 2 + ((A i 2 : ℝ) - (A j 2 : ℝ)) ^ 2) = X at hR ⊢
    generalize (((B i 0 : ℝ) - (B j 0 : ℝ)) ^ 2 + ((B i 1 : ℝ) - (B j 1 : ℝ)) ^ 2 + ((B i 2 : ℝ) - (B j 2 : ℝ)) ^ 2) = Y at hR ⊢
    generalize (((A i 0 : ℝ) - (A j 0 : ℝ)) * ((B i 0 : ℝ) - (B j 0 : ℝ)) + ((A i 1 : ℝ) - (A j 1 : ℝ)) * ((B i 1 : ℝ) - (B j 1 : ℝ)) + ((A i 2 : ℝ) - (A j 2 : ℝ)) * ((B i 2 : ℝ) - (B j 2 : ℝ))) = W at hR ⊢
    rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 hlo.le)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 hhi.le)]
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have h1 := hch i j hij
    rw [h] at h1
    have h0 : chordSq (f j) (f j) = 0 := by simp [chordSq]
    linarith
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact hdot i
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact hch i j (fun hij => hab (by rw [hij]))
