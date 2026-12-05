import OMAStatements.S_mse_3562866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3562866.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set c : ℕ := 2019 ^ m with hc
  have hc0 : 0 < c := by positivity
  have hinj : Function.Injective (fun k : ℕ => k * c) := fun a b hab => Nat.eq_of_mul_eq_mul_right hc0 hab
  refine ⟨({2018, 61, 12, 9, 6, 5, 4, 3, 2, 1} : Finset ℕ).image (fun k => k * c), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    decide
  · intro h0
    obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp h0
    have : k = 0 := by
      rcases Nat.mul_eq_zero.mp hk0 with h | h
      · exact h
      · omega
    subst this
    simp at hk
  · rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have e : ∀ k : ℕ, (k * c) ^ 2 = k ^ 2 * c ^ 2 := fun k => by ring
    simp only [e]
    rw [← Finset.sum_mul]
    have hs : ∑ k ∈ ({2018, 61, 12, 9, 6, 5, 4, 3, 2, 1} : Finset ℕ), k ^ 2 = 2019 ^ 2 := by first | decide | rfl | norm_num
    rw [hs, hc, ← pow_mul, ← pow_add]
    congr 1
    ring
