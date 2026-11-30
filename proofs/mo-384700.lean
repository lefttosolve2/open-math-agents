import OMAStatements.S_mo_384700
import Mathlib

-- Every word of rank n has digit sum n, so prefixing 1 or 2 gives the recurrence
-- P(n+2) = (1 - t/(n+2)^2) (P(n+1) + (1 - t) P(n)), P(0) = 1, P(1) = 1 - t. At t = 1 this
-- forces P(n) = 0 for n ≥ 1. For t ≠ 1, the Heun recurrence with γ = 1, δ = 2, ε = 2,
-- α β = (j+1)^2 - s^2 becomes the same recurrence for ρ^n H(n), using μ (1 + a) = ρ + μ = 1
-- and ρ μ = t - 1; the first two terms agree (ρ H(1) = -ρ μ = 1 - t).

namespace OMA.Proof_mo_384700

open OMA.S_mo_384700

theorem sum_words : ∀ n, (∀ w ∈ words n, w.sum = n) ∧ (∀ w ∈ words (n + 1), w.sum = n + 1) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> intro w hw <;> simp [words] at hw <;> subst hw <;> rfl
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro w hw
    rw [show n + 1 + 1 = n + 2 by ring, words] at hw
    simp only [List.mem_append, List.mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [ih.2 v hv]; ring
    · simp [ih.1 v hv]; ring

theorem rec (t : ℂ) (n : ℕ) : partitionCoeff t (n + 2) =
    (1 - t / ((n + 2 : ℕ) : ℂ) ^ 2) * (partitionCoeff t (n + 1) + (1 - t) * partitionCoeff t n) := by
  unfold partitionCoeff
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map]
  have e1 : List.map (wordWeight t ∘ (1 :: ·)) (words (n + 1)) =
      List.map (fun w => (1 - t / ((n + 2 : ℕ) : ℂ) ^ 2) * wordWeight t w) (words (n + 1)) := by
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply, wordWeight, (sum_words n).2 w hw]
    rw [show 1 + (n + 1) = n + 2 by ring]; simp
  have e2 : List.map (wordWeight t ∘ (2 :: ·)) (words n) =
      List.map (fun w => (1 - t / ((n + 2 : ℕ) : ℂ) ^ 2) * ((1 - t) * wordWeight t w)) (words n) := by
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply, wordWeight, (sum_words n).1 w hw]
    rw [show 2 + n = n + 2 by ring]; simp; ring
  rw [e1, e2, List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_mul_left]
  ring

theorem step (t ρ μ s : ℂ) (n : ℕ) (A B : ℂ) (ht : t ≠ 1) (h1 : ρ + μ = 1) (h2 : ρ * μ = t - 1) (hs : s ^ 2 = t)
    (IH0 : partitionCoeff t n = ρ ^ n * B) (IH1 : partitionCoeff t (n+1) = ρ ^ (n+1) * A)
    (hA : heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n+1) = A)
    (hB : heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n = B) :
    partitionCoeff t (n + 2) = ρ ^ (n + 2) * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 2) := by
  rw [rec, IH0, IH1]
  simp only [heunCoeff]
  rw [hA, hB]
  have hρ : ρ ≠ 0 := by rintro rfl; apply ht; linear_combination -h2
  have hμ : μ ≠ 0 := by rintro rfl; apply ht; linear_combination -h2
  have hN : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  push_cast at hN ⊢
  field_simp
  rw [eq_div_iff (by rw [show (n : ℂ) + 1 + 1 = n + 2 by ring]; exact pow_ne_zero 2 hN)]
  linear_combination (((n : ℂ) + 2) ^ 2 * (((n : ℂ) + 2) ^ 2 - t) * ρ ^ (n + 1) * B +
      ((n : ℂ) + 2) ^ 2 * ρ ^ (n + 2) * A) * h2 -
    (((n : ℂ) + 2) ^ 2 * ρ ^ (n + 2) * A * ((n : ℂ) + 1) * ((n : ℂ) + 3)) * h1 -
    (((n : ℂ) + 2) ^ 2 * ρ ^ (n + 2) * B * μ) * hs

theorem P0 (t : ℂ) : partitionCoeff t 0 = 1 := by simp [partitionCoeff, words, wordWeight]

theorem P1 (t : ℂ) : partitionCoeff t 1 = 1 - t := by
  simp [partitionCoeff, words, wordWeight]

theorem main_proof :
    (∀ n : ℕ, partitionCoeff 1 n = if n = 0 then 1 else 0) ∧
    ∀ t ρ μ s : ℂ, t ≠ 1 → ρ + μ = 1 → ρ * μ = t - 1 → s ^ 2 = t →
      ∀ n : ℕ, partitionCoeff t n =
        ρ ^ n * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n := by
  refine ⟨?_, ?_⟩
  · have h : ∀ n, partitionCoeff 1 (n + 1) = 0 := by
      intro n
      induction n with
      | zero => rw [P1]; ring
      | succ n ih => rw [rec, ih]; ring
    intro n
    rcases n with _ | n
    · simp [P0]
    · simp [h n]
  · intro t ρ μ s ht h1 h2 hs
    have hρ : ρ ≠ 0 := by rintro rfl; apply ht; linear_combination -h2
    have hμ : μ ≠ 0 := by rintro rfl; apply ht; linear_combination -h2
    have key : ∀ n, partitionCoeff t n = ρ ^ n * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n ∧
        partitionCoeff t (n + 1) =
          ρ ^ (n + 1) * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [P0]; simp [heunCoeff], ?_⟩
        rw [P1]
        simp only [heunCoeff, zero_add, pow_one]
        field_simp
        linear_combination h2
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        exact step t ρ μ s n _ _ ht h1 h2 hs ih.1 ih.2 rfl rfl
    exact fun n => (key n).1

end OMA.Proof_mo_384700

open OMA.Proof_mo_384700 in
theorem OMA.solution : type_of% @OMA.S_mo_384700.main := main_proof
