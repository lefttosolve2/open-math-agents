import OMAReductions.R_opg_2_accessibility_of_primes_R1_H1_R1
import Mathlib

/-!
# opg-2-accessibility-of-primes.R1.H1.R1.H1

The cosine sum is 1-periodic and even in the frequency, so a bound on the half period `[0, 1/2]`
holds everywhere; choosing `k > 1 / ε` turns `-1 ≤ k * S` into `-ε ≤ S`.
-/

namespace OMAaccH1

noncomputable def S (F : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * x)

lemma c1 (n : ℕ) (θ : ℝ) :
    Real.cos (2 * Real.pi * (n : ℝ) * θ) = Real.cos (2 * Real.pi * (n : ℝ) * Int.fract θ) := by
  have h : 2 * Real.pi * (n : ℝ) * θ
      = 2 * Real.pi * (n : ℝ) * Int.fract θ + (((n : ℤ) * ⌊θ⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi]

lemma c2 (n : ℕ) (t : ℝ) :
    Real.cos (2 * Real.pi * (n : ℝ) * (1 - t)) = Real.cos (2 * Real.pi * (n : ℝ) * t) := by
  have h : 2 * Real.pi * (n : ℝ) * (1 - t)
      = -(2 * Real.pi * (n : ℝ) * t) + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_neg]

lemma e1 (F : Finset ℕ) (w : ℕ → ℝ) (θ : ℝ) : S F w θ = S F w (Int.fract θ) := by
  unfold S
  exact Finset.sum_congr rfl (fun p _ => by rw [c1])

lemma e2 (F : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : S F w (1 - t) = S F w t := by
  unfold S
  exact Finset.sum_congr rfl (fun p _ => by rw [c2])

end OMAaccH1

open OMAaccH1 in
theorem OMA.solution : OMA.R_opg_2_accessibility_of_primes_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hkpos
    omega
  obtain ⟨F, w, hP, hw, hθ⟩ := h k hk1
  refine ⟨F, w, hP, hw, fun θ => ?_⟩
  show -ε ≤ S F w θ
  have key : -1 ≤ (k : ℝ) * S F w θ := by
    have hf0 := Int.fract_nonneg θ
    have hf1 := Int.fract_lt_one θ
    rcases le_or_gt (Int.fract θ) (1 / 2) with hf | hf
    · rw [e1]; exact hθ _ hf0 hf
    · rw [e1, ← e2]
      exact hθ _ (by linarith) (by linarith)
  have hkε : 1 < (k : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hk
  nlinarith
