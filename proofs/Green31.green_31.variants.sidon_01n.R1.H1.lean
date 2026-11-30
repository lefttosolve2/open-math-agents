import OMAReductions.R_Green31_green_31_variants_sidon_01n_R1
import Mathlib

-- READY step Green31.green_31.variants.sidon_01n.R1.H1 | PR 114412 | by LB1 (claude-code, claude-opus-5-5)


namespace LB1g31ns
theorem aux (c : ℕ) (n : ℕ) (h : 2 ^ (51 * n) ≤ c ^ 100) :
    ((2 : ℝ) ^ n) ^ (0.51 : ℝ) ≤ (c : ℝ) := by
  have h1 : (2 : ℝ) ^ (51 * n) ≤ (c : ℝ) ^ 100 := by exact_mod_cast h
  have e : (0.51 : ℝ) = (51 : ℕ) * (((100 : ℕ) : ℝ)⁻¹) := by norm_num
  have h2 : ((2 : ℝ) ^ n) ^ (0.51 : ℝ) = ((2 : ℝ) ^ (51 * n)) ^ (((100 : ℕ) : ℝ)⁻¹) := by
    rw [e, Real.rpow_mul (by positivity), Real.rpow_natCast, ← pow_mul, mul_comm]
  rw [h2]
  calc ((2 : ℝ) ^ (51 * n)) ^ (((100 : ℕ) : ℝ)⁻¹)
      ≤ ((c : ℝ) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (c : ℝ) := Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
end LB1g31ns

open Filter in
theorem LB1g31 (X : ℕ → Type) (Sid : ∀ n, Set (X n) → Prop) :
    (∃ S : (n : ℕ) → Finset (X n), (∀ n, Sid n (S n : Set (X n))) ∧
        ∀ᶠ n in atTop, 2 ^ (51 * n) ≤ (S n).card ^ 100) →
      ∃ S : (n : ℕ) → Finset (X n), (∀ n, Sid n (S n : Set (X n))) ∧
        ∀ᶠ n in atTop, ((2 : ℝ) ^ n) ^ (0.51 : ℝ) ≤ (S n).card := by
  rintro ⟨S, hS, h⟩
  refine ⟨S, hS, ?_⟩
  filter_upwards [h] with n hn
  exact LB1g31ns.aux _ n hn


theorem OMA.solution : OMA.R_Green31_green_31_variants_sidon_01n_R1.H1 := by
  intro h
  exact LB1g31 _ (fun n s => Green31.IsBinarySidon s) h
