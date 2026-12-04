import OMAReductions.R_oeis_a018894_R2
import Mathlib

open scoped Pointwise

lemma oma_a018894_sigma_submul (m n : ℕ) :
    ArithmeticFunction.sigma 1 (m * n) ≤
      ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply, Nat.divisors_mul, Finset.mul_def]
  calc ∑ d ∈ (m.divisors ×ˢ n.divisors).image (fun x : ℕ × ℕ => x.1 * x.2), d
      ≤ ∑ x ∈ m.divisors ×ˢ n.divisors, x.1 * x.2 :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (∑ a ∈ m.divisors, a) * ∑ b ∈ n.divisors, b := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

theorem OMA.solution : OMA.R_oeis_a018894_R2.H1 := by
  unfold OMA.R_oeis_a018894_R2.H1
  intro p n hp hn
  have hσ := oma_a018894_sigma_submul p n
  have hφ := Nat.totient_super_multiplicative p n
  have h1 : (0:ℚ) < (Nat.totient p : ℚ) := by exact_mod_cast Nat.totient_pos.2 hp.pos
  have h2 : (0:ℚ) < (Nat.totient n : ℚ) := by exact_mod_cast Nat.totient_pos.2 hn
  unfold OMA.S_oeis_a018894.ratio
  rw [div_mul_div_comm]
  apply div_le_div₀ (by positivity) (by exact_mod_cast hσ) (mul_pos h1 h2)
    (by exact_mod_cast hφ)
