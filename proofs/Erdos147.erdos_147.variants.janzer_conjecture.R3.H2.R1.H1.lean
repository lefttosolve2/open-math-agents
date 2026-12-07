import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1

/-!
Proof of `Erdos147.erdos_147.variants.janzer_conjecture.R3.H2.R1.H1`.

1. **Power-lifting monotonicity (`k₁ ≤ k₂`)**: for `n ≥ max N 1`, raising the `k₁`-expression to
   the `k₂`-th power equals raising the `k₂`-expression to the `k₁`-th power. Applying the `k₂`
   hypothesis and comparing exponents `2 * r * k₁ * k₂ + r * k₁ ≤ 2 * r * k₁ * k₂ + r * k₂` (using
   `1 ≤ n` and `k₁ ≤ k₂`), we cancel the `k₂`-th power (`k₂ > 0`) via `Nat.pow_le_pow_iff_left`.
2. **Regular handshaking**: direct consequence of `SimpleGraph.sum_degrees_eq_twice_card_edges`.
-/

namespace OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1

open SimpleGraph
open scoped Classical

private lemma power_lift (r k₁ k₂ C N : ℕ) (f : ℕ → ℕ)
    (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (h : ∀ n : ℕ, N ≤ n → f n ^ (r * k₂) * n ^ (2 * k₂) ≤ C ^ (r * k₂) * n ^ (2 * r * k₂ + r)) :
    ∀ n : ℕ, max N 1 ≤ n →
      f n ^ (r * k₁) * n ^ (2 * k₁) ≤ C ^ (r * k₁) * n ^ (2 * r * k₁ + r) := by
  intro n hn
  have hN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hk₂ : k₂ ≠ 0 := by omega
  rw [← Nat.pow_le_pow_iff_left hk₂]
  have hlhs : (f n ^ (r * k₁) * n ^ (2 * k₁)) ^ k₂ = (f n ^ (r * k₂) * n ^ (2 * k₂)) ^ k₁ := by
    simp only [mul_pow, ← pow_mul]
    congr 1 <;> congr 1 <;> ring
  have hrhs : (C ^ (r * k₁) * n ^ (2 * r * k₁ + r)) ^ k₂ =
      C ^ (r * k₁ * k₂) * n ^ (2 * r * k₁ * k₂ + r * k₂) := by
    simp only [mul_pow, ← pow_mul]
    congr 1 <;> congr 1 <;> ring
  have hmid : (C ^ (r * k₂) * n ^ (2 * r * k₂ + r)) ^ k₁ =
      C ^ (r * k₁ * k₂) * n ^ (2 * r * k₁ * k₂ + r * k₁) := by
    simp only [mul_pow, ← pow_mul]
    congr 1 <;> congr 1 <;> ring
  rw [hlhs, hrhs]
  calc (f n ^ (r * k₂) * n ^ (2 * k₂)) ^ k₁
      ≤ (C ^ (r * k₂) * n ^ (2 * r * k₂ + r)) ^ k₁ := Nat.pow_le_pow_left (h n hN) k₁
    _ = C ^ (r * k₁ * k₂) * n ^ (2 * r * k₁ * k₂ + r * k₁) := hmid
    _ ≤ C ^ (r * k₁ * k₂) * n ^ (2 * r * k₁ * k₂ + r * k₂) := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 ?_)
        have := Nat.mul_le_mul_left r hk
        omega

private lemma regular_handshaking (r q : ℕ) (H : SimpleGraph (Fin q))
    (hreg : H.IsRegularOfDegree r) : r * q = 2 * H.edgeFinset.card := by
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin q, H.degree v) = r * q := by
    calc (∑ v : Fin q, H.degree v)
        = ∑ _v : Fin q, r := Finset.sum_congr rfl (fun v _ => hreg v)
      _ = q * r := by simp
      _ = r * q := mul_comm _ _
  exact hdeg.symm.trans hsum

end OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1.H1 :=
  ⟨OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1.power_lift,
   OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1.regular_handshaking⟩
