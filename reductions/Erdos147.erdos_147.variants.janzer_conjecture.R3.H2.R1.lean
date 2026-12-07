import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3
import Mathlib

/-!
# Dyadic Precision Power-Lifting & Handshaking Reduction (`Erdos147.janzer.R3.H2.R1`)

We deepen `OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3.H2` (the integer polynomial
formulation of Janzer's conjecture on Erdős Problem 147,
`ex(n, H)^(r * k) * n^(2 * k) ≤ C^(r * k) * n^(2 * r * k + r)`):

1. **Exact Precision Monotonicity (`k₁ ≤ k₂`) & Regular Handshaking (`H1`)**:
   - **(Power-Lifting Monotonicity)**: for any `0 < k₁ ≤ k₂`, raising the `k₁`-inequality to
     power `k₂` and the `k₂`-inequality to power `k₁` shows that the `k₂` bound at `n ≥ max N 1`
     implies the `k₁` bound with the *same* constant `C`;
   - **(Regular Handshaking)**: every `r`-regular graph `H` on `Fin q` satisfies
     `r * q = 2 * H.edgeFinset.card`.
2. **Dyadic Precision Core (`H2`)**: restricts the precision parameter `k` strictly to powers of
   two `k = 2 ^ m` (since `k ≤ 2 ^ k` for all `k : ℕ`).
-/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1

open SimpleGraph
open scoped Classical

/-- Exact `k₁ ≤ k₂` power-lifting monotonicity and `r`-regular handshaking identity. -/
def H1 : Prop :=
  (∀ (r k₁ k₂ C N : ℕ) (f : ℕ → ℕ), 0 < k₁ → k₁ ≤ k₂ →
    (∀ n : ℕ, N ≤ n → f n ^ (r * k₂) * n ^ (2 * k₂) ≤ C ^ (r * k₂) * n ^ (2 * r * k₂ + r)) →
    ∀ n : ℕ, max N 1 ≤ n →
      f n ^ (r * k₁) * n ^ (2 * k₁) ≤ C ^ (r * k₁) * n ^ (2 * r * k₁ + r)) ∧
  (∀ (r q : ℕ) (H : SimpleGraph (Fin q)), H.IsRegularOfDegree r →
    r * q = 2 * H.edgeFinset.card)

/-- Dyadic-precision Janzer integer core (`k = 2 ^ m`). -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ m : ℕ,
    (∀ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsRegularOfDegree r →
      r * q = 2 * H.edgeFinset.card) →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
        extremalNumber n H ^ (r * 2 ^ m) * n ^ (2 * 2 ^ m) ≤
          C ^ (r * 2 ^ m) * n ^ (2 * r * 2 ^ m + r)

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3.H2 := by
  rintro ⟨hlift, hhand⟩ h2 r hr k hk
  obtain ⟨q, H, hq, hreg, C, N, hbound⟩ := h2 r hr k (fun q G hG => hhand r q G hG)
  refine ⟨q, H, hq, hreg, C, max N 1, ?_⟩
  exact hlift r k (2 ^ k) C N (fun n => extremalNumber n H) hk Nat.lt_two_pow_self.le hbound

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1
