import Mathlib

/-!
# Square summability for a contractive difference recurrence

Irina Holmes, Sergei Treil and Alexander Volberg,
*Dyadic bi-parameter repeated commutator and dyadic product BMO*, Lemma 7.
https://arxiv.org/abs/2101.00763

If the backward difference of a sequence with uniformly contractive
coefficients belongs to ℓ², the original sequence belongs to ℓ².
The index convention at the initial term is b₀ = a₀.
-/

namespace OMA.S_arxiv_2101_00763

theorem main : ∀ {𝕜 : Type*} [NormedRing 𝕜]
    (a b d : ℕ → 𝕜) (q : ℝ), q < 1 →
    (∀ n, ‖d (n + 1)‖ ≤ q) → b 0 = a 0 →
    (∀ n, b (n + 1) = a (n + 1) - d (n + 1) * a n) →
    Summable (fun n => ‖b n‖ ^ 2) →
    Summable (fun n => ‖a n‖ ^ 2) := by
  sorry

end OMA.S_arxiv_2101_00763
