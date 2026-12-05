import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1
import Mathlib

/-!
Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H1: hypothesis H1 of
reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.

If for every `L ≥ 1` there is `k ≥ 1` with `6 * k * 2 ^ i - 1` prime for all `i < L`, then for
every `L` some `p` starts a first-kind Cunningham chain whose first `L` terms are prime.

Proof. The first-kind recurrence `q ↦ 2q + 1` satisfies `firstKindTerm p i + 1 = 2 ^ i * (p + 1)`
(induction on `i`). Apply the hypothesis to `L + 1` (so the side condition `1 ≤ L + 1` holds) and
take `p = 6k - 1`; since `k ≥ 1`, `p + 1 = 6k`, so the `i`-th term is `6 * k * 2 ^ i - 1`, which is
prime for every `i < L`.
-/

namespace OMA.CunninghamFirstKindR1H2R1H1R1H1Proof

/-- Closed form of the first-kind chain: `firstKindTerm p i + 1 = 2 ^ i * (p + 1)`. -/
theorem term_succ (p : ℕ) : ∀ i, CunninghamChain.firstKindTerm p i + 1 = 2 ^ i * (p + 1)
  | 0 => by simp [CunninghamChain.firstKindTerm]
  | i + 1 => by
    rw [CunninghamChain.firstKindTerm, pow_succ]
    calc 2 * CunninghamChain.firstKindTerm p i + 1 + 1
        = 2 * (CunninghamChain.firstKindTerm p i + 1) := by ring
      _ = 2 * (2 ^ i * (p + 1)) := by rw [term_succ p i]
      _ = 2 ^ i * 2 * (p + 1) := by ring

end OMA.CunninghamFirstKindR1H2R1H1R1H1Proof

theorem OMA.solution :
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H1 := by
  intro h L
  obtain ⟨k, hk, hprime⟩ := h (L + 1) (by omega)
  refine ⟨6 * k - 1, fun i hi => ?_⟩
  have h1 := OMA.CunninghamFirstKindR1H2R1H1R1H1Proof.term_succ (6 * k - 1) i
  have h2 : 6 * k - 1 + 1 = 6 * k := by omega
  have h3 : 2 ^ i * (6 * k) = 6 * k * 2 ^ i := by ring
  rw [h2, h3] at h1
  have h4 : CunninghamChain.firstKindTerm (6 * k - 1) i = 6 * k * 2 ^ i - 1 := by omega
  rw [h4]
  exact hprime i (by omega)
