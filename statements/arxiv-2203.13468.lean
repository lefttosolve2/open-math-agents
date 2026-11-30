import Mathlib

/-!
# Minimal resonances are supported on one sign

Scipio Cuccagna and Masaya Maeda, *Asymptotic stability of kink with internal
modes under odd perturbation*, the minimal-resonance assertion of Lemma 1.9(3).
https://arxiv.org/abs/2203.13468

A signed multi-index is resonant when the absolute weighted frequency exceeds
the threshold. A minimal resonant multi-index has either its positive or its
negative multi-index identically zero.
-/

namespace OMA.S_arxiv_2203_13468

def degree {N : ℕ} (m : (Fin N → ℕ) × (Fin N → ℕ)) : ℕ :=
  ∑ i, (m.1 i + m.2 i)

def frequency {N : ℕ} (freqs : Fin N → ℝ) (m : (Fin N → ℕ) × (Fin N → ℕ)) : ℝ :=
  ∑ i, freqs i * ((m.1 i : ℝ) - (m.2 i : ℝ))

def precedes {N : ℕ} (n m : (Fin N → ℕ) × (Fin N → ℕ)) : Prop :=
  (∀ i, n.1 i + n.2 i ≤ m.1 i + m.2 i) ∧ degree n < degree m

def minimalResonant {N : ℕ} (freqs : Fin N → ℝ) (ω : ℝ)
    (m : (Fin N → ℕ) × (Fin N → ℕ)) : Prop :=
  ω < |frequency freqs m| ∧
    ¬ ∃ n, ω < |frequency freqs n| ∧ precedes n m

theorem main :
    ∀ (N : ℕ) (freqs : Fin N → ℝ) (ω : ℝ)
    (hfreq : ∀ i, 0 < freqs i) (hω : 0 < ω)
    (m : (Fin N → ℕ) × (Fin N → ℕ)) (hm : minimalResonant freqs ω m),
    m.1 = 0 ∨ m.2 = 0 := by
  sorry

end OMA.S_arxiv_2203_13468
