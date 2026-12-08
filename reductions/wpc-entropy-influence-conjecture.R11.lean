import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Zero-Log Power-Law Reduction (`R11`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture directly to a
zero-logarithm, strictly convex, `XOR_m`-tensorizing power-law bound on the Fourier spectrum:
`M_{1/4}(f) = ∑_{S ≠ ∅} |S| · |f̂(S)|^{2 - 1 / (2 |S|)}`.

* `H1` (**Power-Law-to-Shannon Dominance**, proved unconditionally in `R11.H1`):
  for every `n` and every Boolean function `f : (Fin n → Bool) → Bool`,
  `spectralEntropy f ≤ 2 · totalInfluence f + (4 / (e · ln 2)) · M_{1/4}(f)`.
* `H2` (**Zero-Log Strictly Convex Power-Law FEI Conjecture**):
  there exists a universal constant `C` such that for every `n` and every Boolean function `f`,
  `M_{1/4}(f) ≤ C · totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), positivity of `4 / (e · ln 2)` immediately yields
`spectralEntropy f ≤ (2 + (4 / (e · ln 2)) · C) · totalInfluence f` for every `n` and `f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R11

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Power-Law-to-Shannon Dominance, proved unconditionally in `R11.H1`)**:
for every `n` and every Boolean function `f`, the spectral entropy is dominated by
`2 · totalInfluence f` plus `(4 / (e · ln 2))` times the zero-log power-law functional
`∑_{S ≠ ∅} |S| · |f̂(S)|^{2 - 1 / (2 |S|)}`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    spectralEntropy f ≤
      2 * totalInfluence f +
        (4 / (Real.exp 1 * Real.log 2)) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
            (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))

/-- **Hypothesis 2 (Zero-Log Strictly Convex Power-Law FEI Conjecture)**:
there exists a universal constant `C` such that for every `n` and every Boolean function `f`,
`∑_{S ≠ ∅} |S| · |f̂(S)|^{2 - 1 / (2 |S|)} ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
      (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
    ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hcoeff_nn : 0 ≤ 4 / (Real.exp 1 * Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨2 + (4 / (Real.exp 1 * Real.log 2)) * C, fun n f => ?_⟩
  have hdom := h1 n f
  have hpow := hC n f
  have hmul :
      (4 / (Real.exp 1 * Real.log 2)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
          (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
      ≤ (4 / (Real.exp 1 * Real.log 2)) * (C * totalInfluence f) :=
    mul_le_mul_of_nonneg_left hpow hcoeff_nn
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R11
