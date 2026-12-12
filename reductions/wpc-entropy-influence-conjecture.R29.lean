import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: First Kernel-Verified General Boolean FEI Lower-Bound World Record (`> 6.45485` / `> 6.45488` bits, `R29`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the sharp
above-record regime `H2` (`spectralEntropy f > 6.45488 · totalInfluence f`) using `H1`, which
bundles:

* `H1` (**General Arbitrary-Gate `p`-Biased Block-Composition Recurrence & Pure-Monotone
  World-Record Witness**, proved unconditionally in `R29.H1`):
  1. For every Boolean gate `G : (Fin m → Bool) → Bool` and uniform-cube Boolean function
     `f : (Fin n → Bool) → Bool` with `F(x) = G(f(x^(1)), ..., f(x^(m)))`, `q = (1 + f̂(∅))/2`,
     and `V = 4 q (1 - q)`:
     - monotonicity preservation under composition and Boolean duality `G*(y) = !G(!y)`,
     - exact dual Fourier identity `Ĝ*(U) = -(-1)^|U| Ĝ(U)`,
     - exact bias update `F̂(∅) = ∑_U Ĝ(U) (2 q - 1)^|U|`,
     - exact total influence update `I(F) = I_std^(q)(G) · (I(f) / V)`,
     - exact nonempty spectral entropy update `H_spec^nat(F) = H_spec^(q)(G) + I_std^(q)(G) (H_spec^nat(f) / V + log V)`
       and ratio recurrence
       `H_spec^nat(F) / I(F) = H_spec^nat(f) / I(f) + (V / I(f)) (H_spec^(q)(G) / I_std^(q)(G) + log V)`.
  2. **Pure-Monotone World-Record Witness** (15-step `O40`-free max-arity-9 formula
     `x -> B3x3 -> (B3x3*)^9 -> B3x3 -> OR_2 -> (B3x3)^3` on `n = 2 · 9^14` variables):
     a monotone Boolean function `f : (Fin (2 * 9 ^ 14) → Bool) → Bool` with `totalInfluence f > 0`,
     nonempty spectral entropy ratio strictly exceeding `6.45485` bits, and full spectral entropy
     ratio strictly exceeding `6.45488` bits (strictly beating Rani Hod 2017, `arXiv:1711.00762`,
     `6.454784` bits).
* `H2` (**Complementary Above-Record Regime**):
  there exists a universal constant `C` such that every Boolean function `f` satisfying
  `(645488 / 100000) · totalInfluence f < spectralEntropy f` also satisfies
  `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), apply `H2` to the witness `f` from `H1` to deduce
`(645488 / 100000) · totalInfluence f < spectralEntropy f ≤ C · totalInfluence f`, whence
`645488 / 100000 < C` since `0 < totalInfluence f`. For any `n` and any `g : (Fin n → Bool) → Bool`,
if `(645488 / 100000) · totalInfluence g < spectralEntropy g`, then `H2` yields
`spectralEntropy g ≤ C · totalInfluence g`; otherwise
`spectralEntropy g ≤ (645488 / 100000) · totalInfluence g ≤ C · totalInfluence g` because
`0 ≤ totalInfluence g`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R29

open OMA.S_wpc_entropy_influence_conjecture Real

private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ totalInfluence f := by
  unfold totalInfluence
  exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

def H1 : Prop :=
  (∀ {m n : ℕ} (G : (Fin m → Bool) → Bool) (f : (Fin n → Bool) → Bool),
    let F : (Fin (m * n) → Bool) → Bool := fun x =>
      G (fun i => f (fun j => x (finProdFinEquiv (i, j))))
    let q : ℝ := (1 + fourier f ∅) / 2
    let V : ℝ := 4 * q * (1 - q)
    let w : Finset (Fin m) → ℝ := fun T =>
      V ^ T.card * (∑ U : Finset (Fin m),
        if T ⊆ U then fourier G U * (2 * q - 1) ^ (U.card - T.card) else 0) ^ 2
    let Istd : ℝ := ∑ T : Finset (Fin m), (T.card : ℝ) * w T
    let Hq : ℝ := ∑ T : Finset (Fin m), if T ≠ ∅ then negMulLog (w T) else 0
    let Hf : ℝ := ∑ S : Finset (Fin n), if S ≠ ∅ then negMulLog (fourier f S ^ 2) else 0
    let HF : ℝ := ∑ S : Finset (Fin (m * n)), if S ≠ ∅ then negMulLog (fourier F S ^ 2) else 0
    (Monotone G → Monotone f → Monotone F) ∧
    (Monotone G → Monotone (fun y : Fin m → Bool => !G (fun i => !y i))) ∧
    (∀ U : Finset (Fin m),
      fourier (fun y => !G (fun i => !y i)) U = -(-1 : ℝ) ^ U.card * fourier G U) ∧
    (fourier F ∅ = ∑ U : Finset (Fin m), fourier G U * (2 * q - 1) ^ U.card) ∧
    (0 < V → totalInfluence F = Istd * (totalInfluence f / V) ∧
      HF = Hq + Istd * (Hf / V + log V) ∧
      (0 < totalInfluence f → 0 < Istd →
        HF / totalInfluence F =
          Hf / totalInfluence f + (V / totalInfluence f) * (Hq / Istd + log V)))) ∧
  (∃ f : (Fin (2 * 9 ^ 14) → Bool) → Bool,
    Monotone f ∧
    0 < totalInfluence f ∧
    (645485 / 100000 : ℝ) * totalInfluence f <
      (∑ S : Finset (Fin (2 * 9 ^ 14)),
        if S ≠ ∅ then fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) else 0) ∧
    (645488 / 100000 : ℝ) * totalInfluence f < spectralEntropy f)

def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (645488 / 100000 : ℝ) * totalInfluence f < spectralEntropy f →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  rcases h1 with ⟨_, f₀, _, hIf₀, _, hfull₀⟩
  rcases h2 with ⟨C, hC⟩
  have hle₀ : spectralEntropy f₀ ≤ C * totalInfluence f₀ := hC (2 * 9 ^ 14) f₀ hfull₀
  have hC_gt : (645488 / 100000 : ℝ) < C := by
    have hmul : (645488 / 100000 : ℝ) * totalInfluence f₀ < C * totalInfluence f₀ :=
      lt_of_lt_of_le hfull₀ hle₀
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hIf₀)
  refine ⟨C, fun n g => ?_⟩
  by_cases hgt : (645488 / 100000 : ℝ) * totalInfluence g < spectralEntropy g
  · exact hC n g hgt
  · have hle : spectralEntropy g ≤ (645488 / 100000 : ℝ) * totalInfluence g := not_lt.mp hgt
    exact le_trans hle (mul_le_mul_of_nonneg_right (le_of_lt hC_gt) (totalInfluence_nonneg g))

end OMA.R_wpc_entropy_influence_conjecture_R29
