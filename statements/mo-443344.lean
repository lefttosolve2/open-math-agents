import Mathlib

/-!
# Concentration of minimum Hamming distance among random binary vectors

Source: https://mathoverflow.net/questions/443344
Credit: @jaredwilder

READING CHOICES:
- A sample is a function Fin N → (Fin n → Bool); uniform counting on this finite
  sample space is exactly N independent uniform vectors of length n.
- The event delta >= gamma * n uses Hamming distance from Mathlib.
- Hamming distance is integer valued, so its threshold is Nat.ceil (gamma * n).
- We answer Question 1 with the exact finite sphere-packing upper bound:
  if N radius-t Hamming balls cannot fit in the binary hypercube, the upper
  tail probability is zero. This applies to all N >= 2, n > 0, 0 < gamma < 1.
- The radius t is floor ((ceil (gamma*n) - 1) / 2), ensuring 2*t < ceil (gamma*n).
- This is a non-asymptotic upper bound; it does not claim the sharp phase
  transition asked about separately in Questions 2 and 3.
- Counting all N-tuples with repetitions makes the iid interpretation exact.
-/

namespace OMA.S_mo_443344

abbrev Word (n : ℕ) := Fin n → Bool

def ball {n : ℕ} (a : Word n) (t : ℕ) : Finset (Word n) :=
  Finset.univ.filter (fun x => hammingDist a x ≤ t)

noncomputable def realGoodSamples (N n : ℕ) (γ : ℝ) : Finset (Fin N → Word n) :=
  Finset.univ.filter (fun x => ∀ i j, i ≠ j →
    γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ))

noncomputable def tailProb (N n : ℕ) (γ : ℝ) : ℚ :=
  ((realGoodSamples N n γ).card : ℚ) / (Fintype.card (Fin N → Word n) : ℚ)

theorem main :
    ∀ (N n : ℕ) (γ : ℝ), 2 ≤ N → 0 < n → 0 < γ → γ < 1 →
    Fintype.card (Word n) <
      N * (ball (fun _ : Fin n => false) ((Nat.ceil (γ * n) - 1) / 2)).card →
    tailProb N n γ = 0 := by
  sorry

end OMA.S_mo_443344
