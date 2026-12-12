import Mathlib

/-!
# Why the Lorentzian MDS plots are close to sinusoids

Source: https://arxiv.org/abs/2104.07119, Machado and Luchko, (8f), §3 and Figs. 1–3
Credit: @asternberg

The question asks for an analytical explanation of a *finite*, approximate phenomenon,
without specifying a tolerance or limit. We give a data-dependent bound for every ordered
component, including its amplitude. The trial vectors and numbers need only pass scalar
inequalities involving the input distances. Neither eigenvalue gaps nor overlaps with
the output of MDS are input to the bounds. Take x i k = γ_(s*i+k+1) for the successive
positive ordinates, s = m for disjoint blocks, s = 1 for sliding blocks, m = 1 for singles.
The phase convention for the cosine is the midpoint convention on the index interval.
-/

namespace OMA.S_arxiv_2104_07119

variable {n m : ℕ}

noncomputable def energy (v : Fin n → ℝ) := ∑ j, (v j)^2

noncomputable def dotR (v u : Fin n → ℝ) := ∑ j, v j * u j

noncomputable def center (v : Fin n → ℝ) (j : Fin n) := v j - (∑ k, v k) / (n : ℝ)

noncomputable def lorentz (x : Fin n → Fin m → ℝ) (i j : Fin n) :=
  ∑ k, Real.log (1 + |x i k - x j k|)

/-- The classical scaling operator −J D^{∘2} J / 2. -/
noncomputable def gram (x : Fin n → Fin m → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  center fun i => ∑ j, (-(lorentz x i j)^2 / 2) * center v j

/-- The orthogonal diagonalization in classical MDS, eigenvalues in decreasing order. -/
noncomputable def spectral (x : Fin n → Fin m → ℝ) (e : Fin n → ℝ) (u : Fin n → Fin n → ℝ) : Prop :=
  Antitone e ∧ (∀ i, energy (u i) = 1) ∧
  (∀ v, energy v = ∑ i, (dotR (u i) v)^2) ∧
  ∀ i v, dotR (u i) (gram x v) = e i * dotR (u i) v

noncomputable def wave (i j : Fin n) :=
  Real.sqrt (2 / (n : ℝ)) *
    Real.cos (Real.pi * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1/2) / n)

noncomputable def amplitude (e : ℝ) (n : ℕ) := Real.sqrt e * Real.sqrt (2 / (n : ℝ))

theorem main : ∀ (n m : ℕ) (x : Fin n → Fin m → ℝ)
    (w : Fin n → ℝ) (q : Fin n → Fin n → ℝ) (r : ℝ),
    0 < r →
    (∀ i j, i < j → w j + r < w i - r) →
    (∀ i, |energy (q i) - 1| ≤ 1/1000000) →
    (∀ i, energy (fun j => gram x (q i) j - w i * q i j) < r^2 * energy (q i)) →
    ∀ (e : Fin n → ℝ) (u : Fin n → Fin n → ℝ), spectral x e u →
    (∀ i, |e i - w i| < r) ∧
    ∀ i, r < w i → (∀ k, k ≠ i → 1001 * r ≤ |w k - w i|) →
      (2 * (w i - r) / n < (amplitude (e i) n)^2 ∧
       (amplitude (e i) n)^2 < 2 * (w i + r) / n) ∧
      ∃ s : ℝ, s^2 = 1 ∧
        energy (fun j => Real.sqrt (e i) * u i j -
          s * amplitude (e i) n *
            Real.cos (Real.pi * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1/2) / n)) ≤
          e i * (1.01 * energy (fun j => q i j - wave i j) + 0.001) := by
  sorry

end OMA.S_arxiv_2104_07119
