import OMAReductions.R_erdos_689_R1_H3_R1

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

/-!
# Erdős 689, the rated Siegel–Walfisz bound (R1.H3.R1's H2) from its analytic inputs

H1 is the Palomar contour argument (GoldbachChainMaster.lean, `siegel_walfisz_proven` and
`GoldbachChain.rated_progression_bound`, :23103): the zero-free region with Siegel's bound, the prime number
theorem with de la Vallée Poussin-type error and the two Perron kernel evaluations imply the rated form.
H2, H3, H4 are those inputs (GoldbachChainMaster.lean:12257, :48, :20 and :34).
-/

namespace OMA.R_erdos_689_R1_H3_R1_H2_R1

/-- The contour argument: (zero-free region) → (PNT with error) → (Perron kernels) → Siegel–Walfisz, rated. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ β γ : ℝ, DirichletCharacter.LFunction χ ((β : ℂ) + γ * Complex.I) = 0 →
      β ≤ 1 - c * (N : ℝ) ^ (-ε) / (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20)) →
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt n) - x| ≤
      C * x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) →
  ((∀ y : ℝ, 1 < y → ∀ σ : ℝ, 0 < σ →
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + t * Complex.I)) /
        (((σ : ℂ) + t * Complex.I) * ((σ : ℂ) + t * Complex.I + 1)) = 1 - 1 / (y : ℂ)) ∧
    ∀ y : ℝ, 0 < y → y < 1 → ∀ σ : ℝ, 0 < σ →
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + t * Complex.I)) /
        (((σ : ℂ) + t * Complex.I) * ((σ : ℂ) + t * Complex.I + 1)) = 0) →
  ∀ B : ℝ, 1 ≤ B → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log N ^ B → ∀ r : ℕ, r < q → Nat.gcd r q = 1 → ∀ t : ℕ, t ≤ N →
    ‖(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (t : ℂ) * (1 / (q.totient : ℂ))‖ ≤ C * N * Real.exp (-c * Real.log N ^ ((1 : ℝ) / 10))

/-- Zero-free region for nontrivial Dirichlet `L`-functions including Siegel's bound
(Palomar GoldbachChainMaster.lean:12257 `zero_free_region_final`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ β γ : ℝ, DirichletCharacter.LFunction χ ((β : ℂ) + γ * Complex.I) = 0 →
      β ≤ 1 - c * (N : ℝ) ^ (-ε) / (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20)

/-- Prime number theorem with error `x·exp(-c (log x)^(1/10))`
(Palomar GoldbachChainMaster.lean:48 `medium_PNT`, a shim of PNT+ `MediumPNT`). -/
def H3 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt n) - x| ≤
      C * x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))

/-- The Perron kernel `y^s / (s (s+1))` on a vertical line `Re s = σ > 0`, cases `y > 1` and `0 < y < 1`
(Palomar GoldbachChainMaster.lean:20 `perron_kernel_gtOne` and :34 `perron_kernel_ltOne`). -/
def H4 : Prop :=
  (∀ y : ℝ, 1 < y → ∀ σ : ℝ, 0 < σ →
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + t * Complex.I)) /
        (((σ : ℂ) + t * Complex.I) * ((σ : ℂ) + t * Complex.I + 1)) = 1 - 1 / (y : ℂ)) ∧
    ∀ y : ℝ, 0 < y → y < 1 → ∀ σ : ℝ, 0 < σ →
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + t * Complex.I)) /
        (((σ : ℂ) + t * Complex.I) * ((σ : ℂ) + t * Complex.I + 1)) = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_689_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact h1 h2 h3 h4

end OMA.R_erdos_689_R1_H3_R1_H2_R1
