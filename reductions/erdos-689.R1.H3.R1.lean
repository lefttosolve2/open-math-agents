import OMAReductions.R_erdos_689_R1

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

/-!
# Erdős 689, R1.H3 (uniform robust edge lower bound) from Siegel–Walfisz and the minor-arc bound

H1 is the Palomar circle-method layer (localized three-prime major arcs,
ActualMajorArcFinalCoupling433.lean:598, and the weighted-to-edge bridge, ThreePrimePatternBridge433.lean /
ThreePrimeMajorArcReduction433.lean): the rated Siegel–Walfisz bound and the Vinogradov minor-arc bound imply
R1's H3, whose text is repeated verbatim as H1's conclusion. H2 and H3 are those two analytic inputs.
-/

namespace OMA.R_erdos_689_R1_H3_R1

/-- The major-arc layer: (Siegel–Walfisz, rated) → (minor-arc sup bound) → R1's H3. -/
def H1 : Prop := by
  classical exact (
  (∀ B : ℝ, 1 ≤ B → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log N ^ B → ∀ r : ℕ, r < q → Nat.gcd r q = 1 → ∀ t : ℕ, t ≤ N →
    ‖(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (t : ℂ) * (1 / (q.totient : ℂ))‖ ≤ C * N * Real.exp (-c * Real.log N ^ ((1 : ℝ) / 10))) →
  (∀ (N P Q : ℕ), 2 ≤ P → P ^ 3 ≤ N → P ≤ Q → P * Q ≤ N → ∀ α : ℝ,
    α ∈ Set.Ioc (0 : ℝ) 1 \ (⋃ q ∈ Set.Icc 1 P, ⋃ a : ℤ, Metric.closedBall ((a : ℝ) / q) (1 / (q * (Q + 1)))) →
    ‖∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((n * α : ℝ) : ℂ))‖ ≤ 300 * (N : ℝ) * (Real.log N + 2) ^ 3 / Real.sqrt P) →
  ∀ (M : Finset ℕ → (ℕ → ℕ) → ℕ → ℝ → ℝ → ℕ × ℕ × ℕ → Prop) (R : Finset ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop),
  (∀ S b n τ l e, M S b n τ l e ↔ e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧ 2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
    (S.filter fun s => b s ≡ 2 * e.1 [MOD s]).card = 0 ∧ (S.filter fun s => b s ≡ 2 * e.2.1 [MOD s]).card = 0 ∧
    τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + l) * n ∧ (∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.1 = d * q) ∧
    ∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.2.1 = 2 * d * q) →
  (∀ S b J r, R S b J r ↔
    Nat.Coprime r (∏ s ∈ S, s) ∧ ∀ j ∈ Finset.Icc 1 J, 2 ≤ (S.filter fun s => b s ≡ j * r [MOD s]).card) →
  ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) (τ l : ℝ),
    (∀ s ∈ S, s.Prime ∧ 3 < s ∧ J < s ∧ b s % s ≠ 0) → 0 < τ → 0 < l → τ + l < 1 / 10 →
    ∀ᶠ n : ℕ in Filter.atTop, c * ((((Finset.range (∏ s ∈ S, s)).filter (R S b J)).card : ℝ) /
      (((∏ s ∈ S, s).totient : ℕ) : ℝ)) * l * (n : ℝ) ^ 2 / Real.log n ^ 3 ≤
      ((((Finset.Icc 1 n).product ((Finset.Icc 1 n).product (Finset.Icc 1 n))).filter
        fun e => M S b n τ l e ∧ R S b J e.2.2).card : ℝ))

/-- Siegel–Walfisz, rated form uniform in the endpoint `t ≤ N`
(Palomar GoldbachChainMaster.lean:23103 `GoldbachChain.rated_progression_bound`). -/
def H2 : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log N ^ B → ∀ r : ℕ, r < q → Nat.gcd r q = 1 → ∀ t : ℕ, t ≤ N →
    ‖(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (t : ℂ) * (1 / (q.totient : ℂ))‖ ≤ C * N * Real.exp (-c * Real.log N ^ ((1 : ℝ) / 10))

/-- Vinogradov minor-arc bound for `∑ Λ(n) e(nα)` (Palomar TernaryFourier433.lean:696
`ternary_minor_arc_vonMangoldt_sup`, with `GoldbachChain.e` and `GoldbachChain.MajorArcs` inlined). -/
def H3 : Prop :=
  ∀ (N P Q : ℕ), 2 ≤ P → P ^ 3 ≤ N → P ≤ Q → P * Q ≤ N → ∀ α : ℝ,
    α ∈ Set.Ioc (0 : ℝ) 1 \ (⋃ q ∈ Set.Icc 1 P, ⋃ a : ℤ, Metric.closedBall ((a : ℝ) / q) (1 / (q * (Q + 1)))) →
    ‖∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((n * α : ℝ) : ℂ))‖ ≤ 300 * (N : ℝ) * (Real.log N + 2) ^ 3 / Real.sqrt P

theorem main : H1 → H2 → H3 → OMA.R_erdos_689_R1.H3 := by
  intro h1 h2 h3
  exact h1 h2 h3

end OMA.R_erdos_689_R1_H3_R1
