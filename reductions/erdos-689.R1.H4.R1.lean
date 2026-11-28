import OMAReductions.R_erdos_689_R1

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

/-!
# Erdős 689, R1.H4 split into its three coordinates

R1's H4 (the two-form degree bound) follows from the fixed-left (455), fixed-right (243) and prime-label (122)
degree bounds, with one constant 455 (Palomar ActualRightVertexReduction433.lean:47). `M` is the manuscript
edge predicate, pinned down by its `↔` premise exactly as in R1's H4.
-/

namespace OMA.R_erdos_689_R1_H4_R1

/-- Left-vertex degree: constant `455` (Palomar ActualLeftVertexFinal433.lean:167). -/
def H1 : Prop :=
  ∀ M : Finset ℕ → (ℕ → ℕ) → ℕ → ℝ → ℝ → ℕ × ℕ × ℕ → Prop,
  (∀ S b n τ l e, M S b n τ l e ↔ e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧ 2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
    (S.filter fun s => b s ≡ 2 * e.1 [MOD s]).card = 0 ∧ (S.filter fun s => b s ≡ 2 * e.2.1 [MOD s]).card = 0 ∧
    τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + l) * n ∧ (∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.1 = d * q) ∧
    ∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.2.1 = 2 * d * q) →
  ∀ (S : Finset ℕ) (b : ℕ → ℕ) (τ l : ℝ), (∀ p ∈ S, p.Prime ∧ 3 < p) → (∀ p ∈ S, ¬ p ∣ b p) →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ E : Finset (ℕ × ℕ × ℕ), (∀ e ∈ E, M S b n τ l e) →
      ∀ x : ℕ, ((E.filter fun e => e.1 = x).card : ℝ) ≤ 455 * ((n : ℝ) / Real.log n ^ 2)

/-- Right-vertex degree: constant `243` (Palomar ActualRightVertexFinal433.lean:308). -/
def H2 : Prop :=
  ∀ M : Finset ℕ → (ℕ → ℕ) → ℕ → ℝ → ℝ → ℕ × ℕ × ℕ → Prop,
  (∀ S b n τ l e, M S b n τ l e ↔ e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧ 2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
    (S.filter fun s => b s ≡ 2 * e.1 [MOD s]).card = 0 ∧ (S.filter fun s => b s ≡ 2 * e.2.1 [MOD s]).card = 0 ∧
    τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + l) * n ∧ (∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.1 = d * q) ∧
    ∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.2.1 = 2 * d * q) →
  ∀ (S : Finset ℕ) (b : ℕ → ℕ) (τ l : ℝ), (∀ p ∈ S, p.Prime ∧ 3 < p) → (∀ p ∈ S, ¬ p ∣ b p) → 0 < τ →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ E : Finset (ℕ × ℕ × ℕ), (∀ e ∈ E, M S b n τ l e) →
      ∀ y : ℕ, ((E.filter fun e => e.2.1 = y).card : ℝ) ≤ 243 * ((n : ℝ) / Real.log n ^ 2)

/-- Prime-label degree: constant `122` (Palomar ActualLabelAllPairTransfer433.lean:201). -/
def H3 : Prop :=
  ∀ M : Finset ℕ → (ℕ → ℕ) → ℕ → ℝ → ℝ → ℕ × ℕ × ℕ → Prop,
  (∀ S b n τ l e, M S b n τ l e ↔ e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧ 2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
    (S.filter fun s => b s ≡ 2 * e.1 [MOD s]).card = 0 ∧ (S.filter fun s => b s ≡ 2 * e.2.1 [MOD s]).card = 0 ∧
    τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + l) * n ∧ (∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.1 = d * q) ∧
    ∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.2.1 = 2 * d * q) →
  ∀ (S : Finset ℕ) (b : ℕ → ℕ) (τ l : ℝ), (∀ p ∈ S, p.Prime ∧ 3 < p) → (∀ p ∈ S, ¬ p ∣ b p) → 0 < τ →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ E : Finset (ℕ × ℕ × ℕ), (∀ e ∈ E, M S b n τ l e) →
      ∀ z : ℕ, ((E.filter fun e => e.2.2 = z).card : ℝ) ≤ 122 * ((n : ℝ) / Real.log n ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_erdos_689_R1.H4 := by
  intro hL hR hZ M hM
  refine ⟨455, by norm_num, fun S b τ l hS hτ _ _ => ?_⟩
  have hp : ∀ p ∈ S, p.Prime ∧ 3 < p := fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
  have hb : ∀ p ∈ S, ¬ p ∣ b p := fun p hp hd => (hS p hp).2.2 (Nat.mod_eq_zero_of_dvd hd)
  filter_upwards [hL M hM S b τ l hp hb, hR M hM S b τ l hp hb hτ, hZ M hM S b τ l hp hb hτ]
    with n h1 h2 h3
  intro E hE
  have key : ∀ c : ℝ, c ≤ 455 → c * ((n : ℝ) / Real.log n ^ 2) ≤ 455 * n / Real.log n ^ 2 := by
    intro c hc
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  exact ⟨fun x => (h1 E hE x).trans (key 455 le_rfl), fun y => (h2 E hE y).trans (key 243 (by norm_num)),
    fun z => (h3 E hE z).trans (key 122 (by norm_num))⟩

end OMA.R_erdos_689_R1_H4_R1
