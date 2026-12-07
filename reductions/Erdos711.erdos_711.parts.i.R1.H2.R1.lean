import OMAReductions.R_Erdos711_erdos_711_parts_i_R1
import Mathlib

/-!
# Small-`X` Settlement (`X < (y + 1)^2`) & `y`-Rough Multiplier Reduction (`Erdos711.parts.i.R1.H2.R1`)

We deepen `OMA.R_Erdos711_erdos_711_parts_i_R1.H2` (the composite `y`-rough matching core of
Erdős Problem 711) by:

1. **Composite `y`-Rough Lower Bound & Multiplier Closure (`H1`)**:
   - **(Small-`X` Empty-Domain Theorem)**: any composite `a ≥ 2` whose prime factors all exceed
     `y` has at least two prime factors (with multiplicity), hence satisfies `(y + 1) ^ 2 ≤ a`;
   - **(Multiplicative Closure of `y`-Roughness)**: if both `a` and `k` have all prime factors
     strictly greater than `y`, then so does `a * k`.
2. **Large-`X` Multiplier Matching Core (`H2`)**: unconditionally settles the entire regime
   `X < (y + 1) ^ 2` (vacuously, since the domain is empty) and reduces the remaining regime
   `(y + 1) ^ 2 ≤ X ≤ n` to selecting `y`-rough multipliers `k(a)` such that `a ↦ a.val * k a`
   is injective into `(m, m + B * X]`.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R1_H2_R1

open Filter

/-- Lower bound `(y + 1) ^ 2 ≤ a` for composite `y`-rough integers `a ≥ 2`, and multiplicative
closure of `y`-roughness. -/
def H1 : Prop :=
  (∀ y a : ℕ, 2 ≤ a → ¬ a.Prime → (∀ p : ℕ, p.Prime → p ∣ a → y < p) → (y + 1) ^ 2 ≤ a) ∧
  (∀ y a k : ℕ, (∀ p : ℕ, p.Prime → p ∣ a → y < p) → (∀ p : ℕ, p.Prime → p ∣ k → y < p) →
    ∀ p : ℕ, p.Prime → p ∣ a * k → y < p)

/-- Core restricted to `(y + 1) ^ 2 ≤ X ≤ n`, expressed via `y`-rough multipliers `k`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
    let B := ⌈(n : ℝ) ^ η⌉₊
    ∀ X : ℕ, (y + 1) ^ 2 ≤ X → X ≤ n → ∀ m : ℕ,
      ∃ k : {a : ℕ // a ≤ X ∧ 2 ≤ a ∧ ¬ a.Prime ∧
        (∀ p : ℕ, p.Prime → p ∣ a → y < p)} → ℕ,
        Function.Injective (fun a => a.val * k a) ∧ ∀ a,
          m < a.val * k a ∧ a.val * k a ≤ m + B * X ∧
            (∀ p : ℕ, p.Prime → p ∣ k a → y < p)

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R1.H2 := by
  rintro ⟨hsq, hmul⟩ h2 η hη
  filter_upwards [h2 η hη] with n hn
  dsimp only at hn ⊢
  intro X hXn m
  by_cases hX : (⌊(n : ℝ) ^ (η / 4)⌋₊ + 1) ^ 2 ≤ X
  · obtain ⟨k, hinj, hprop⟩ := hn X hX hXn m
    refine ⟨fun a => a.val * k a, hinj, fun a => ?_⟩
    obtain ⟨hgt, hle, hrough⟩ := hprop a
    exact ⟨hgt, hle, dvd_mul_right a.val (k a),
      hmul ⌊(n : ℝ) ^ (η / 4)⌋₊ a.val (k a) a.property.2.2.2 hrough⟩
  · have hempty : ∀ a : {a : ℕ // a ≤ X ∧ 2 ≤ a ∧ ¬ a.Prime ∧
        (∀ p : ℕ, p.Prime → p ∣ a → ⌊(n : ℝ) ^ (η / 4)⌋₊ < p)}, False := by
      intro a
      have hge := hsq ⌊(n : ℝ) ^ (η / 4)⌋₊ a.val a.property.2.1 a.property.2.2.1 a.property.2.2.2
      have hle := a.property.1
      omega
    exact ⟨fun a => False.elim (hempty a),
      fun a => False.elim (hempty a),
      fun a => False.elim (hempty a)⟩

end OMA.R_Erdos711_erdos_711_parts_i_R1_H2_R1
