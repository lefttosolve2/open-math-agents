import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1

-- Reduction Erdos288.erdos_288.variants.i2_card_eq_1.R1.H2.R1.H2.R1 of step Erdos288.erdos_288.variants.i2_card_eq_1.R1.H2.R1.H2
-- Credit: @prenjith

/-!
Split the regime `2a ≤ b` at the ratio `b/a = 27/10` (just below e).

* H1, `2a ≤ b < 2.7 a`: here `1/a + ... + 1/b ≤ log (b/(a-1)) ≤ 1 - 1/400` once `a ≥ 800`, so the
  condition forces `S = 1 - 1/den` with `den ≤ 400`, while the interval (length `> a`) contains a
  multiple of a power of two exceeding half its length, which divides `den` (2-adic valuation).
  Finitely many solutions; proved in the companion step.
* H2, `b ≥ 2.7 a`: the open regime, where solutions must have `b/a` close to `e^n`.
-/

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1_H2_R1

/-- Finitely many solutions with `2a ≤ b` and `10 b < 27 a`. -/
def H1 : Prop :=
  Set.Finite {I : ℕ+ × ℕ+ | I.1 ≤ I.2 ∧ 2 * I.1 ≤ I.2 ∧ 10 * I.2 < 27 * I.1 ∧
    let r := ∑ i ∈ Set.Icc I.1 I.2, (i⁻¹ : ℚ)
    (r.den : ℤ) ∣ r.num + 1}

/-- Finitely many solutions with `27 a ≤ 10 b` (the open regime). -/
def H2 : Prop :=
  Set.Finite {I : ℕ+ × ℕ+ | I.1 ≤ I.2 ∧ 27 * I.1 ≤ 10 * I.2 ∧
    let r := ∑ i ∈ Set.Icc I.1 I.2, (i⁻¹ : ℚ)
    (r.den : ℤ) ∣ r.num + 1}

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro I ⟨hle, h2a, hd⟩
  rcases lt_or_ge (10 * I.2) (27 * I.1) with h | h
  · exact Or.inl ⟨hle, h2a, h, hd⟩
  · exact Or.inr ⟨hle, h, hd⟩

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1_H2_R1
