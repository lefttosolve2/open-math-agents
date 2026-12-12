import OMAReductions.R_Constant6a_c6a_upper_bound_improved_R1

/-!
Reduction of `Constant6a.c6a_upper_bound_improved.R1.H2` (`Constant6a.C6a ≠ 1 / 2`):
Separates nonemptiness of the defining set of `Constant6a.C6a` (`H1`, witnessed by `c = 0`)
from existence of a finite union-closed counterexample family `A` in which every element has
strictly less than half frequency (`H2`), proving `C6a ≤ (|A| - 1) / (2 |A|) < 1 / 2`.
-/

open Finset

namespace OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R1

/-- Nonemptiness of the set of admissible uniform lower-bound constants defining `C6a`. -/
def H1 : Prop :=
  {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
    (∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}.Nonempty

/-- Existence of a finite nonempty union-closed family `A ≠ {∅}` where every element lies in
strictly fewer than half of the sets of `A`. -/
def H2 : Prop :=
  ∃ A : Finset (Finset ℕ), A ≠ {∅} ∧ A.Nonempty ∧
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧
    ∀ i : ℕ, 2 * (A.filter fun x => i ∈ x).card < A.card

theorem main : H1 → H2 → OMA.R_Constant6a_c6a_upper_bound_improved_R1.H2 := by
  rintro hne ⟨A, hAne, hAnonempty, hAuc, hfreq⟩
  change Constant6a.C6a ≠ 1 / 2
  unfold Constant6a.C6a
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAnonempty)
  have hle :
      sSup {c : ℝ | ∀ (B : Finset (Finset ℕ)), B ≠ {∅} →
        (∀ᵉ (X ∈ B) (Y ∈ B), X ∪ Y ∈ B) → ∃ i, c * #B ≤ #{x ∈ B | i ∈ x}} ≤
      ((A.card : ℝ) - 1) / (2 * (A.card : ℝ)) := by
    refine csSup_le hne fun c hc => ?_
    obtain ⟨i, hi⟩ := hc A hAne (fun X hX Y hY => hAuc X hX Y hY)
    have hnat : 2 * (A.filter fun x => i ∈ x).card + 1 ≤ A.card := hfreq i
    have hreal : 2 * ((A.filter fun x => i ∈ x).card : ℝ) + 1 ≤ (A.card : ℝ) := by
      exact_mod_cast hnat
    have hmul : c * (2 * (A.card : ℝ)) ≤ (A.card : ℝ) - 1 := by
      nlinarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (A.card : ℝ))).mpr hmul
  have hlt : ((A.card : ℝ) - 1) / (2 * (A.card : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (A.card : ℝ)) (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ne_of_lt (lt_of_le_of_lt hle hlt)

end OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R1
