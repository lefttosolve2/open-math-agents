import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2 of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3
-- Credit: @umarsxlim

/-!
# Erdős 1052: 3-adic mod-9 valuation sharpening for `ω(n)`

Every prime-power component `q = p ^ e` of a unitary perfect number `n` with `q % 3 = 2`
contributes at least `1` to `v₃(1 + q)`, and if `q % 9 = 8` it contributes at least `2`.
Since `∏ (1 + q) = 2 * n` and `v₃(2 * n) = v₃(n)`:

* `H1`: `#{p ∈ n.primeFactors | p ^ e % 3 = 2} + #{p ∈ n.primeFactors | p ^ e % 9 = 8} ≤ v₃(n)`.
* `H2`: relative 3-adic open core bounding `v₃(n) + #{p | p ^ e % 3 ≠ 2}` against
  `K + #{p | p ^ e % 9 = 8}`.

We also verify (`H2_of_bound`) that `H2` follows from the target together with the finiteness
lemma `Erdos1052.erdos_1052.R3.H2.R2.H1`, so `H2` is not stronger than the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2

/-- 3-adic mod-9 counting bound for unitary perfect numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 2)).card +
      (n.primeFactors.filter (fun p => p ^ n.factorization p % 9 = 8)).card ≤
      n.factorization 3

/-- Relative 3-adic open core bounding `v₃(n)` and non-`2 (mod 3)` prime-power components. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 +
      (n.primeFactors.filter (fun p => p ^ n.factorization p % 3 ≠ 2)).card ≤
      K + (n.primeFactors.filter (fun p => p ^ n.factorization p % 9 = 8)).card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H3 := by
  intro h1 h2 _ _
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, fun n hn => ?_⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := n.primeFactors)
    (fun p => p ^ n.factorization p % 3 = 2)
  have h3 := h1 n hn
  have hB := hK n hn
  simp only [ne_eq] at hB
  omega

/-- `H2` follows from the target together with `Erdos1052.erdos_1052.R3.H2.R2.H1`. -/
theorem H2_of_bound (hfin : OMA.R_Erdos1052_erdos_1052_R3_H2_R2.H1)
    (hb : ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K) : H2 := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨F, hF⟩ := (hfin K).exists_finset
  refine ⟨F.sup (fun n => n.factorization 3 + n.primeFactors.card), fun n hn => ?_⟩
  have hmem : n ∈ F := (hF n).mpr ⟨hn, hK n hn⟩
  have hsup := Finset.le_sup (f := fun n => n.factorization 3 + n.primeFactors.card) hmem
  have hfilt : (n.primeFactors.filter (fun p => p ^ n.factorization p % 3 ≠ 2)).card ≤
      n.primeFactors.card := Finset.card_filter_le _ _
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2
