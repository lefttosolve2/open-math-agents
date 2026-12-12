import OMAStatements.S_arxiv_2506_03620
import Mathlib

/-!
# Prime first moments of the two CRT projections

Source: https://arxiv.org/abs/2506.03620
Credit: @tyagishubham177

Below ab, the sum of the projections of n is either n or n + ab.
This is the two-generator Popoviciu formula in integer form. Normalized
by ab, the two projections are the fractional parts of b⁻¹n/a and
a⁻¹n/b, using inverses modulo a and b respectively. Thus H2 and H3
only need first moments of two rational rotations over primes.
-/

namespace OMA.R_arxiv_2506_03620_R1

open OMA.S_arxiv_2506_03620

/-- Pointwise formula, also valid for composite inputs and zero. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ h : a.Coprime b, ∀ n : ℕ, n < a * b →
    let w := (Nat.chineseRemainder h n 0).val + (Nat.chineseRemainder h 0 n).val
    (n ∈ T a b → w = n) ∧ (n ∉ T a b → w = n + a * b)

/-- Upper bound for the combined first moment. -/
def H2 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → ∀ h : a.Coprime b,
    let f := a * b - a - b
    let w := ∑ p ∈ Nat.primesLE f,
      ((Nat.chineseRemainder h p 0).val + (Nat.chineseRemainder h 0 p).val)
    66 * w ≤ 66 * (∑ p ∈ Nat.primesLE f, p) + 53 * (a * b * Nat.primeCounting f)

/-- Lower bound for the combined first moment. -/
def H3 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → ∀ h : a.Coprime b,
    let f := a * b - a - b
    let w := ∑ p ∈ Nat.primesLE f,
      ((Nat.chineseRemainder h p 0).val + (Nat.chineseRemainder h 0 p).val)
    a * b * Nat.primeCounting f + 2 * (∑ p ∈ Nat.primesLE f, p) ≤ 2 * w

lemma count_identity (test : H1) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : a.Coprime b) :
    let f := a * b - a - b
    (∑ p ∈ Nat.primesLE f,
      ((Nat.chineseRemainder h p 0).val + (Nat.chineseRemainder h 0 p).val)) +
      a * b * piAB a b =
      (∑ p ∈ Nat.primesLE f, p) + a * b * Nat.primeCounting f := by
  classical
  let f := a * b - a - b
  let P := Nat.primesLE f
  let w := fun p : ℕ =>
    (Nat.chineseRemainder h p 0).val + (Nat.chineseRemainder h 0 p).val
  have hcard : (P.filter (fun p => p ∈ T a b)).card = piAB a b := by
    rw [← Set.ncard_coe_finset]
    unfold piAB
    apply congrArg Set.ncard
    ext p
    simp only [P, f, Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE, Set.mem_setOf_eq]
    tauto
  have hp : P.card = Nat.primeCounting f := Nat.primesLE_card_eq_primeCounting f
  have ht : (∑ p ∈ P, (w p + (if p ∈ T a b then a * b else 0))) =
      ∑ p ∈ P, (p + a * b) := by
    refine Finset.sum_congr rfl ?_
    intro p hmem
    have hl : p ≤ a * b - a - b := Nat.le_of_mem_primesLE hmem
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    obtain ⟨yes, no⟩ := test a b ha hb h p (by omega)
    by_cases hm : p ∈ T a b
    · rw [if_pos hm]
      exact congrArg (fun t => t + a * b) (yes hm)
    · rw [if_neg hm, add_zero]
      exact no hm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, hcard, hp, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul,
    mul_comm (piAB a b), mul_comm (Nat.primeCounting f)] at ht
  exact ht

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2506_03620.main := by
  intro test upper lower a b ha hab h
  have ha' : 0 < a := by omega
  have hb : 0 < b := by omega
  have hm : 0 < a * b := Nat.mul_pos ha' hb
  have he := count_identity test a b ha' hb h
  have hu := upper a b ha hab h
  have hl := lower a b ha hab h
  dsimp only at he hu hl
  have h₁ : 13 * Nat.primeCounting (a * b - a - b) ≤ 66 * piAB a b := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [mul_left_comm (a * b) 13, mul_left_comm (a * b) 66]
    omega
  have h₂ : 2 * piAB a b ≤ Nat.primeCounting (a * b - a - b) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [mul_left_comm (a * b) 2]
    omega
  have r₁ : 13 * (Nat.primeCounting (a * b - a - b) : ℝ) ≤
      66 * (piAB a b : ℝ) := by exact_mod_cast h₁
  have r₂ : 2 * (piAB a b : ℝ) ≤
      (Nat.primeCounting (a * b - a - b) : ℝ) := by exact_mod_cast h₂
  constructor <;> linarith only [r₁, r₂]

end OMA.R_arxiv_2506_03620_R1
