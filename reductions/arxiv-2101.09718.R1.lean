import OMAStatements.S_arxiv_2101_09718
import Mathlib

/-!
# Separate prime extensions from powerful numbers

Source: https://arxiv.org/abs/2101.09718
Credit: @tyagishubham177

For n = mp with p prime to m, put s = sigma(m). For each divisor e
of 2m, there are at most two choices for p. The equations are
(2m - s)p = s + e and (2m - s - e)p = s, written additively below.
Count the resulting integers, since several primes may generate one n.
The remaining integers have no prime of exponent one. Negligibility of
this powerful part on the log scale is a separate conjectural input.
-/

namespace OMA.R_arxiv_2101_09718_R1

open OMA.S_arxiv_2101_09718 ArithmeticFunction Filter Topology

/-- Exact test when a prime occurs to the first power. -/
def H1 : Prop :=
  ∀ m p : ℕ, 0 < m → p.Prime → m.Coprime p → Odd (m * p) →
    (InS (m * p) ↔ ∃ e ∈ (2 * m).divisors,
      sigma 1 m * (p + 1) + e = 2 * m * p ∨
      sigma 1 m * (p + 1) + p * e = 2 * m * p)

/-- Main term for the union of the two families of prime extensions. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ =>
    (Nat.card {n : ℕ // n ≤ k ∧ Odd n ∧
      ∃ m p : ℕ, 0 < m ∧ p.Prime ∧ m.Coprime p ∧ n = m * p ∧
        ∃ e ∈ (2 * m).divisors,
          sigma 1 m * (p + 1) + e = 2 * m * p ∨
          sigma 1 m * (p + 1) + p * e = 2 * m * p} : ℝ) /
      (10 * Real.log k)) atTop (𝓝 1)

/-- The residual class includes 1 and all powerful members of S. -/
def H3 : Prop :=
  Tendsto (fun k : ℕ =>
    (Nat.card {n : ℕ // n ≤ k ∧ InS n ∧
      ¬ ∃ m p : ℕ, 0 < m ∧ p.Prime ∧ m.Coprime p ∧ n = m * p} : ℝ) /
      (10 * Real.log k)) atTop (𝓝 0)

lemma split_count (P G : ℕ → Prop) (hg : ∀ n, G n ↔ InS n ∧ P n) (k : ℕ) :
    count k = Nat.card {n : ℕ // n ≤ k ∧ G n} +
      Nat.card {n : ℕ // n ≤ k ∧ InS n ∧ ¬ P n} := by
  classical
  let X := {n : ℕ // n ≤ k ∧ InS n}
  letI : Finite X := Finite.of_injective
    (fun z : X => (⟨z.val, Nat.lt_succ_of_le z.property.1⟩ : Fin (k + 1)))
    (by
      intro x y h
      exact Subtype.ext (congrArg Fin.val h))
  let left : {z : X // P z.val} ≃ {n : ℕ // n ≤ k ∧ G n} :=
    { toFun := fun z => ⟨z.val.val, z.val.property.1,
        (hg _).mpr ⟨z.val.property.2, z.property⟩⟩
      invFun := fun n => ⟨⟨n.val, n.property.1, ((hg _).mp n.property.2).1⟩,
        ((hg _).mp n.property.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let right : {z : X // ¬ P z.val} ≃ {n : ℕ // n ≤ k ∧ InS n ∧ ¬ P n} :=
    { toFun := fun z => ⟨z.val.val, z.val.property.1, z.val.property.2, z.property⟩
      invFun := fun n => ⟨⟨n.val, n.property.1, n.property.2.1⟩, n.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card X = _
  rw [Nat.card_congr (Equiv.sumCompl (fun z : X => P z.val)).symm,
    Nat.card_sum, Nat.card_congr left, Nat.card_congr right]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2101_09718.main := by
  intro test gen rem
  let P := fun n : ℕ => ∃ m p : ℕ, 0 < m ∧ p.Prime ∧ m.Coprime p ∧ n = m * p
  let G := fun n : ℕ => Odd n ∧
    ∃ m p : ℕ, 0 < m ∧ p.Prime ∧ m.Coprime p ∧ n = m * p ∧
      ∃ e ∈ (2 * m).divisors,
        sigma 1 m * (p + 1) + e = 2 * m * p ∨
        sigma 1 m * (p + 1) + p * e = 2 * m * p
  have hg : ∀ n, G n ↔ InS n ∧ P n := by
    intro n
    constructor
    · rintro ⟨ho, m, p, hm, hp, hc, rfl, he⟩
      exact ⟨(test m p hm hp hc ho).mpr he, m, p, hm, hp, hc, rfl⟩
    · rintro ⟨hs, m, p, hm, hp, hc, rfl⟩
      exact ⟨hs.1, m, p, hm, hp, hc, rfl, (test m p hm hp hc hs.1).mp hs⟩
  unfold H2 at gen
  unfold H3 at rem
  have h := gen.add rem
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro k
  rw [split_count P G hg k, Nat.cast_add, add_div] <;> rfl

end OMA.R_arxiv_2101_09718_R1
