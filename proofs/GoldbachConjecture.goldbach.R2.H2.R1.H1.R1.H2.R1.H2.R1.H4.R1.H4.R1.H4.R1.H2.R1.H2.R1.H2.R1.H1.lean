import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `GoldbachConjecture.goldbach...H4.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves that for all `D ≥ 23`,
`2 * ∏_{p ∈ (Nat.primesLE D).erase 2} (1 - 1 / ((p - 1)²)) ≤ 27 / 20`
by monotonicity of partial products with factors in `[0, 1]` over the finite odd-prime core
`{3, 5, 7, 11, 13, 17, 19, 23} ⊆ (Nat.primesLE D).erase 2`.
-/

section
open Finset
open scoped BigOperators

private lemma prod_le_of_subset_le_one {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) :
    (∏ x ∈ t, f x) ≤ ∏ x ∈ s, f x := by
  classical
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs_nn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (hst hx)
  have hdiff_le1 : ∏ x ∈ t \ s, f x ≤ 1 := by
    refine Finset.prod_le_one (fun x hx => h0 x (Finset.mem_sdiff.mp hx).1) ?_
    intro x hx
    exact h1 x (Finset.mem_sdiff.mp hx).1
  nlinarith

end

open Finset in
open scoped BigOperators in
theorem OMA.solution :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D hD
  let P8 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}
  let PD : Finset ℕ := (Nat.primesLE D).erase 2
  let f (p : ℕ) : ℝ := 1 - 1 / (((p : ℝ) - 1) ^ 2)
  have hSub : P8 ⊆ PD := by
    intro p hp
    simp only [P8, PD, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      Nat.mem_primesLE] at hp ⊢
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, by omega, by decide⟩
  have hf0 : ∀ p ∈ PD, 0 ≤ f p := by
    intro p hp
    simp only [PD, Finset.mem_erase, Nat.mem_primesLE] at hp
    have hp3 : 3 ≤ p := by have := hp.2.2.two_le; omega
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
    dsimp [f]; linarith
  have hf1 : ∀ p ∈ PD, f p ≤ 1 := by
    intro p _hp
    have hpos : 0 ≤ 1 / (((p : ℝ) - 1) ^ 2) := by positivity
    dsimp [f]; linarith
  have hProdLe : (∏ p ∈ PD, f p) ≤ ∏ p ∈ P8, f p :=
    prod_le_of_subset_le_one hSub hf0 hf1
  have hNum : 2 * (∏ p ∈ P8, f p) ≤ 27 / 20 := by
    dsimp [P8, f]
    norm_num
  linarith
