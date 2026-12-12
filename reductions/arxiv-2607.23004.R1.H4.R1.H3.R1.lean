import OMAReductions.R_arxiv_2607_23004_R1_H4_R1
import Mathlib

/-!
# Reserving missing triples in a family with a frequent element

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2607.23004 (Yang, Sections 3 and 5)
Large-order reference: https://github.com/lixiang90/Erdos272 (Li Xiang)

A pair of positive offsets u < v is unspanned if some multiple of
gcd(u,v) up to v is absent. It then gives a private triple with the
root. The minimum-width argument below leaves the extreme pairs
outside the supply of witnesses used by crooked sets.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R1

open OMA.S_arxiv_2607_23004
open Finset
open scoped Classical

/-- Closure for a wide pair containing an intermediate point. -/
def H1 : Prop :=
  ∀ (T : Finset ℕ) (u v : ℕ), u ∈ T → v ∈ T → 0 < u → 6 * u < v →
    (∃ p ∈ T, u < p ∧ p < v) →
    (∀ x ∈ T, ∀ y ∈ T, 0 < x → x < y → y - x < v - u →
      ∀ i ≤ y, Nat.gcd x y ∣ i → i ∈ T) →
    ∀ i ≤ v, Nat.gcd u v ∣ i → i ∈ T

/-- Near a star use the stronger bound without the linear bonus.
The two images handle either orientation of the interval. -/
def H2 : Prop :=
  ∀ (N : ℕ), 14 ≤ N → ∀ A : Finset (Finset ℕ), IsArithInterFamily N A →
    ∀ c ∈ Icc 1 N, (∃ S ∈ A, c ∉ S) →
    ((A.filter (fun S => c ∉ S)).card ≤ 2 ∨
      ∀ S ∈ A, c ∉ S → 7 * (N - S.card) ≤ N) →
    (∀ S ∈ A, c ∈ S → ∀ T : Finset ℕ,
      T = S.image (fun x => x - c) ∨ T = S.image (fun x => c - x) →
      let bad := fun u v : ℕ => u ∈ T ∧ v ∈ T ∧ 0 < u ∧ u < v ∧
        ¬ (∀ i ≤ v, Nat.gcd u v ∣ i → i ∈ T)
      (∃ u v, bad u v) → ∃ u v, bad u v ∧
        (v ≤ 6 * u ∨ ¬ (∃ p ∈ T, u < p ∧ p < v))) →
    A.card ≤ N.choose 2 + 1

/-- A residual counterexample would have many avoiders at *each* point,
including one missing more than a seventh of the ground set. -/
def H3 : Prop :=
  ∀ (N : ℕ), 14 ≤ N → N < 19227 → ∀ A : Finset (Finset ℕ),
    IsArithInterFamily N A →
    (∀ c ∈ Icc 1 N, 3 ≤ (A.filter (fun S => c ∉ S)).card ∧
      ∃ S ∈ A, c ∉ S ∧ N < 7 * (N - S.card)) →
    A.card ≤ N.choose 2 + 1 + (N - 1) / 4

/-- The upper-bound direction of Li Xiang's large-order theorem. -/
def H4 : Prop :=
  ∀ (N : ℕ), 19227 ≤ N → ∀ A : Finset (Finset ℕ),
    IsArithInterFamily N A → A.card ≤ N.choose 2 + 1 + (N - 1) / 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2607_23004_R1_H4_R1.H3 := by
  intro wide near residual large N hN A hA noRoot
  by_cases high : 19227 ≤ N
  · exact large N high A hA
  by_cases close : ∃ c ∈ Icc 1 N, (A.filter (fun S => c ∉ S)).card ≤ 2 ∨
      ∀ S ∈ A, c ∉ S → 7 * (N - S.card) ≤ N
  · obtain ⟨c, hc, hc'⟩ := close
    have miss : ∃ S ∈ A, c ∉ S := by
      by_contra! h
      exact noRoot ⟨c, h⟩
    apply le_trans _ (Nat.le_add_right (N.choose 2 + 1) ((N - 1) / 4))
    apply near N hN A hA c hc miss hc'
    intro S _ _ T _
    let bad := fun u v : ℕ => u ∈ T ∧ v ∈ T ∧ 0 < u ∧ u < v ∧
      ¬ (∀ i ≤ v, Nat.gcd u v ∣ i → i ∈ T)
    change (∃ u v, bad u v) → ∃ u v, bad u v ∧
      (v ≤ 6 * u ∨ ¬ (∃ p ∈ T, u < p ∧ p < v))
    intro has
    let P := fun w : ℕ => ∃ u v, bad u v ∧ v - u = w
    have existsWidth : ∃ w, P w := by
      obtain ⟨u, v, h⟩ := has
      exact ⟨v - u, u, v, h, rfl⟩
    obtain ⟨u, v, hb, hw⟩ := Nat.find_spec existsWidth
    refine ⟨u, v, hb, ?_⟩
    rcases hb with ⟨hu, hv, hpos, _, hole⟩
    by_cases short : v ≤ 6 * u
    · exact Or.inl short
    right
    intro inside
    apply hole
    apply wide T u v hu hv hpos (lt_of_not_ge short) inside
    intro x hx y hy hpos' hxy hlen
    by_contra h
    rw [hw] at hlen
    exact Nat.find_min existsWidth hlen ⟨x, y, ⟨hx, hy, hpos', hxy, h⟩, rfl⟩
  · apply residual N hN (lt_of_not_ge high) A hA
    intro c hc
    constructor
    · by_contra! h
      exact close ⟨c, hc, Or.inl (by omega)⟩
    · by_contra! h
      exact close ⟨c, hc, Or.inr h⟩

end OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R1
