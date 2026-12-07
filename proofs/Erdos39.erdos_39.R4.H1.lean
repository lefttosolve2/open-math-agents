import OMAReductions.R_Erdos39_erdos_39_R4
import Mathlib

/-!
# Proof of Erdos39.erdos_39.R4.H1

Proves the bridge from strictly increasing positive sequences with distinct positive
differences to infinite Sidon sets and counting-function lower bounds:
1. `Set.range a` is infinite since `a : ℕ → ℕ` is injective (`ha_mono.injective`).
2. `IsSidon (Set.range a)`: given `a i₁ + a i₂ = a j₁ + a j₂`, if `i₁ = j₁` then `i₂ = j₂`;
   if `i₁ < j₁` then `a j₂ < a i₂` (so `j₂ < i₂`) and `a j₁ - a i₁ = a i₂ - a j₂`, whence
   distinct positive differences forces `i₁ = j₂` and `j₁ = i₂`; symmetrically if `j₁ < i₁`.
3. Counting lower bound: if `a k ≤ N`, then for every `i ∈ Finset.range (k + 1)`,
   `1 ≤ a 0 ≤ a i ≤ a k ≤ N`, so `a` maps `range (k + 1)` injectively into
   `(Set.Icc 1 N) ∩ Set.range a`, giving `k + 1 ≤ ((Set.Icc 1 N) ∩ Set.range a).ncard`.
-/

open Finset Set

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R4.H1 := by
  unfold OMA.R_Erdos39_erdos_39_R4.H1
  intro a ha_mono ha0 hdiff
  refine ⟨Set.infinite_range_of_injective ha_mono.injective, ?_, ?_⟩
  · -- Prove `IsSidon (Set.range a)` from distinct positive differences.
    intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
    obtain ⟨i₁, rfl⟩ := hx₁
    obtain ⟨j₁, rfl⟩ := hy₁
    obtain ⟨i₂, rfl⟩ := hx₂
    obtain ⟨j₂, rfl⟩ := hy₂
    rcases lt_trichotomy i₁ j₁ with hlt | rfl | hgt
    · have ha_lt : a i₁ < a j₁ := ha_mono hlt
      have ha_lt2 : a j₂ < a i₂ := by omega
      have hlt2 : j₂ < i₂ := ha_mono.lt_iff_lt.mp ha_lt2
      have hdeq : a j₁ - a i₁ = a i₂ - a j₂ := by omega
      obtain ⟨h1, h2⟩ := hdiff i₁ j₁ j₂ i₂ hlt hlt2 hdeq
      exact Or.inr ⟨congrArg a h1, congrArg a h2.symm⟩
    · have h2 : a i₂ = a j₂ := by omega
      exact Or.inl ⟨rfl, h2⟩
    · have ha_lt : a j₁ < a i₁ := ha_mono hgt
      have ha_lt2 : a i₂ < a j₂ := by omega
      have hlt2 : i₂ < j₂ := ha_mono.lt_iff_lt.mp ha_lt2
      have hdeq : a i₁ - a j₁ = a j₂ - a i₂ := by omega
      obtain ⟨h1, h2⟩ := hdiff j₁ i₁ i₂ j₂ hgt hlt2 hdeq
      exact Or.inr ⟨congrArg a h2, congrArg a h1.symm⟩
  · -- Prove `k + 1 ≤ ((Set.Icc 1 N) ∩ Set.range a).ncard` whenever `a k ≤ N`.
    intro k N hak
    let S : Finset ℕ := (Finset.range (k + 1)).image a
    have hS_sub : (S : Set ℕ) ⊆ Set.Icc 1 N ∩ Set.range a := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine ⟨⟨ha0.trans (ha_mono.monotone (Nat.zero_le i)), (ha_mono.monotone hi_le).trans hak⟩,
        ⟨i, rfl⟩⟩
    have hfin : (Set.Icc 1 N ∩ Set.range a).Finite :=
      (Set.finite_Icc 1 N).inter_of_left _
    have hS_card : S.card = k + 1 := by
      rw [Finset.card_image_of_injective _ ha_mono.injective, Finset.card_range]
    calc k + 1 = S.card := hS_card.symm
      _ = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ (Set.Icc 1 N ∩ Set.range a).ncard := Set.ncard_le_ncard hS_sub hfin
