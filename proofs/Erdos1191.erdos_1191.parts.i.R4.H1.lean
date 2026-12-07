import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R4
import Mathlib

/-!
# Proof of Erdos1191.erdos_1191.parts.i.R4.H1

Proves the positive enumeration bridge for infinite Sidon sets `A ⊆ ℕ`:
1. `Apos = A ∩ Set.Ici 1` is infinite (since `A \ Apos ⊆ {0}` is finite).
2. `a := Nat.nth (· ∈ Apos)` is strictly monotone (`Nat.nth_strictMono`), satisfies
   `a 0 ∈ Apos` (hence `1 ≤ a 0`), and `Set.range a = Apos` (`Nat.range_nth_of_infinite`).
3. Distinct positive differences follow directly from `IsSidon A`: if `i < j`, `i' < j'`,
   and `a j - a i = a j' - a i'`, then `a j + a i' = a j' + a i`, so `IsSidon A` gives
   `(a j = a j' ∧ a i' = a i)` or `(a j = a i ∧ a i' = a j')`; the second is impossible
   since `a i < a j`, and the first gives `i = i' ∧ j = j'` by injectivity of `a`.
4. Counting bound: every `x ∈ A ∩ Set.Icc 1 (a m - 1)` lies in `Apos = Set.range a`
   with `x < a m`, hence `x = a i` for some `i < m` (`i ∈ Finset.range m`), yielding
   `(A ∩ Set.Icc 1 (a m - 1)).ncard ≤ ((Finset.range m).image a).card ≤ m`.
-/

open Finset Set

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R4.H1 := by
  unfold OMA.R_Erdos1191_erdos_1191_parts_i_R4.H1
  intro A hAinf hAsid
  let Apos : Set ℕ := A ∩ Set.Ici 1
  have hApos_inf : Apos.Infinite := by
    have hdiff : A \ Apos ⊆ {0} := by
      intro x hx
      have hx_not : ¬ (1 ≤ x) := fun h1 => hx.2 ⟨hx.1, h1⟩
      simp only [Set.mem_singleton_iff]
      omega
    exact hAinf.diff ((Set.finite_singleton 0).subset hdiff) |> fun h =>
      h.mono (by intro x hx; exact by_contra fun hnot => hx.2 ⟨hx.1, hnot⟩)
  let a : ℕ → ℕ := Nat.nth (· ∈ Apos)
  have ha_mono : StrictMono a := Nat.nth_strictMono hApos_inf
  have ha_mem : ∀ k : ℕ, a k ∈ Apos := fun k => Nat.nth_mem_of_infinite hApos_inf k
  have ha0 : 1 ≤ a 0 := (ha_mem 0).2
  have ha_range : Set.range a = Apos := Nat.range_nth_of_infinite hApos_inf
  refine ⟨a, ha_mono, ha0, ?_, ?_⟩
  · -- Distinct positive differences from `IsSidon A`.
    intro i j i' j' hij hij' hdeq
    have hlt : a i < a j := ha_mono hij
    have hlt' : a i' < a j' := ha_mono hij'
    have hsum : a j + a i' = a j' + a i := by omega
    rcases hAsid (a j) (ha_mem j).1 (a j') (ha_mem j').1 (a i') (ha_mem i').1 (a i) (ha_mem i).1
        hsum with ⟨hjj, hii⟩ | ⟨hji, _⟩
    · exact ⟨ha_mono.injective hii.symm, ha_mono.injective hjj⟩
    · omega
  · -- Counting bound: `(A ∩ Set.Icc 1 (a m - 1)).ncard ≤ m`.
    intro m _hm
    let S : Finset ℕ := (Finset.range m).image a
    have hsub : A ∩ Set.Icc 1 (a m - 1) ⊆ (S : Set ℕ) := by
      intro x hx
      have hx_pos : x ∈ Apos := ⟨hx.1, hx.2.1⟩
      rw [← ha_range] at hx_pos
      obtain ⟨i, rfl⟩ := hx_pos
      have ham_pos : 1 ≤ a m := ha0.trans (ha_mono.monotone (Nat.zero_le m))
      have hai_lt : a i < a m := by have := hx.2.2; omega
      have hi_lt : i < m := ha_mono.lt_iff_lt.mp hai_lt
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_range.mpr hi_lt))
    calc (A ∩ Set.Icc 1 (a m - 1)).ncard
        ≤ (S : Set ℕ).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
