import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R6

-- Proof of Erdos40.erdos_40.variants.weaker.R6.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos40.erdos_40.variants.weaker.R6.H1`

Proves for every `A : Set ℕ` the exact equivalence:
`limsup (fun N => (sumRep A N : ℕ∞)) atTop = ⊤ ↔ ∀ K, ∃ n, K ≤ #{a ≤ n | a ∈ A ∧ n - a ∈ A ∧ 2 * a ≤ n}`.
Uses the exact two-sided comparison `unordered(A, n) ≤ sumRep A n ≤ 2 * unordered(A, n)`
together with `sumRep A n ≤ n + 1` (so unboundedness automatically yields arbitrarily large `n`).
-/

namespace OMA.P_Erdos40_erdos_40_variants_weaker_R6_H1

open AdditiveCombinatorics Filter Finset
open scoped Classical

lemma sumRep_eq_filter_range (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card := by
  rw [AdditiveCombinatorics.sumRep_def, Finset.Nat.antidiagonal_eq_map, Finset.filter_map,
    Finset.card_map]
  rfl

lemma unordered_le_sumRep (A : Set ℕ) (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ 2 * a ≤ n)).card ≤
      sumRep A n := by
  rw [sumRep_eq_filter_range]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨h1, h2, h3, _⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩

lemma sumRep_le_two_mul_unordered (A : Set ℕ) (n : ℕ) :
    sumRep A n ≤
      2 * ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ 2 * a ≤ n)).card := by
  rw [sumRep_eq_filter_range]
  let S := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ 2 * a ≤ n)
  let T := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)
  have hsub : T ⊆ S ∪ S.image (fun a => n - a) := by
    intro a ha
    obtain ⟨ha_rng, haA, hnaA⟩ := Finset.mem_filter.mp ha
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_rng)
    by_cases hle : 2 * a ≤ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_rng, haA, hnaA, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n - a, ?_, by omega⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnaA, ?_, by omega⟩
      have : n - (n - a) = a := by omega
      rwa [this]
  calc T.card ≤ (S ∪ S.image (fun a => n - a)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun a => n - a)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by omega

lemma sumRep_le_succ (A : Set ℕ) (n : ℕ) : sumRep A n ≤ n + 1 := by
  rw [sumRep_eq_filter_range]
  calc ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card
      ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range (n + 1)

end OMA.P_Erdos40_erdos_40_variants_weaker_R6_H1

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R6.H1 := by
  intro A
  classical
  constructor
  · intro htop K
    have hgt : ((2 * K : ℕ) : ℕ∞) < Filter.limsup (fun N : ℕ => (AdditiveCombinatorics.sumRep A N : ℕ∞)) Filter.atTop := by
      rw [htop]
      exact WithTop.coe_lt_top (2 * K)
    have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hgt
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hfreq 0
    have hn_nat : 2 * K < AdditiveCombinatorics.sumRep A n := by exact_mod_cast hn
    have hbd := OMA.P_Erdos40_erdos_40_variants_weaker_R6_H1.sumRep_le_two_mul_unordered A n
    exact ⟨n, by omega⟩
  · intro hunb
    rw [eq_top_iff]
    refine le_of_forall_lt fun x hx => ?_
    cases x with
    | top => exact absurd rfl hx.ne
    | coe k =>
      have hfreq : ∃ᶠ n : ℕ in Filter.atTop, ((k + 1 : ℕ) : ℕ∞) ≤ (AdditiveCombinatorics.sumRep A n : ℕ∞) := by
        rw [Filter.frequently_atTop]
        intro M
        obtain ⟨n, hn⟩ := hunb (max (k + 1) (M + 1))
        have hle1 := OMA.P_Erdos40_erdos_40_variants_weaker_R6_H1.unordered_le_sumRep A n
        have hle2 := OMA.P_Erdos40_erdos_40_variants_weaker_R6_H1.sumRep_le_succ A n
        have hnM : M ≤ n := by omega
        have hnk : k + 1 ≤ AdditiveCombinatorics.sumRep A n := by omega
        exact ⟨n, hnM, by exact_mod_cast hnk⟩
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤
          Filter.limsup (fun N : ℕ => (AdditiveCombinatorics.sumRep A N : ℕ∞)) Filter.atTop :=
        Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
      have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
      exact lt_of_lt_of_le hlt hge
