import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H2_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R6.H2.R2.H2.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of Iterative Minimum-Degree Core Peeling on Dual Line Families (`R6.H2.R2.H2.R1.H1`)

Original proof of `OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R2.H1`:

With threshold `τ = (c / 2) * |S|`, strong induction on `|A|` over subsets `A ⊆ S` and `M ⊆ Q`
preserving complete 4-line incidences `S.filter (inc · q) ⊆ A` and the deletion budget
`|Q| - |M| ≤ τ * (|S| - |A|)` yields a minimum-degree core `(S', Q')` with `(c / 2) * |S|^2 ≤ |Q'|`,
`∀ q ∈ Q', (S'.filter (inc · q)).card = 4`, and `∀ a ∈ S', τ ≤ deg_{Q'}(a)`. Applying
`dual_curve_pair_packing` gives `12 * |Q'| ≤ |S'|^2`, whence `6 * c * |S|^2 ≤ |S'|^2`.
-/

namespace OMA.Proof_Erdos101_R6_H2_R2_H2_R2_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma peel_dual_curve_ind (S Q : Finset ℝ²) (τ : ℝ) :
    ∀ m : ℕ, ∀ (A M : Finset ℝ²),
      A.card = m → A ⊆ S → M ⊆ Q →
      (∀ q ∈ M, S.filter (fun a => q 1 = a 0 * q 0 - a 1) ⊆ A) →
      (Q.card : ℝ) - (M.card : ℝ) ≤ τ * ((S.card : ℝ) - (A.card : ℝ)) →
      ∃ (S' Q' : Finset ℝ²), S' ⊆ A ∧ Q' ⊆ M ∧
        (∀ q ∈ Q', S.filter (fun a => q 1 = a 0 * q 0 - a 1) ⊆ S') ∧
        (Q.card : ℝ) - (Q'.card : ℝ) ≤ τ * ((S.card : ℝ) - (S'.card : ℝ)) ∧
        ∀ a ∈ S', τ ≤ ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAS hMQ htr hinv
    by_cases hlow : ∃ a ∈ A, ((M.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) < τ
    · obtain ⟨a₀, ha₀, hlt⟩ := hlow
      set A' := A.erase a₀
      set M' := M.filter (fun q => ¬ (q 1 = a₀ 0 * q 0 - a₀ 1))
      have hdrop : A'.card + 1 = A.card := Finset.card_erase_add_one ha₀
      have hm' : A'.card < m := by omega
      have hsplit : (M.filter (fun q => q 1 = a₀ 0 * q 0 - a₀ 1)).card + M'.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M) (p := fun q => q 1 = a₀ 0 * q 0 - a₀ 1)
      have hsplitR : ((M.filter (fun q => q 1 = a₀ 0 * q 0 - a₀ 1)).card : ℝ) + (M'.card : ℝ) = (M.card : ℝ) := by
        exact_mod_cast hsplit
      have hdropR : (A'.card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hdrop
      have hinv' : (Q.card : ℝ) - (M'.card : ℝ) ≤ τ * ((S.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv; linarith
      have htr' : ∀ q ∈ M', S.filter (fun a => q 1 = a 0 * q 0 - a 1) ⊆ A' := by
        intro q hq a ha
        obtain ⟨hqM, hnot⟩ := Finset.mem_filter.mp hq
        have haq : q 1 = a 0 * q 0 - a 1 := (Finset.mem_filter.mp ha).2
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ haq), htr q hqM ha⟩
      obtain ⟨S', Q', hS'A, hQ'M, htrf, hinvf, hdegf⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset a₀ A).trans hAS)
          ((Finset.filter_subset _ M).trans hMQ) htr' hinv'
      exact ⟨S', Q', hS'A.trans (Finset.erase_subset a₀ A),
        hQ'M.trans (Finset.filter_subset _ M), htrf, hinvf, hdegf⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, htr, hinv, hlow⟩

end OMA.Proof_Erdos101_R6_H2_R2_H2_R2_H1

open EuclideanGeometry Finset OMA.Proof_Erdos101_R6_H2_R2_H2_R2_H1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R2.H1 := by
  intro c hc _ S Q hQ4 hQge
  dsimp only at *
  set τ : ℝ := (c / 2) * (S.card : ℝ)
  have hinv0 : (Q.card : ℝ) - (Q.card : ℝ) ≤ τ * ((S.card : ℝ) - (S.card : ℝ)) := by simp
  obtain ⟨S', Q', hS'S, hQ'Q, htr, hinv', hdeg'⟩ :=
    peel_dual_curve_ind S Q τ S.card S Q rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun _ _ => Finset.filter_subset _ S) hinv0
  have hQ'4 : ∀ q ∈ Q', (S'.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    intro q hq
    have heq : S'.filter (fun a => q 1 = a 0 * q 0 - a 1) = S.filter (fun a => q 1 = a 0 * q 0 - a 1) := by
      ext a; simp only [Finset.mem_filter]
      exact ⟨fun ⟨ha', hinc⟩ => ⟨hS'S ha', hinc⟩,
        fun ⟨ha, hinc⟩ => ⟨htr q hq (Finset.mem_filter.mpr ⟨ha, hinc⟩), hinc⟩⟩
    rw [heq]; exact hQ4 q (hQ'Q hq)
  have hQ'ge : (c / 2) * (S.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ τ := by dsimp only [τ]; positivity
    have hprod_nn : (0 : ℝ) ≤ τ * (S'.card : ℝ) := mul_nonneg hτnn (Nat.cast_nonneg _)
    dsimp only [τ] at hinv' hprod_nn
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R2.dual_curve_pair_packing hQ'4
  have hpack_sq : 12 * Q'.card ≤ S'.card ^ 2 := by
    rw [sq]
    exact hpack.trans (Nat.mul_le_mul_left S'.card (Nat.sub_le S'.card 1))
  have hpackR : (12 : ℝ) * (Q'.card : ℝ) ≤ (S'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hS'sq : (6 * c) * (S.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 := by linarith
  exact ⟨S', Q', hS'S, hQ'Q, hQ'4, hQ'ge, hS'sq, hdeg'⟩
