import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R1
import Mathlib

-- Proof of Erdos101.erdos_101.R11.H2.R2.H2.R1.H1
-- Credit: @joffewilliam

/-!
# Proof of Complete-Quadruple Minimum-Degree Core Peeling in `ℂ` (`R11.H2.R2.H2.R1.H1`)

Original proof of `OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R1.H1`:

Set threshold `τ = (η / 2) * |Z|`. By strong induction on `|A|` over subsets `A ⊆ Z` and `M ⊆ Q`
preserving `∀ F ∈ M, F ⊆ A` and the linear deletion budget
`(Q.card : ℝ) - (M.card : ℝ) ≤ τ * ((Z.card : ℝ) - (A.card : ℝ))`, iteratively delete any point
`z₀ ∈ A` of `M`-degree strictly below `τ` together with every quadruple `F ∈ M` containing `z₀`.
At termination, `∀ z ∈ Z', τ ≤ deg_{Q'}(z)`, `∀ F ∈ Q', F ⊆ Z' ∧ F.card = 4`,
`(η / 2) * |Z|^2 ≤ |Q'|`, and `complex_pair_packing` gives `12 * |Q'| ≤ |Z'|^2`, yielding
`6 * η * |Z|^2 ≤ |Z'|^2`.
-/

namespace OMA.Proof_Erdos101_R11_H2_R2_H2_R1_H1

open Finset
open scoped BigOperators Classical

lemma peel_complex_ind (Z : Finset ℂ) (Q : Finset (Finset ℂ)) (τ : ℝ) :
    ∀ m : ℕ, ∀ (A : Finset ℂ) (M : Finset (Finset ℂ)),
      A.card = m → A ⊆ Z → M ⊆ Q →
      (∀ F ∈ M, F ⊆ A) →
      (Q.card : ℝ) - (M.card : ℝ) ≤ τ * ((Z.card : ℝ) - (A.card : ℝ)) →
      ∃ (Z' : Finset ℂ) (Q' : Finset (Finset ℂ)),
        Z' ⊆ A ∧ Q' ⊆ M ∧
        (∀ F ∈ Q', F ⊆ Z') ∧
        (Q.card : ℝ) - (Q'.card : ℝ) ≤ τ * ((Z.card : ℝ) - (Z'.card : ℝ)) ∧
        ∀ z ∈ Z', τ ≤ ((Q'.filter (fun F => z ∈ F)).card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAZ hMQ hsub hinv
    by_cases hlow : ∃ z ∈ A, ((M.filter (fun F => z ∈ F)).card : ℝ) < τ
    · obtain ⟨z₀, hz₀, hlt⟩ := hlow
      set A' := A.erase z₀
      set M' := M.filter (fun F => z₀ ∉ F)
      have hdrop : A'.card + 1 = A.card := Finset.card_erase_add_one hz₀
      have hm' : A'.card < m := by omega
      have hsplit : (M.filter (fun F => z₀ ∈ F)).card + M'.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M) (p := fun F => z₀ ∈ F)
      have hsplitR : ((M.filter (fun F => z₀ ∈ F)).card : ℝ) + (M'.card : ℝ) = (M.card : ℝ) := by
        exact_mod_cast hsplit
      have hdropR : (A'.card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hdrop
      have hinv' : (Q.card : ℝ) - (M'.card : ℝ) ≤ τ * ((Z.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv; linarith
      have hsub' : ∀ F ∈ M', F ⊆ A' := by
        intro F hF w hw
        obtain ⟨hFM, hz₀_not⟩ := Finset.mem_filter.mp hF
        exact Finset.mem_erase.mpr ⟨fun h => hz₀_not (h ▸ hw), hsub F hFM hw⟩
      obtain ⟨Z', Q', hZ'A, hQ'M, hZ'sub, hZ'inv, hdeg⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset z₀ A).trans hAZ)
          ((Finset.filter_subset _ M).trans hMQ) hsub' hinv'
      exact ⟨Z', Q', hZ'A.trans (Finset.erase_subset z₀ A),
        hQ'M.trans (Finset.filter_subset _ M), hZ'sub, hZ'inv, hdeg⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, hsub, hinv, hlow⟩

end OMA.Proof_Erdos101_R11_H2_R2_H2_R1_H1

open Finset OMA.Proof_Erdos101_R11_H2_R2_H2_R1_H1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R1.H1 := by
  intro η hη _ Z Q hQ4 hc4 hQge
  set τ : ℝ := (η / 2) * (Z.card : ℝ)
  have hinv0 : (Q.card : ℝ) - (Q.card : ℝ) ≤ τ * ((Z.card : ℝ) - (Z.card : ℝ)) := by simp
  obtain ⟨Z', Q', hZ'Z, hQ'Q, hQ'sub, hinv', hdeg'⟩ :=
    peel_complex_ind Z Q τ Z.card Z Q rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun F hF => (hQ4 F hF).1) hinv0
  have hQ'4 : ∀ F ∈ Q', F ⊆ Z' ∧ F.card = 4 :=
    fun F hF => ⟨hQ'sub F hF, (hQ4 F (hQ'Q hF)).2⟩
  have hQ'ge : (η / 2) * (Z.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ τ := by dsimp only [τ]; positivity
    have hprod_nn : (0 : ℝ) ≤ τ * (Z'.card : ℝ) := mul_nonneg hτnn (Nat.cast_nonneg _)
    dsimp only [τ] at hinv' hprod_nn
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R1.complex_pair_packing hQ'4
    (fun F1 hF1 F2 hF2 => hc4 F1 (hQ'Q hF1) F2 (hQ'Q hF2))
  have hpack_sq : 12 * Q'.card ≤ Z'.card ^ 2 := by
    rw [sq]
    exact hpack.trans (Nat.mul_le_mul_left Z'.card (Nat.sub_le Z'.card 1))
  have hpackR : (12 : ℝ) * (Q'.card : ℝ) ≤ (Z'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hZ'sq : (6 * η) * (Z.card : ℝ) ^ 2 ≤ (Z'.card : ℝ) ^ 2 := by linarith
  exact ⟨Z', Q', hZ'Z, hQ'Q, hQ'4, hQ'ge, hZ'sq, hdeg'⟩
