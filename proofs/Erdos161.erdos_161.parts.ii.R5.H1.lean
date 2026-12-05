import OMAReductions.R_Erdos161_erdos_161_parts_ii_R5

-- Proof of Erdos161.erdos_161.parts.ii.R5.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos161.erdos_161.parts.ii.R5.H1`

Proves that `Hypergraph.balancedColoringThreshold n t α ≤ n + 1` (since `n + 1` vacuously
satisfies the subset threshold on `Fin n`) and that `α ↦ Hypergraph.balancedColoringThreshold n t α`
is monotone on `ℝ` via `Nat.sInf_le` / `csInf_le_csInf`.
-/

namespace OMA.P_Erdos161_erdos_161_parts_ii_R5_H1

lemma threshold_set_mem_succ (n t : ℕ) (α : ℝ) :
    n + 1 ∈ {m | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
      ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
      0 < count ∧ α * (X.card.choose t : ℝ) ≤ count} := by
  refine ⟨fun _ => false, fun X hX => ?_⟩
  have hle : X.card ≤ n := by
    calc X.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ X)
      _ = n := by simp
  omega

lemma threshold_le_succ (n t : ℕ) (α : ℝ) :
    Hypergraph.balancedColoringThreshold n t α ≤ n + 1 :=
  Nat.sInf_le (threshold_set_mem_succ n t α)

lemma threshold_mono (n t : ℕ) {α β : ℝ} (hαβ : α ≤ β) :
    Hypergraph.balancedColoringThreshold n t α ≤ Hypergraph.balancedColoringThreshold n t β := by
  unfold Hypergraph.balancedColoringThreshold
  apply csInf_le_csInf (OrderBot.bddBelow _) ⟨n + 1, threshold_set_mem_succ n t β⟩
  rintro m ⟨c, hc⟩
  refine ⟨c, fun X hX b => ?_⟩
  obtain ⟨hpos, hβ⟩ := hc X hX b
  refine ⟨hpos, ?_⟩
  exact (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)).trans hβ

end OMA.P_Erdos161_erdos_161_parts_ii_R5_H1

theorem OMA.solution : OMA.R_Erdos161_erdos_161_parts_ii_R5.H1 :=
  ⟨OMA.P_Erdos161_erdos_161_parts_ii_R5_H1.threshold_le_succ,
   fun n t _ _ h => OMA.P_Erdos161_erdos_161_parts_ii_R5_H1.threshold_mono n t h⟩
