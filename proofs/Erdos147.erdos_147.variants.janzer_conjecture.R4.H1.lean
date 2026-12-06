import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R4

-- Proof of Erdos147.erdos_147.variants.janzer_conjecture.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos147.erdos_147.variants.janzer_conjecture.R4.H1`

Proves:
1. Any nonempty `r`-regular graph on `Fin q` has `r + 1 ≤ q` (via `neighborFinset ⊆ univ.erase v`).
2. Rational-slack `=O[atTop]` bridge from `H`-free edge bounds on `SimpleGraph (Fin n)` to
   `(extremalNumber n H : ℝ) =O[atTop] n ^ (2 - 2/r + ε)` via `SimpleGraph.extremalNumber_le_iff_of_nonneg`
   and `Real.rpow_le_rpow_of_exponent_le`.
-/

namespace OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R4_H1

open Filter Asymptotics SimpleGraph
open scoped Classical

lemma regular_order_ge (q r : ℕ) (H : SimpleGraph (Fin q)) (hq : 0 < q)
    (hreg : H.IsRegularOfDegree r) : r + 1 ≤ q := by
  let v : Fin q := ⟨0, hq⟩
  have hdeg : (H.neighborFinset v).card = r := hreg v
  have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    exact ⟨(H.ne_of_adj ((H.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
  have hle : (H.neighborFinset v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
  rw [hdeg, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
  omega

lemma bigO_bridge (q r k N₀ : ℕ) (H : SimpleGraph (Fin q)) (C ε : ℝ)
    (hk : 0 < k) (hC : 0 ≤ C) (hε : 1 / (k : ℝ) ≤ ε)
    (hbd : ∀ n ≥ N₀, ∀ G : SimpleGraph (Fin n), H.Free G →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_atTop.mpr ⟨max N₀ 1, fun n hn => ?_⟩⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hpow_nonneg₁ : 0 ≤ (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ)) := by positivity
  have hpow_nonneg₂ : 0 ≤ (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow_nonneg₂]
  have hex_le' : (extremalNumber (Fintype.card (Fin n)) H : ℝ) ≤
      C * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ)) := by
    rw [SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin n) H (mul_nonneg hC hpow_nonneg₁)]
    intro G _ hfree
    exact le_of_eq_of_le (by congr 1; congr 1; ext e; simp) (hbd n hnN G hfree)
  have hex_le : (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ)) := by
    simpa [Fintype.card_fin] using hex_le'
  have hpow_le :
      (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ)) ≤ (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact hex_le.trans (mul_le_mul_of_nonneg_left hpow_le hC)

end OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R4_H1

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R4.H1 :=
  ⟨OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R4_H1.regular_order_ge,
   OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R4_H1.bigO_bridge⟩
