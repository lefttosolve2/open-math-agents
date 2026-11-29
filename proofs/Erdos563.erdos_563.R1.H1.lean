import OMAReductions.R_Erdos563_erdos_563_R1
import Mathlib

namespace OMA.Aux_Erdos563_erdos_563_R1_H1

open scoped Classical in
/-- Ordered adjacent pairs inside `X` are twice the edges of the induced graph. -/
lemma pairs_eq (n : ℕ) (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    ((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card
      = 2 * (G.induce (X : Set (Fin n))).edgeFinset.card := by
  rw [SimpleGraph.two_mul_card_edgeFinset]
  symm
  refine Finset.card_bij (fun d _ => (d.1.1, d.2.1)) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_coe.mp d.1.2, Finset.mem_coe.mp d.2.2⟩, hd⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(⟨p.1, Finset.mem_coe.mpr hp.1.1⟩, ⟨p.2, Finset.mem_coe.mpr hp.1.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2

lemma tri_eq (k : ℕ) : ((k * (k - 1) : ℕ) : ℝ) = 2 * (k.choose 2 : ℝ) := by
  have h : k * (k - 1) = 2 * k.choose 2 := by
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self _)]
  exact_mod_cast h

end OMA.Aux_Erdos563_erdos_563_R1_H1

open OMA.Aux_Erdos563_erdos_563_R1_H1 in
theorem OMA.solution : OMA.R_Erdos563_erdos_563_R1.H1 := by
  classical
  intro h α hα0 hα1
  obtain ⟨c, hc, hε⟩ := h α hα0 hα1
  refine ⟨c, hc, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hεpos
  obtain ⟨N, hN⟩ := hε (ε / 2) (by positivity)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  obtain ⟨⟨m, G, hm, hbal⟩, hlow⟩ := hN n hnN
  have hmem : m ∈ {m | ∃ (G : SimpleGraph (Fin n)), Erdos563.HasBalancedSubsets n m α G} := by
    refine ⟨G, fun X hX => ?_⟩
    have h1 := hbal X hX
    have hP := pairs_eq n G X
    have hT := tri_eq X.card
    have hP' : (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ)
        = 2 * ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) := by
      exact_mod_cast hP
    rw [hP', hT] at h1
    constructor
    · convert (by nlinarith [h1.1] : α * (X.card.choose 2 : ℝ)
        < ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ)) using 3
    · convert (by nlinarith [h1.2] : ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ)
        < (1 - α) * (X.card.choose 2 : ℝ)) using 3
  have hF_le : Erdos563.F n α ≤ m := Nat.sInf_le hmem
  obtain ⟨G', hG'⟩ := Nat.sInf_mem (⟨m, hmem⟩ :
    {m | ∃ (G : SimpleGraph (Fin n)), Erdos563.HasBalancedSubsets n m α G}.Nonempty)
  have hF_ge : (c - ε / 2) * Real.log n ≤ (Erdos563.F n α : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨X, hX, hbad⟩ := hlow _ G' hlt
    have h1 := hG' X hX
    have hP := pairs_eq n G' X
    have hT := tri_eq X.card
    have hP' : (((X ×ˢ X).filter fun p => G'.Adj p.1 p.2).card : ℝ)
        = 2 * ((G'.induce (X : Set (Fin n))).edgeFinset.card : ℝ) := by
      exact_mod_cast hP
    rw [hP', hT] at hbad
    have h2 : α * (X.card.choose 2 : ℝ)
        < ((G'.induce (X : Set (Fin n))).edgeFinset.card : ℝ) := by
      convert h1.1 using 3
    have h3 : ((G'.induce (X : Set (Fin n))).edgeFinset.card : ℝ)
        < (1 - α) * (X.card.choose 2 : ℝ) := by
      convert h1.2 using 3
    rcases hbad with hb | hb <;> nlinarith
  have hF_le' : (Erdos563.F n α : ℝ) ≤ (c + ε / 2) * Real.log n :=
    le_trans (by exact_mod_cast hF_le) hm
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog]
    nlinarith
