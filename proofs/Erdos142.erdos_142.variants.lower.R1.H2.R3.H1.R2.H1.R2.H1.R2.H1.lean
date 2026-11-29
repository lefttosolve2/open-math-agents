import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R2
-- Credit: @joffewilliam

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2.H1 := by
  intro m q _ g hg D hD
  have h1 : (Finset.univ : Finset (ZMod m)).card
      = ∑ t ∈ Finset.range q, (Finset.univ.filter (fun u : ZMod m => g u = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun u _ => Finset.mem_range.2 (hg u))
  rw [Finset.card_univ, ZMod.card] at h1
  have h2 : (m : ℝ)
      = ∑ t ∈ Finset.range q, (((Finset.univ.filter (fun u : ZMod m => g u = t)).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [h2]
  calc _ ≤ ∑ t ∈ Finset.range q, D :=
        Finset.sum_le_sum (fun t ht => hD t (Finset.mem_range.1 ht))
    _ = (q : ℝ) * D := by simp
