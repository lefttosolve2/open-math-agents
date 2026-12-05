import OMAReductions.R_Erdos50_erdos_50_R1_H2_R1

/-!
# Proof of Erdos50.erdos_50.R1.H2.R1.H2

Off the closure of the totient-ratio set `V = { (n.totient : ℝ) / n }`, there is an open
neighborhood `(x - ε, x + ε) ⊆ [0, 1]` disjoint from `V`. On every subinterval between `c`
and `x` inside `(x - ε, x + ε)`, `density_eq_on_ratio_gap` gives `f c = f x`.
-/

open Set

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H2_R1.H2 := by
  intro f hf x hx hnotcl
  let V : Set ℝ := {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n}
  have hopen : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen x hnotcl
  let ε : ℝ := min δ (min x (1 - x))
  have hεpos : 0 < ε := by
    simp only [ε, lt_min_iff]
    exact ⟨hδpos, hx.1, by linarith [hx.2]⟩
  refine ⟨ε, hεpos, fun c hc => ?_⟩
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_le_x : ε ≤ x := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_1x : ε ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hcIcc : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.1, hε_le_x], by linarith [hc.2, hε_le_1x]⟩
  have hdisj : ∀ a b : ℝ, x - ε < a → b < x + ε → Icc a b ∩ V = ∅ := by
    intro a b ha hb
    ext r
    simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro hr hrV
    have hdist : dist r x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2, ha, hb, hε_le_δ]
    exact hball hdist (subset_closure hrV)
  rcases le_total c x with hcx | hxc
  · exact OMA.R_Erdos50_erdos_50_R1_H2_R1.density_eq_on_ratio_gap f hf hcIcc hxIcc hcx
      (hdisj c x hc.1 (by linarith))
  · exact (OMA.R_Erdos50_erdos_50_R1_H2_R1.density_eq_on_ratio_gap f hf hxIcc hcIcc hxc
      (hdisj x c (by linarith) hc.2)).symm
