import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2

namespace OMA.P_erdos208_R2_H1

private noncomputable def thresh (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | j + 1 => max (thresh M j + 1) (M (j + 1))

private lemma thresh_strictMono (M : ℕ → ℕ) : StrictMono (thresh M) :=
  strictMono_nat_of_lt_succ fun j => by
    simp only [thresh]
    omega

private lemma le_thresh (M : ℕ → ℕ) (j : ℕ) : M j ≤ thresh M j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_right _ _

end OMA.P_erdos208_R2_H1

open OMA.P_erdos208_R2_H1 in
theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R2.H1 := by
  intro h
  choose M hM using h
  let T : ℕ → ℕ := thresh M
  have hT_mono : StrictMono T := thresh_strictMono M
  have hT_ge : ∀ j, M j ≤ T j := le_thresh M
  let jOf (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => T j ≤ n)).sup id
  refine ⟨fun n => 1 / ((jOf n : ℝ) + 1), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨max (T J) J, fun n hn => ?_⟩
    have hnTJ : T J ≤ n := le_trans (le_max_left _ _) hn
    have hnJ : J ≤ n := le_trans (le_max_right _ _) hn
    have hJ_le : J ≤ jOf n := by
      have hmem : J ∈ (Finset.range (n + 1)).filter (fun j => T j ≤ n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnTJ⟩
      exact Finset.le_sup (f := id) hmem
    have hJ_leR : (J : ℝ) ≤ (jOf n : ℝ) := by exact_mod_cast hJ_le
    have hden_pos : (0 : ℝ) < (jOf n : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Pi.one_apply, norm_one, mul_one]
    rw [div_le_iff₀ hden_pos]
    have h1 : 1 < (J : ℝ) * ε := (div_lt_iff₀ hε).mp hJ
    nlinarith
  · rw [Filter.eventually_atTop]
    refine ⟨T 0, fun n hn => ?_⟩
    have hne : ((Finset.range (n + 1)).filter (fun j => T j ≤ n)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩⟩
    have hTj_le : T (jOf n) ≤ n := by
      have hmem : jOf n ∈ (Finset.range (n + 1)).filter (fun j => T j ≤ n) := by
        have hmax := Finset.max'_mem _ hne
        have heq : jOf n = ((Finset.range (n + 1)).filter (fun j => T j ≤ n)).max' hne := by
          apply le_antisymm
          · exact Finset.sup_le fun j hj => Finset.le_max' _ j hj
          · exact Finset.le_sup (f := id) hmax
        rwa [heq]
      exact (Finset.mem_filter.mp hmem).2
    exact hM (jOf n) n (le_trans (hT_ge (jOf n)) hTj_le)
