import OMAStatements.S_arxiv_2611_02025
import Mathlib

open OMA.S_arxiv_2611_02025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε
  simp only
  have ha : 0 < Real.sqrt (ε - 2) := Real.sqrt_pos.mpr (by linarith)
  generalize Real.sqrt (ε - 2) = a at ha ⊢
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  generalize Real.sqrt 2 = s at hs2 hs0 hs1 ⊢
  have hsa : s * a = 2 * (a / s) := by field_simp; nlinarith
  have hcc : 2 * (a / s) ^ 2 = a ^ 2 := by field_simp; nlinarith
  have hc0 : 0 < a / s := div_pos ha hs0
  have hca : a / s < a := by rw [div_lt_iff₀ hs0]; nlinarith
  have hca2 : a / 2 < a / s := by
    rw [div_lt_div_iff₀ (by norm_num) hs0]; nlinarith
  rw [hsa]
  generalize a / s = c at hcc hc0 hca hca2 ⊢
  have hval : F a c c = 2 * c := by
    unfold F
    have : a ^ 2 - c ^ 2 - c ^ 2 = 0 := by linarith
    rw [this, max_self, zero_div]; ring
  have hphi : Φ₁ a c = 2 * c := by
    unfold Φ₁
    have : a ^ 2 - c ^ 2 = c ^ 2 := by linarith
    rw [this, Real.sqrt_sq hc0.le]; ring
  refine ⟨⟨⟨c, Set.mem_Ici.mpr hc0.le, hval⟩, ?_⟩, hval, ⟨⟨c, ⟨hc0.le, hca.le⟩, hphi⟩, ?_⟩, hphi⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz : 0 ≤ z := hz
    show 2 * c ≤ F a c z
    unfold F
    have hnum : a ^ 2 - c ^ 2 - z ^ 2 = c ^ 2 - z ^ 2 := by linarith
    rw [hnum]
    rcases le_or_gt c z with h | h
    · have : 0 ≤ max (c ^ 2 - z ^ 2) 0 / max z (a / 2) :=
        div_nonneg (le_max_right _ _) (le_trans (by linarith) (le_max_right _ _))
      linarith
    · rw [max_eq_left (by nlinarith)]
      rcases le_or_gt (a / 2) z with h2 | h2
      · rw [max_eq_left h2]
        have hzp : 0 < z := by linarith
        have : c - z ≤ (c ^ 2 - z ^ 2) / z := by
          rw [le_div_iff₀ hzp]; nlinarith
        linarith
      · rw [max_eq_right h2.le]
        have : a - z ≤ (c ^ 2 - z ^ 2) / (a / 2) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
        linarith
  · rintro _ ⟨z, ⟨hz0, hza⟩, rfl⟩
    show Φ₁ a z ≤ 2 * c
    unfold Φ₁
    have hw0 := Real.sqrt_nonneg (a ^ 2 - z ^ 2)
    have hw2 : Real.sqrt (a ^ 2 - z ^ 2) ^ 2 = a ^ 2 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    generalize Real.sqrt (a ^ 2 - z ^ 2) = w at hw0 hw2 ⊢
    nlinarith [sq_nonneg (z - w), sq_nonneg (z + w - 2 * c)]
