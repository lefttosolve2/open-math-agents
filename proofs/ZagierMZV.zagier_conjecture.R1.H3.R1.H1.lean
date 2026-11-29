import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1

-- Step ZagierMZV.zagier_conjecture.R1.H3.R1.H1: hypothesis H1 of reduction ZagierMZV.zagier_conjecture.R1.H3.R1
-- Credit: @dogaozden

theorem OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1_holds :
    OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1 := by
  unfold OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1
  have hset : ZagierMZV.mzvSetOfWeight 2 = {ZagierMZV.multiZeta [2]} := by
    ext x
    simp only [ZagierMZV.mzvSetOfWeight, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, ⟨hadm, hw⟩, rfl⟩
      have hs2 : s = [2] := by
        rcases s with _ | ⟨a, rest⟩
        · simp [ZagierMZV.weight] at hw
        · simp only [ZagierMZV.AdmissibleIndex] at hadm
          obtain ⟨ha, hr⟩ := hadm
          simp only [ZagierMZV.weight, List.sum_cons] at hw
          have hrest : rest = [] := by
            rcases rest with _ | ⟨b, rest'⟩
            · rfl
            · have hb := hr b (by simp)
              simp only [List.sum_cons] at hw
              omega
          subst hrest
          simp only [List.sum_nil] at hw
          have : a = 2 := by omega
          rw [this]
      rw [hs2]
    · rintro rfl
      exact ⟨[2], ⟨by simp [ZagierMZV.AdmissibleIndex], by simp [ZagierMZV.weight]⟩, rfl⟩
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  have hpos : ZagierMZV.multiZeta [2] ≠ 0 := by
    simp only [ZagierMZV.multiZeta, ZagierMZV.multiZeta.aux, mul_one]
    exact (hs.tsum_pos (fun n => by positivity) 0 (by positivity)).ne'
  rw [ZagierMZV.mzvSpanOfWeight, hset, finrank_span_singleton hpos]
  rfl
