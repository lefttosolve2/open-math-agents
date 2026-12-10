import OMAStatements.S_mo_465881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_465881.main := by
  intro X L b s t m lo hi _ _ hb hs hst pos bound att hm hl hh osc
  have monoL : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → L u ≤ L v := by grind
  obtain ⟨a,ha,ea⟩ := hm.1
  obtain ⟨c,hc,ec⟩ := hl.1
  obtain ⟨d,hd,ed⟩ := hh.1
  change X a + L a = m at ea
  have low : b + m - lo ≤ L t := by grind
  have lx (i : ℝ) (h : i ∈ Set.Icc s t) : lo ≤ X i := hl.2 ⟨i,h,rfl⟩
  have hx (i : ℝ) (h : i ∈ Set.Icc s t) : X i ≤ hi := hh.2 ⟨i,h,rfl⟩
  have lm (u : ℝ) (hu : u ∈ Set.Icc s t) : L u ≤ max (L s) (b + m - lo) := by
    rcases att u (hs.trans hu.1) with z | ⟨i,n,hi0,hin,hnu,e⟩
    · grind
    · by_cases hn : n ≤ s
      · grind
      · have hnlo := lx n ⟨le_of_not_ge hn,hnu.trans hu.2⟩
        by_cases his : i ≤ s
        · have hmi : X i + L i ≤ m := hm.2 ⟨i,⟨hi0,his⟩,rfl⟩
          apply le_trans _ (le_max_right ..); linarith
        · grind
  constructor
  · grind
  · have ub (i : ℝ) (h : i ∈ Set.Icc 0 t) : X i + L i ≤ max m (hi + L s) := by
      by_cases his : i ≤ s
      · exact (hm.2 ⟨i,⟨h.1,his⟩,rfl⟩).trans (le_max_left ..)
      · have hw : i ∈ Set.Icc s t := ⟨le_of_not_ge his,h.2⟩
        have v := lm i hw
        have w := hx i hw
        rcases le_total (b + m - lo) (L s) with h1 | h1
        · grind
        · rw [max_eq_right h1] at v
          apply le_trans _ (le_max_left ..); linarith
    constructor
    · by_cases h : hi + L s ≤ m
      · rw [max_eq_left h]; exact ⟨a,⟨ha.1,ha.2.trans hst⟩,ea⟩
      · have hd' : d ∈ Set.Icc 0 t := ⟨hs.trans hd.1,hd.2⟩
        refine ⟨d,hd',le_antisymm (ub d hd') ?_⟩
        rw [max_eq_right (le_of_not_ge h), ← ed]; exact add_le_add_right (monoL hs hd.1) _
    · rintro _ ⟨i,hi',rfl⟩; exact ub i hi'
