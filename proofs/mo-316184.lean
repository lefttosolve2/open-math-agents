import OMAStatements.S_mo_316184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316184.main := by
  intro old height hpos hbound _
  classical
  have hdigit_ge : ∀ (s : OMA.S_mo_316184.SignExpansion) (i : Ordinal),
      -1 ≤ OMA.S_mo_316184.digit s i := by
    intro s i
    dsimp only [OMA.S_mo_316184.digit]
    split_ifs <;> norm_num
  have hdigit_le : ∀ (s : OMA.S_mo_316184.SignExpansion) (i : Ordinal),
      OMA.S_mo_316184.digit s i ≤ 1 := by
    intro s i
    dsimp only [OMA.S_mo_316184.digit]
    split_ifs <;> norm_num
  have hdigit_self : ∀ s : OMA.S_mo_316184.SignExpansion,
      OMA.S_mo_316184.digit s s.length = 0 := by
    intro s
    dsimp only [OMA.S_mo_316184.digit]
    rw [dif_neg (lt_irrefl _)]
  have hdigit_ne_zero : ∀ (s : OMA.S_mo_316184.SignExpansion) {i : Ordinal},
      i < s.length → OMA.S_mo_316184.digit s i ≠ 0 := by
    intro s i hi
    dsimp only [OMA.S_mo_316184.digit]
    rw [dif_pos hi]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    refine ⟨a, ?_, ?_⟩
    · intro j hj
      dsimp only [OMA.S_mo_316184.digit, OMA.S_mo_316184.ordinalExpansion]
      rw [dif_pos hj, dif_pos (lt_trans hj ha)]
    · dsimp only [OMA.S_mo_316184.digit, OMA.S_mo_316184.ordinalExpansion]
      rw [dif_neg (lt_irrefl a), dif_pos ha]
      norm_num
  · intro hmem
    exact lt_irrefl height (hbound _ hmem)
  · let lo : OMA.S_mo_316184.SignExpansion :=
      ⟨height, fun i => if i.1 = 0 then false else true⟩
    let hi : OMA.S_mo_316184.SignExpansion :=
      ⟨height, fun i => if i.1 = 0 then true else false⟩
    have hlo0 : OMA.S_mo_316184.digit lo 0 = -1 := by
      dsimp only [OMA.S_mo_316184.digit, lo]
      rw [dif_pos hpos]
      simp
    have hhi0 : OMA.S_mo_316184.digit hi 0 = 1 := by
      dsimp only [OMA.S_mo_316184.digit, hi]
      rw [dif_pos hpos]
      simp
    have hlo_pos : ∀ {i : Ordinal}, 0 < i → i < height → OMA.S_mo_316184.digit lo i = 1 := by
      intro i hi0 hih
      dsimp only [OMA.S_mo_316184.digit, lo]
      rw [dif_pos hih]
      simp [ne_of_gt hi0]
    have hhi_pos : ∀ {i : Ordinal}, 0 < i → i < height → OMA.S_mo_316184.digit hi i = -1 := by
      intro i hi0 hih
      dsimp only [OMA.S_mo_316184.digit, hi]
      rw [dif_pos hih]
      simp [ne_of_gt hi0]
    have hlt_lo_zero : OMA.S_mo_316184.SignLT lo OMA.S_mo_316184.zeroExpansion := by
      refine ⟨0, fun j hj => (not_lt.mpr (zero_le : 0 ≤ j) hj).elim, ?_⟩
      rw [hlo0]
      dsimp only [OMA.S_mo_316184.digit, OMA.S_mo_316184.zeroExpansion]
      rw [dif_neg (lt_irrefl 0)]
      norm_num
    have hlt_zero_hi : OMA.S_mo_316184.SignLT OMA.S_mo_316184.zeroExpansion hi := by
      refine ⟨0, fun j hj => (not_lt.mpr (zero_le : 0 ≤ j) hj).elim, ?_⟩
      rw [hhi0]
      dsimp only [OMA.S_mo_316184.digit, OMA.S_mo_316184.zeroExpansion]
      rw [dif_neg (lt_irrefl 0)]
      norm_num
    refine ⟨lo, hi, fun h => lt_irrefl height (hbound _ h), fun h => lt_irrefl height (hbound _ h),
      hlt_lo_zero, hlt_zero_hi, ?_⟩
    intro s hs
    have hslen : s.length < height := hbound s hs
    constructor
    · rintro ⟨⟨i, hlo_eq, hlo_lt⟩, ⟨j, hhi_eq, hhi_lt⟩⟩
      have hge0 : 0 ≤ OMA.S_mo_316184.digit s 0 := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ i) with hi0eq | hi0
        · rw [← hi0eq, hlo0] at hlo_lt
          omega
        · by_cases hih : i < height
          · rw [hlo_pos hi0 hih] at hlo_lt
            have := hdigit_le s i
            omega
          · have hlti : s.length < i := lt_of_lt_of_le hslen (not_lt.mp hih)
            have heq := hlo_eq s.length hlti
            rw [hdigit_self s] at heq
            exact (hdigit_ne_zero lo hslen heq).elim
      have hle0 : OMA.S_mo_316184.digit s 0 ≤ 0 := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ j) with hj0eq | hj0
        · rw [← hj0eq, hhi0] at hhi_lt
          omega
        · by_cases hjh : j < height
          · rw [hhi_pos hj0 hjh] at hhi_lt
            have := hdigit_ge s j
            omega
          · have hltj : s.length < j := lt_of_lt_of_le hslen (not_lt.mp hjh)
            have heq := hhi_eq s.length hltj
            rw [hdigit_self s] at heq
            exact (hdigit_ne_zero hi hslen heq.symm).elim
      have hd0 : OMA.S_mo_316184.digit s 0 = 0 := by omega
      have hlen0 : s.length = 0 := by
        by_contra hne
        have hpos_s : 0 < s.length := lt_of_le_of_ne zero_le (Ne.symm hne)
        exact hdigit_ne_zero s hpos_s hd0
      rcases s with ⟨len, signs⟩
      dsimp only at hlen0
      subst hlen0
      dsimp only [OMA.S_mo_316184.zeroExpansion]
      congr 1
      funext ⟨k, hk⟩
      exact (not_lt.mpr (zero_le : 0 ≤ k) hk).elim
    · rintro rfl
      exact ⟨hlt_lo_zero, hlt_zero_hi⟩
