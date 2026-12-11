import OMAStatements.S_mo_368270

open OMA.S_mo_368270

theorem OMA.solution : type_of% @OMA.S_mo_368270.main := by
  constructor
  · intro n m B hB a c b d ha hc hb hd
    dsimp only
    constructor
    · intro t ht
      have hsub : B * t + penalty a c t + penalty b d t - (B * t + penalty a c t) = penalty b d t := by ring
      rw [hsub]
      constructor
      · exact Finset.sum_nonneg fun i _ => le_max_right _ _
      · refine Finset.sum_le_sum fun i _ => max_le ?_ (hd i)
        have : 0 ≤ b i * t := mul_nonneg (hb i) ht
        linarith
    · intro s t hs ht
      rcases le_total s t with hst | hts
      · rwa [max_eq_right hst]
      · rw [max_eq_left hts]
        refine ⟨hs.1, fun u hu => ?_⟩
        have hfs : B * s + penalty a c s ≤ B * t + penalty a c t := hs.2 t ht.1
        have hpen : penalty b d s ≤ penalty b d t := by
          refine Finset.sum_le_sum fun i _ => max_le_max_right 0 ?_
          have : b i * t ≤ b i * s := mul_le_mul_of_nonneg_left hts (hb i)
          linarith
        have hgt : B * t + penalty a c t + penalty b d t ≤ B * u + penalty a c u + penalty b d u := ht.2 u hu
        linarith
  · intro ε R hε hR
    set w := min ε (ε / R)
    have hw_pos : 0 < w := lt_min hε (div_pos hε hR)
    have hw_le : w ≤ ε := min_le_left _ _
    have hv_le : w * R ≤ ε := by
      have h1 : w ≤ ε / R := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hR.le
      rwa [div_mul_cancel₀ _ hR.ne'] at h2
    refine ⟨w / 2, w, w * R, by positivity, hw_pos, hw_le, mul_pos hw_pos hR, hv_le, ?_, ?_⟩
    · intro t
      constructor
      · intro ht
        have h0 := ht.2 0 le_rfl
        simp only [zero_mul, sub_self, max_self, add_zero, mul_zero] at h0
        nlinarith [ht.1]
      · rintro rfl
        refine ⟨le_rfl, fun u hu => ?_⟩
        simp only [zero_mul, sub_self, max_self, add_zero, mul_zero]
        nlinarith
    · intro t
      constructor
      · intro ht
        have hR' := ht.2 R hR.le
        simp only [zero_mul, sub_self, max_self, add_zero] at hR'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : w * R - w * t ≤ max (w * R - w * t) 0 := le_max_left _ _
          nlinarith
        · have h1 : 0 ≤ max (w * R - w * t) 0 := le_max_right _ _
          nlinarith
      · intro ht
        rw [ht]
        refine ⟨hR.le, fun u hu => ?_⟩
        simp only [zero_mul, sub_self, max_self, add_zero]
        rcases le_total u R with hle | hge
        · have h1 : w * R - w * u ≤ max (w * R - w * u) 0 := le_max_left _ _
          nlinarith
        · have h1 : 0 ≤ max (w * R - w * u) 0 := le_max_right _ _
          nlinarith
