import OMAStatements.S_mse_903936

open OMA.S_mse_903936

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  constructor
  · intro V precedence duration deadline v lo hi hlo hhi hbound delay
    constructor
    · rintro ⟨s, hs, hsv⟩
      have hsl := hbound s hs
      constructor
      · linarith [hsl.1, hsv]
      · linarith [hsl.2, hsv]
    · rintro ⟨hdelay0, hdelayle⟩
      have hlohi : lo v ≤ hi v := (hbound hi hhi).1
      have hd_nonneg : 0 ≤ hi v - lo v := by linarith
      by_cases hdzero : hi v - lo v = 0
      · have hdelay : delay = 0 := by linarith [hdelay0, hdelayle, hdzero]
        refine ⟨lo, hlo, ?_⟩
        simp [hdelay]
      · have hd_pos : 0 < hi v - lo v := lt_of_le_of_ne hd_nonneg (Ne.symm hdzero)
        let t : ℝ := delay / (hi v - lo v)
        let s : V → ℝ := fun x => (1 - t) * lo x + t * hi x
        have ht0 : 0 ≤ t := by
          dsimp [t]
          exact div_nonneg hdelay0 hd_nonneg
        have ht1 : t ≤ 1 := by
          dsimp [t]
          rw [div_le_iff₀ hd_pos]
          simpa using hdelayle
        have ht_mul : t * (hi v - lo v) = delay := by
          dsimp [t]
          field_simp [ne_of_gt hd_pos]
        refine ⟨s, ?_, ?_⟩
        · constructor
          · intro x
            constructor
            · dsimp [s]
              have h1mt : 0 ≤ 1 - t := by linarith
              exact add_nonneg (mul_nonneg h1mt (hlo.1 x).1) (mul_nonneg ht0 (hhi.1 x).1)
            · dsimp [s]
              have h1mt : 0 ≤ 1 - t := by linarith
              have hloD := (hlo.1 x).2
              have hhiD := (hhi.1 x).2
              have h1 : (1 - t) * (lo x + duration x) ≤ (1 - t) * deadline :=
                mul_le_mul_of_nonneg_left hloD h1mt
              have h2 : t * (hi x + duration x) ≤ t * deadline :=
                mul_le_mul_of_nonneg_left hhiD ht0
              calc
                (1 - t) * lo x + t * hi x + duration x
                    = (1 - t) * (lo x + duration x) + t * (hi x + duration x) := by ring
                _ ≤ (1 - t) * deadline + t * deadline := add_le_add h1 h2
                _ = deadline := by ring
          · intro u w hp
            dsimp [s]
            have h1mt : 0 ≤ 1 - t := by linarith
            have h1 : (1 - t) * (lo u + duration u) ≤ (1 - t) * lo w :=
              mul_le_mul_of_nonneg_left (hlo.2 u w hp) h1mt
            have h2 : t * (hi u + duration u) ≤ t * hi w :=
              mul_le_mul_of_nonneg_left (hhi.2 u w hp) ht0
            calc
              (1 - t) * lo u + t * hi u + duration u
                  = (1 - t) * (lo u + duration u) + t * (hi u + duration u) := by ring
              _ ≤ (1 - t) * lo w + t * hi w := add_le_add h1 h2
        · dsimp [s]
          calc
            (1 - t) * lo v + t * hi v = lo v + t * (hi v - lo v) := by ring
            _ = lo v + delay := by rw [ht_mul]
  · constructor
    · decide
    · intro v hv
      fin_cases v <;> simp [earliest, latest] at hv ⊢ <;> omega
