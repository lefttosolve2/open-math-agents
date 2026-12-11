import OMAStatements.S_mo_389566

open OMA.S_mo_389566

theorem OMA.solution : type_of% @OMA.S_mo_389566.main := by
  intro n d x s y z _ _ hd hbal hx hz
  set p := periodSum d n
  have hD_le_k : ∀ k, k ≤ n → periodSum d k ≤ k := by
    intro k hk
    induction k with
    | zero => simp [periodSum]
    | succ k ih =>
      have hk1 : k < n := hk
      have h1 := ih (Nat.le_of_lt hk1)
      have h2 := hd k hk1
      simp only [periodSum]
      omega
  have hD_mono : ∀ k₁ k₂, k₁ ≤ k₂ → periodSum d k₁ ≤ periodSum d k₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      simp only [periodSum]
      omega
  have hinv : ∀ k, k ≤ n →
      (p ≤ s 0 + periodSum (charge d y z p) k ∨
        periodSum d k + s k ≤ s 0 + periodSum (charge d y z p) k) ∧
      (∀ (hk : 0 < k), y (k - 1) = true →
        min k p ≤ s 0 + periodSum (charge d y z p) k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Or.inr (by simp [periodSum]), fun hk0 _ => by omega⟩
    | succ k ih =>
      have hkn : k < n := hk
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hkn)
      have hstep : s 0 + periodSum (charge d y z p) (k + 1) =
          s 0 + periodSum (charge d y z p) k + charge d y z p k := by
        simp only [periodSum]
        omega
      rcases ih1 with hp | hds
      · refine ⟨Or.inl (by omega), fun _ _ => by omega⟩
      · cases hyk : y k with
        | false =>
          have hxk : x k = 0 := by
            have := hx k hkn
            simp [hyk] at this
            omega
          have hb := hbal k hkn
          refine ⟨Or.inr ?_, fun _ htrue => by simp [hyk] at htrue⟩
          simp only [periodSum]
          omega
        | true =>
          have hI2 : min (k + 1) p ≤ s 0 + periodSum (charge d y z p) (k + 1) := by
            cases k with
            | zero =>
              by_cases hp0 : p = 0
              · omega
              · have hc : 1 ≤ charge d y z p 0 := by
                  simp only [charge, hyk, and_true, Nat.pos_of_ne_zero hp0, ↓reduceIte]
                  omega
                omega
            | succ j =>
              cases hyj : y j with
              | true =>
                have hprev := ih2 (Nat.succ_pos j) (by simpa using hyj)
                by_cases hlt : j + 1 < p
                · have hc : 1 ≤ charge d y z p (j + 1) := by
                    simp only [charge, hyk, hlt, and_self, ↓reduceIte]
                    omega
                  omega
                · omega
              | false =>
                have hzk : z (j + 1) = true := by
                  have := hz j hkn
                  simp [hyk, hyj] at this
                  exact this
                have hDk_le_k : periodSum d (j + 1) ≤ j + 1 := hD_le_k (j + 1) (Nat.le_of_lt hkn)
                have hDk_le_p : periodSum d (j + 1) ≤ p := hD_mono (j + 1) n (Nat.le_of_lt hkn)
                have hc : charge d y z p (j + 1) =
                    (if j + 1 < p then 1 else 0) + (min (j + 1) p - periodSum d (j + 1)) := by
                  simp only [charge, hyk, hzk, and_true, ↓reduceIte]
                by_cases hlt : j + 1 < p
                · rw [if_pos hlt, Nat.min_eq_left (Nat.le_of_lt hlt)] at hc
                  omega
                · rw [if_neg hlt, Nat.min_eq_right (by omega)] at hc
                  omega
          refine ⟨?_, fun _ _ => hI2⟩
          by_cases hlt : k < p
          · right
            have hxk : x k ≤ 1 := by
              have := hx k hkn
              simp [hyk] at this
              exact this
            have hc : 1 ≤ charge d y z p k := by
              simp only [charge, hyk, hlt, and_self, ↓reduceIte]
              omega
            have hb := hbal k hkn
            simp only [periodSum]
            omega
          · left
            omega
  rcases (hinv n le_rfl).1 with hp | hds
  · exact hp
  · omega
