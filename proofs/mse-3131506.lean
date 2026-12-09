import OMAStatements.S_mse_3131506

open OMA.S_mse_3131506


theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    refine ⟨max a b, ?_, ?_, ?_, ?_⟩
    · rcases le_total a b with hab' | hba
      · rw [max_eq_right hab']
        exact hb
      · rw [max_eq_left hba]
        exact ha
    · have ha_le : a ≤ max a b := le_max_left a b
      have hb_le : b ≤ max a b := le_max_right a b
      omega
    · have ha2 : 2 ≤ a := ha.two_le
      have hb2 : 2 ≤ b := hb.two_le
      rcases le_total a b with hab' | hba
      · rw [max_eq_right hab']
        omega
      · rw [max_eq_left hba]
        omega
    · intro hn
      by_contra h
      have hmax : max a b = n := by omega
      have hb_eq : b = n := by omega
      exact hn (hb_eq ▸ hb)
  · intro n p q r hn hp hpr hrlower hrupper hrprime hnext
    have hpr_lt : p < r := lt_trans hpr hrlower
    have hqle : q ≤ r := by
      by_contra h
      exact hnext r hpr_lt (Nat.lt_of_not_ge h) hrprime
    have hnpos : 0 < n^2 := pow_pos hn 2
    calc
      q*n^2 ≤ r*n^2 := Nat.mul_le_mul_right _ hqle
      _ < (n+2)^2 * n^2 := Nat.mul_lt_mul_of_pos_right hrupper hnpos
      _ = n^2 * (n+2)^2 := Nat.mul_comm _ _
      _ ≤ p * (n+2)^2 := Nat.mul_le_mul_right _ hp
