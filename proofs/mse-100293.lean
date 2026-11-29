import OMAStatements.S_mse_100293

open OMA.S_mse_100293

theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  constructor
  · intro x y
    unfold inRectangle inL
    omega
  · intro x y
    have h₃ : 0 < 3*n := by omega
    have h₂ : 0 < 2*n := by omega
    have modBounds (z d : ℤ) (hd : 0 < d) :
        0 ≤ z-d*(z/d) ∧ z-d*(z/d) < d := by
      have he := Int.emod_add_mul_ediv z d
      have hl := Int.emod_nonneg z hd.ne'
      have hu := Int.emod_lt_of_pos z hd
      omega
    have quotient (z d q : ℤ) (hd : 0 < d) (hl : 0 ≤ z-d*q) (hu : z-d*q < d) :
        q = z/d := by
      have hb := modBounds z d hd
      rcases lt_trichotomy q (z/d) with h | h | h
      · have hmul := mul_le_mul_of_nonneg_left (show q+1 ≤ z/d by omega) hd.le
        rw [mul_add, mul_one] at hmul
        omega
      · exact h
      · have hmul := mul_le_mul_of_nonneg_left (show z/d+1 ≤ q by omega) hd.le
        rw [mul_add, mul_one] at hmul
        omega
    refine ⟨(x/(3*n), y/(2*n)), ?_, ?_⟩
    · exact ⟨(modBounds x (3*n) h₃).1,(modBounds x (3*n) h₃).2,
        (modBounds y (2*n) h₂).1,(modBounds y (2*n) h₂).2⟩
    · rintro ⟨a,b⟩ ⟨hx,hx',hy,hy'⟩
      exact Prod.ext (quotient x (3*n) a h₃ hx hx') (quotient y (2*n) b h₂ hy hy')