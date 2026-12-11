import OMAStatements.S_mo_511051
open OMA.S_mo_511051

theorem OMA.solution : type_of% @OMA.S_mo_511051.main := by
  intro p q hp hpq t
  dsimp only
  have hq : (0:ℝ) < q := by exact_mod_cast hp.trans hpq
  let k := ⌊(q:ℝ)*t⌋
  have hk : (k:ℝ) ≤ q*t ∧ (q:ℝ)*t < k+1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  let u := (t+((k:ℝ)+1)/q)/2
  have hut : t < u := by dsimp [u]; have := (lt_div_iff₀ hq).2 (by linarith : t*(q:ℝ) < k+1); linarith
  have hu : (q:ℝ)*u < k+1 := by dsimp [u]; field_simp; nlinarith
  refine ⟨u, ?_, ?_⟩
  · have F (n : ℤ) : ⌊(n:ℝ)*((p:ℝ)/q)+u⌋ = ⌊(n:ℝ)*((p:ℝ)/q)+t⌋ := by
      let m := ⌊(n:ℝ)*((p:ℝ)/q)+t⌋
      change _ = m
      apply Int.floor_eq_iff.mpr
      constructor
      · have hm : (m:ℝ) ≤ (n:ℝ)*((p:ℝ)/q)+t := Int.floor_le _
        linarith
      · have hm : (n:ℝ)*((p:ℝ)/q)+t < m+1 := Int.lt_floor_add_one _
        have hm' := (mul_lt_mul_iff_of_pos_right hq).mpr hm
        field_simp at hm' ⊢
        have J : n*(p:ℤ)+k+1 ≤ (m+1)*(q:ℤ) := by
          have hI' : n*(p:ℤ)+k < (m+1)*(q:ℤ) := by exact_mod_cast (by nlinarith : (n:ℝ)*p+k < ((m:ℝ)+1)*q)
          omega
        have J' : (n:ℝ)*p+k+1 ≤ ((m:ℝ)+1)*q := by exact_mod_cast J
        nlinarith
    funext n
    unfold word
    rw [F n, ← Int.cast_one, ← Int.cast_add, F (n+1)]
  · rintro ⟨a,b,h⟩
    have h' := congrArg (fun x : ℝ => x*q) h
    field_simp at h'
    have P : (0:ℤ) < a*q+b*p := by exact_mod_cast (show (0:ℝ) < a*q+b*p by nlinarith [hut, hq])
    have Q : a*q+b*p < 1 := by exact_mod_cast (show (a:ℝ)*q+b*p < 1 by nlinarith)
    omega
