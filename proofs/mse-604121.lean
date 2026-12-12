import OMAStatements.S_mse_604121

open Real

theorem OMA.solution : type_of% @OMA.S_mse_604121.main := by
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((π + 1) / c)
  have mc := (div_lt_iff₀ hc).mp hm
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hmN : 0 < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmN
  let s := {q : ℚ | |(m : ℝ) * π - q| < 1 / (q.den : ℝ)^2}
  have hs : s.Infinite :=
    infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational (irrational_pi.natCast_mul hmN.ne')
  let f := fun q : ℚ => (q.num : ℚ) / m
  -- Rescale each approximation into a point near a zero of sine.
  have near (q : ℚ) (hq : q ∈ s) :
      |(f q : ℝ) - q.den * π| < 1 / (m * (q.den : ℝ)) := by
    have hd : (0 : ℝ) < q.den := by positivity
    have he : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    change |(m : ℝ) * π - q| < 1 / (q.den : ℝ)^2 at hq
    rw [abs_sub_comm, he] at hq
    rw [show (f q : ℝ) - q.den * π = ((q.num : ℝ) / q.den - m * π) * (q.den / (m : ℝ)) by
      dsimp [f]; push_cast; field_simp, abs_mul, abs_of_pos (by positivity : 0 < q.den / (m : ℝ))]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hq (by positivity : 0 < q.den / (m : ℝ)))
    field_simp
  have close (q : ℚ) (hq : q ∈ s) : |(f q : ℝ) - q.den * π| < 1 :=
    (near q hq).trans_le ((div_le_one₀ (by positivity)).mpr
      (one_le_mul_of_one_le_of_one_le hm1 (by exact_mod_cast q.pos)))
  -- The intervals of radius one about distinct multiples of π are disjoint.
  have inj : Set.InjOn f s := by
    intro q hq r hr he
    have h := abs_lt.mp (close q hq)
    rw [he] at h
    have g := abs_lt.mp (close r hr)
    have hd : q.den = r.den := by
      rcases lt_trichotomy q.den r.den with l | l | l
      · have t : (q.den : ℝ) + 1 ≤ r.den := by exact_mod_cast l
        nlinarith [pi_gt_three]
      · exact l
      · have t : (r.den : ℝ) + 1 ≤ q.den := by exact_mod_cast l
        nlinarith [pi_gt_three]
    dsimp [f] at he
    have eq := (div_left_inj' (by positivity : (m : ℚ) ≠ 0)).mp he
    exact (Rat.num_div_den q).symm.trans (by rw [eq, hd, Rat.num_div_den])
  refine ⟨m, (hs.image inj).mono ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  constructor
  · have d := Int.le_of_dvd (by omega : (0 : ℤ) < m) (Rat.den_dvd q.num m)
    rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast] at d
    exact Int.ofNat_le.mp d
  · have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
    have hsin := abs_sin_sub_sin_le (f q) (q.den * π)
    rw [sin_nat_mul_pi, sub_zero] at hsin
    have size : |(f q : ℝ)| ≤ (π + 1) * q.den := by
      rw [abs_le]
      constructor <;> nlinarith [abs_lt.mp (close q hq), pi_pos]
    rw [abs_mul]
    calc
      _ ≤ ((π + 1) * q.den) * |sin (f q)| := by gcongr
      _ < ((π + 1) * q.den) * (1 / (m * (q.den : ℝ))) :=
        mul_lt_mul_of_pos_left (hsin.trans_lt (near q hq)) (by positivity)
      _ = (π + 1) / m := by field_simp
      _ < c := (div_lt_iff₀ hm0).mpr (by linarith)
