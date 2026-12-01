import OMAStatements.S_mo_175836

private theorem rat_close {r s : ℚ} (h : |r - s| * ((r.den : ℚ) * s.den) < 1) : r = s := by
  let z : ℤ := r.num * s.den - s.num * r.den
  have he : (r - s) * ((r.den : ℚ) * s.den) = (z : ℚ) := by
    dsimp [z]
    push_cast
    rw [← Rat.mul_den_eq_num r, ← Rat.mul_den_eq_num s]
    ring
  have hp : 0 < ((r.den : ℚ) * s.den) := by positivity
  have hab : |(z : ℚ)| < 1 := by
    rw [← he, abs_mul, abs_of_pos hp]
    exact h
  have hz : z = 0 := by
    by_contra hn
    have hb : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hn
    linarith
  rw [hz, Int.cast_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')

theorem OMA.solution : type_of% @OMA.S_mo_175836.main := by
  intro n q K m x hq hsize hx hN a ha
  obtain ⟨N, hNp, hNK, hd⟩ := hN
  let D : ℚ := (q : ℚ)^m
  have hD : 0 < D := by dsimp [D]; positivity
  have hsize' : 2 * (K : ℚ)^2 < D := by
    dsimp [D]
    exact_mod_cast hsize
  constructor
  · intro i
    let b : ℚ := (a i : ℚ) / D
    have hlo : b ≤ x i := by
      apply (div_le_iff₀ hD).mpr
      rw [ha i, mul_comm (x i) D]
      exact Int.floor_le _
    have hhi : x i < b + 1/D := by
      dsimp [b]
      rw [← add_div]
      apply (lt_div_iff₀ hD).mpr
      rw [ha i, mul_comm (x i) D]
      exact Int.lt_floor_add_one _
    have hk : (x i).den ≤ K := (Nat.le_of_dvd hNp (hd i)).trans hNK
    have hk' : ((x i).den : ℚ) ≤ K := by exact_mod_cast hk
    constructor
    · have hsmall : 1/D < 1/(2*((x i).den : ℚ)^2) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        apply lt_of_le_of_lt _ hsize'
        gcongr
      have he : |b - x i| < 1/(2*((x i).den : ℚ)^2) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
        linarith
      have her : |(b : ℝ) - (x i : ℝ)| < 1/(2*((x i).den : ℝ)^2) := by
        have hh : ((|b - x i| : ℚ) : ℝ) < ((1/(2*((x i).den : ℚ)^2) : ℚ) : ℝ) :=
          Rat.cast_lt.mpr he
        push_cast at hh
        exact hh
      obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent her
      exact ⟨j, hj.symm⟩
    · intro r hr hrl hru
      change b ≤ r at hrl
      change r < b + 1/D at hru
      have hdif : |r - x i| < 1/D := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hprod : (r.den : ℚ) * (x i).den ≤ (K : ℚ)^2 := by
        rw [pow_two]
        gcongr <;> exact_mod_cast hr
      apply rat_close
      calc
        _ < (1/D) * ((r.den : ℚ) * (x i).den) := mul_lt_mul_of_pos_right hdif (by positivity)
        _ ≤ (1/D) * (K : ℚ)^2 := by gcongr
        _ < 1 := by rw [one_div_mul_eq_div, div_lt_one hD]; nlinarith [sq_nonneg (K : ℚ)]
  · have hdvd := Finset.lcm_dvd (s := Finset.univ) (fun i _ => hd i)
    exact ⟨Nat.pos_of_dvd_of_pos hdvd hNp, (Nat.le_of_dvd hNp hdvd).trans hNK,
      fun i => Finset.dvd_lcm (Finset.mem_univ i), fun M hM => Finset.lcm_dvd (fun i _ => hM i)⟩
