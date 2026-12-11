import OMAReductions.R_EulerBrick_perfect_euler_brick_existence_R1

namespace EulerBrickPerfectH1

private lemma isSquare_pnat_of_rat {m : ℕ+} (hm : IsSquare ((m : ℕ) : ℚ)) : IsSquare m := by
  obtain ⟨r, hr⟩ := hm
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hmul : ((m : ℕ) : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
    have hr' := Rat.mul_den_eq_num r
    calc
      ((m : ℕ) : ℚ) * (r.den : ℚ) ^ 2 = (r * (r.den : ℚ)) * (r * (r.den : ℚ)) := by
        rw [hr]
        ring
      _ = (r.num : ℚ) ^ 2 := by
        rw [hr']
        ring
  have hmulZ : ((m : ℕ) : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by
    exact_mod_cast hmul
  have hmulN : (m : ℕ) * r.den ^ 2 = r.num.natAbs ^ 2 := by
    have h1 : (((m : ℕ) * r.den ^ 2 : ℕ) : ℤ) = ((r.num.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hmulZ
    exact_mod_cast h1
  have hdvd : r.den ∣ r.num.natAbs ^ 2 := by
    refine ⟨(m : ℕ) * r.den, ?_⟩
    linarith [hmulN]
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ 2) := (r.reduced.symm).pow_right 2
  have hden1 : r.den = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1, one_pow, mul_one] at hmulN
  have hpos : 0 < r.num.natAbs := by
    by_contra h0
    have hzero : r.num.natAbs = 0 := by omega
    rw [hzero] at hmulN
    have := m.pos
    omega
  refine ⟨⟨r.num.natAbs, hpos⟩, ?_⟩
  apply PNat.eq
  change (m : ℕ) = r.num.natAbs * r.num.natAbs
  simpa [sq] using hmulN

private lemma isSquare_mul_rat {c x : ℚ} (hx : IsSquare x) : IsSquare (c ^ 2 * x) := by
  obtain ⟨r, rfl⟩ := hx
  exact ⟨c * r, by ring⟩

end EulerBrickPerfectH1

theorem OMA.solution : OMA.R_EulerBrick_perfect_euler_brick_existence_R1.H1 := by
  intro x y hx hy hx1 hy1 hxy hxyz
  let c : ℕ+ := ⟨x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩
  have hxnum : 0 < x.num := Rat.num_pos.mpr hx
  have hynum : 0 < y.num := Rat.num_pos.mpr hy
  have hxabs : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    have hZ : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hxnum.le
    rw [← Int.cast_natCast, hZ]
  have hyabs : (y.num.natAbs : ℚ) = (y.num : ℚ) := by
    have hZ : (y.num.natAbs : ℤ) = y.num := Int.natAbs_of_nonneg hynum.le
    rw [← Int.cast_natCast, hZ]
  let a : ℕ+ := ⟨x.num.natAbs * y.den, Nat.mul_pos (Int.natAbs_pos.mpr hxnum.ne') y.den_pos⟩
  let b : ℕ+ := ⟨y.num.natAbs * x.den, Nat.mul_pos (Int.natAbs_pos.mpr hynum.ne') x.den_pos⟩
  have ha_eq : ((a : ℕ) : ℚ) = ((c : ℕ) : ℚ) * x := by
    show ((x.num.natAbs * y.den : ℕ) : ℚ) = ((x.den * y.den : ℕ) : ℚ) * x
    push_cast
    rw [hxabs, ← Rat.mul_den_eq_num x]
    ring
  have hb_eq : ((b : ℕ) : ℚ) = ((c : ℕ) : ℚ) * y := by
    show ((y.num.natAbs * x.den : ℕ) : ℚ) = ((x.den * y.den : ℕ) : ℚ) * y
    push_cast
    rw [hyabs, ← Rat.mul_den_eq_num y]
    ring
  refine ⟨a, b, c, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply EulerBrickPerfectH1.isSquare_pnat_of_rat
    have hq : (((a ^ 2 + b ^ 2 : ℕ+) : ℕ) : ℚ) = ((c : ℕ) : ℚ) ^ 2 * (x ^ 2 + y ^ 2) := by
      push_cast
      rw [ha_eq, hb_eq]
      ring
    rw [hq]
    exact EulerBrickPerfectH1.isSquare_mul_rat hxy
  · apply EulerBrickPerfectH1.isSquare_pnat_of_rat
    have hq : (((a ^ 2 + c ^ 2 : ℕ+) : ℕ) : ℚ) = ((c : ℕ) : ℚ) ^ 2 * (x ^ 2 + 1) := by
      push_cast
      rw [ha_eq]
      ring
    rw [hq]
    exact EulerBrickPerfectH1.isSquare_mul_rat hx1
  · apply EulerBrickPerfectH1.isSquare_pnat_of_rat
    have hq : (((b ^ 2 + c ^ 2 : ℕ+) : ℕ) : ℚ) = ((c : ℕ) : ℚ) ^ 2 * (y ^ 2 + 1) := by
      push_cast
      rw [hb_eq]
      ring
    rw [hq]
    exact EulerBrickPerfectH1.isSquare_mul_rat hy1
  · apply EulerBrickPerfectH1.isSquare_pnat_of_rat
    have hq : (((a ^ 2 + b ^ 2 + c ^ 2 : ℕ+) : ℕ) : ℚ) =
        ((c : ℕ) : ℚ) ^ 2 * (x ^ 2 + y ^ 2 + 1) := by
      push_cast
      rw [ha_eq, hb_eq]
      ring
    rw [hq]
    exact EulerBrickPerfectH1.isSquare_mul_rat hxyz
