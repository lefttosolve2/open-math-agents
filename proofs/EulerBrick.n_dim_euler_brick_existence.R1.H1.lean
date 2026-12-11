import OMAReductions.R_EulerBrick_n_dim_euler_brick_existence_R1

namespace EulerBrickNDimH1

private lemma isSquare_pnat_of_rat {m : ℕ+} (hm : IsSquare ((m : ℕ) : ℚ)) : IsSquare m := by
  obtain ⟨r, hr⟩ := hm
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

end EulerBrickNDimH1

theorem OMA.solution : OMA.R_EulerBrick_n_dim_euler_brick_existence_R1.H1 := by
  intro n _ x hx hpair
  let D : ℕ := ∏ i : Fin n, (x i).den
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (x i).den_pos)
  have hdiv : ∀ i : Fin n, (x i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  have hs_pos : ∀ i : Fin n, 0 < (x i).num.natAbs * (D / (x i).den) := by
    intro i
    have hnum : 0 < (x i).num := Rat.num_pos.mpr (hx i)
    have hq_pos : 0 < D / (x i).den :=
      Nat.div_pos (Nat.le_of_dvd hD_pos (hdiv i)) (x i).den_pos
    exact Nat.mul_pos (Int.natAbs_pos.mpr hnum.ne') hq_pos
  let sides : Fin n → ℕ+ := fun i => ⟨(x i).num.natAbs * (D / (x i).den), hs_pos i⟩
  have hsides_eq : ∀ i : Fin n, ((sides i : ℕ) : ℚ) = (D : ℚ) * x i := by
    intro i
    have hnum : 0 < (x i).num := Rat.num_pos.mpr (hx i)
    have habs : ((x i).num.natAbs : ℚ) = ((x i).num : ℚ) := by
      have hZ : ((x i).num.natAbs : ℤ) = (x i).num := Int.natAbs_of_nonneg hnum.le
      rw [← Int.cast_natCast, hZ]
    have hDmul : (D / (x i).den) * (x i).den = D := Nat.div_mul_cancel (hdiv i)
    have hDmulQ : ((D / (x i).den : ℕ) : ℚ) * ((x i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast hDmul
    show (((x i).num.natAbs * (D / (x i).den) : ℕ) : ℚ) = (D : ℚ) * x i
    push_cast
    rw [habs, ← Rat.mul_den_eq_num (x i), ← hDmulQ]
    ring
  refine ⟨sides, ?_⟩
  intro i j hij
  apply EulerBrickNDimH1.isSquare_pnat_of_rat
  have hq : (((sides i ^ 2 + sides j ^ 2 : ℕ+) : ℕ) : ℚ) =
      (D : ℚ) ^ 2 * (x i ^ 2 + x j ^ 2) := by
    push_cast
    rw [hsides_eq i, hsides_eq j]
    ring
  rw [hq]
  obtain ⟨r, hr⟩ := hpair hij
  exact ⟨(D : ℚ) * r, by rw [hr]; ring⟩
