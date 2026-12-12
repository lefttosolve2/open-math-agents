import OMAStatements.S_mo_324153
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_324153_pf

theorem core (p f m d N i : ℕ) (hp : p.Prime) (hf : 0 < f) (hd : 0 < d) (a b : ℤ)
    (h : ((p : ℝ) ^ f) ^ ((N : ℝ) / 2) * (a : ℝ) =
      ((p : ℝ) ^ f) ^ ((m : ℝ) / d) * ((p : ℝ) ^ f) ^ i * (b : ℝ)) :
    (a ≠ 0 ↔ b ≠ 0) ∧ (b ≠ 0 →
      (N : ℚ) / 2 - i + (padicValInt p a : ℚ) / f = (m : ℚ) / d + (padicValInt p b : ℚ) / f) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set q : ℝ := (p : ℝ) ^ f with hqdef
  have hq : 0 < q := pow_pos hp0 f
  set e : ℝ := (m : ℝ) / d + i - (N : ℝ) / 2 with he
  have ha : (a : ℝ) = q ^ e * (b : ℝ) := by
    have h1 : q ^ e = q ^ ((m : ℝ) / d) * q ^ i * (q ^ ((N : ℝ) / 2))⁻¹ := by
      rw [he, Real.rpow_sub hq, Real.rpow_add hq, Real.rpow_natCast, div_eq_mul_inv]
    rw [h1]
    have hpos : q ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    field_simp
    linarith [h]
  have hqe : 0 < q ^ e := Real.rpow_pos_of_pos hq _
  refine ⟨?_, ?_⟩
  · constructor
    · intro ha0 hb0
      apply ha0
      have : (a : ℝ) = 0 := by rw [ha, hb0]; simp
      exact_mod_cast this
    · intro hb0 ha0
      apply hb0
      have : q ^ e * (b : ℝ) = 0 := by rw [← ha, ha0]; simp
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hqe.ne'
      · exact_mod_cast h
  · intro hb0
    have ha0 : a ≠ 0 := by
      intro ha0
      have : q ^ e * (b : ℝ) = 0 := by rw [← ha, ha0]; simp
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hqe.ne'
      · exact hb0 (by exact_mod_cast h)
    set K : ℤ := 2 * m + 2 * d * i - d * N with hK
    have hKe : (K : ℝ) = e * (2 * d : ℕ) := by
      rw [hK, he]; push_cast; field_simp
    have hpow : (a : ℝ) ^ (2 * d) = (p : ℝ) ^ ((f : ℤ) * K) * (b : ℝ) ^ (2 * d) := by
      rw [ha, mul_pow, ← Real.rpow_natCast (q ^ e), ← Real.rpow_mul hq.le, ← hKe,
        Real.rpow_intCast, hqdef, ← zpow_natCast, ← zpow_mul]
    have hpowQ : (a : ℚ) ^ (2 * d) = (p : ℚ) ^ ((f : ℤ) * K) * (b : ℚ) ^ (2 * d) := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact hpow
    have hv := congrArg (padicValRat p) hpowQ
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    have hfact : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.mul (zpow_ne_zero _ hpq) (pow_ne_zero _ hbq), padicValRat.pow,
      padicValRat.pow, padicValRat.zpow, padicValRat.of_int, padicValRat.of_int,
      padicValRat.self hp.one_lt] at hv
    have hfq : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hv' : ((2 * d : ℕ) : ℚ) * (padicValInt p a : ℚ) =
        (f : ℚ) * (2 * m + 2 * d * i - d * N) + ((2 * d : ℕ) : ℚ) * (padicValInt p b : ℚ) := by
      have hv2 := congrArg (Int.cast : ℤ → ℚ) hv
      push_cast [hK] at hv2 ⊢
      linear_combination hv2
    push_cast at hv'
    field_simp
    linear_combination (2 : ℚ) * hv' / 2

theorem sol : type_of% @OMA.S_mo_324153.main := by
  intro p f m d hp hf hd P Q hQ h
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hQ
    have hb : Q.coeff i ≠ 0 := by
      intro h0; apply hi; rw [h0]; exact dvd_zero _
    have hc := core p f m d P.natDegree i hp hf hd (P.coeff i) (Q.coeff i) (h i)
    refine ⟨i, hc.1.mpr hb, ?_⟩
    rw [hc.2 hb, padicValInt.eq_zero_of_not_dvd hi]
    simp
  · rintro y ⟨i, hPi, rfl⟩
    have hc := core p f m d P.natDegree i hp hf hd (P.coeff i) (Q.coeff i) (h i)
    rw [hc.2 (hc.1.mp hPi)]
    have : (0 : ℚ) ≤ (padicValInt p (Q.coeff i) : ℚ) / f := by positivity
    linarith

end OMA.S_mo_324153_pf

theorem OMA.solution : type_of% @OMA.S_mo_324153.main := OMA.S_mo_324153_pf.sol
