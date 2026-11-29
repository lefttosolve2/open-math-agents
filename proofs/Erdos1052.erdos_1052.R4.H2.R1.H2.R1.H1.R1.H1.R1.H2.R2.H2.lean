import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

/-! Multiplicity of a prime dividing the index of a cyclotomic value. -/

open Polynomial Finset

private lemma divides_series (q m r : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (hr : 1 < r) :
    (cyclotomic (m*r) ℤ).eval (q : ℤ) ∣ ∑ i ∈ range r, ((q : ℤ)^m)^i := by
  have h := eval_dvd (x := (q : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (d := m) (n := m*r) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right .., by nlinarith⟩))
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, pow_mul] at h
  rw [← geom_sum_mul ((q : ℤ)^m) r, mul_comm (∑ i ∈ range r, _)] at h
  exact (mul_dvd_mul_iff_left (sub_ne_zero.mpr (ne_of_gt
    (one_lt_pow₀ (by exact_mod_cast (show 1 < q by omega)) hm.ne')))).mp h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro q n r hq hn hr hd hsq
  obtain ⟨m, rfl⟩ := hd
  rw [mul_comm r m] at hn hsq
  have hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hn
  have hval : (r : ℤ)^2 ∣ (cyclotomic (m*r) ℤ).eval (q : ℤ) := by
    simpa using Int.natCast_dvd.mpr hsq
  let x := (q : ℤ)^m
  have hs : (r : ℤ)^2 ∣ ∑ i ∈ range r, x^i :=
    hval.trans (divides_series q m r hq hm hr.one_lt)
  have hdiv := (dvd_pow_self (r : ℤ) (by decide : 2 ≠ 0)).trans hs
  have hpow : (r : ℤ) ∣ x^r - 1 := by
    rw [← geom_sum_mul]; exact hdiv.trans (dvd_mul_right ..)
  let : Fact r.Prime := ⟨hr⟩
  have hx : (r : ℤ) ∣ x - 1 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpow
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one, ZMod.pow_card] at hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using hz
  rcases hr.eq_two_or_odd with h | ho
  · subst r
    norm_num [sum_range_succ] at hs
    by_cases he : Even m
    · obtain ⟨k, hk⟩ := he
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hs
      simp only [x, hk, pow_add, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast] at hz
      generalize (q : ZMod 4)^k = a at hz
      fin_cases a <;> revert hz <;> decide
    · have hm' : 1 < m := by omega
      have hh := hval.trans (by simpa [Nat.mul_comm] using divides_series q 2 m hq (by decide) hm')
      have hd2 := (dvd_pow_self (2 : ℤ) (by decide : 2 ≠ 0)).trans hh
      have hqodd : ¬ (2 : ℤ) ∣ (q : ℤ) := by
        intro d
        have dd : (2 : ℤ) ∣ x := dvd_pow d hm.ne'
        have := dvd_sub dd hx
        norm_num at this
      have d : (2 : ℤ) ∣ (q : ℤ)^2 - 1 := by
        obtain ⟨k,hk⟩ := (show Odd (q : ℤ) by
          rw [Int.odd_iff]; omega)
        rw [hk]; exact ⟨2*k^2+2*k, by ring⟩
      have oddsum := (dvd_geom_sum₂_iff_of_dvd_sub (n := m) d).mp (by simpa using hd2)
      have dm : (2 : ℤ) ∣ (m : ℤ) := by simpa only [one_pow, mul_one] using oddsum
      exact he (even_iff_two_dvd.mpr (by exact_mod_cast dm))
  · obtain ⟨k,hk⟩ := hx
    have he : x = 1 + r*k := by linarith
    have diff := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 k (Nat.odd_iff.mpr ho)
    simp only [← he, one_pow, mul_one] at diff
    have dv := dvd_sub hs diff
    simp only [sub_sub_cancel] at dv
    exact (not_le_of_gt (Nat.pow_lt_pow_right hr.one_lt (by decide : 1 < 2))
      (by simpa using Nat.le_of_dvd hr.pos (by exact_mod_cast dv : r^2 ∣ r)))
