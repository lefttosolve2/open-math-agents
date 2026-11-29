import OMAStatements.S_oeis_a389862

open OMA.S_oeis_a389862 Polynomial

private theorem rational_cube_integral (u : ℚ) (S : ℤ)
    (h : u^3 = (S : ℚ)) : ∃ z : ℤ, z^3 = S := by
  let P : ℤ[X] := X^3 - C S
  have hmonic : P.Monic := by
    dsimp [P]
    apply (monic_X_pow 3).sub_of_left
    simpa only [degree_X_pow] using
      (degree_C_le (a := S)).trans_lt (by decide : (0 : WithBot ℕ) < ((3 : ℕ) : WithBot ℕ))
  have hr : aeval u P = 0 := by simp [P, h]
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hmonic hr
  refine ⟨z, ?_⟩
  have hz' : u = (z : ℚ) := hz
  rw [hz'] at h
  exact_mod_cast h

private theorem sopfr_mul_prime {b p : ℕ} (hb : 0 < b) (hp : p.Prime) :
    sopfr (b*p) = sopfr b + p := by
  unfold sopfr
  simpa [Nat.primeFactorsList_prime hp] using
    (Nat.perm_primeFactorsList_mul hb.ne' hp.ne_zero).sum_eq

theorem OMA.solution : type_of% @OMA.S_oeis_a389862.main := by
  intro hbun b s c hb hnot hc hfixed M
  let A : ℤ := (b : ℤ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hpoly (R : Type) [CommRing R] (a s q S t : R)
      (h : s^3-S=a*q) :
      a*cubic (a^2) (3*s*a) (3*s^2) q t = (s+a*t)^3-S := by
    unfold cubic
    linear_combination -h
  have hno (x : ℚ) :
      cubic ((A^2 : ℤ) : ℚ) ((3*s*A : ℤ) : ℚ) ((3*s^2 : ℤ) : ℚ) (c : ℚ) x ≠ 0 := by
    intro hx
    have hc' : (s : ℚ)^3 - (sopfr b : ℚ) = (A : ℚ)*(c : ℚ) := by
      exact_mod_cast hc
    have ht := hpoly ℚ (A : ℚ) (s : ℚ) (c : ℚ) (sopfr b) x hc'
    push_cast at hx
    rw [hx, mul_zero] at ht
    obtain ⟨z, hz⟩ := rational_cube_integral ((s : ℚ)+(A : ℚ)*x) (sopfr b)
      (sub_eq_zero.mp ht.symm)
    exact hnot z hz
  let N := (b+1)*M + s.natAbs + sopfr b + 1
  obtain ⟨t, p, hNt, hp, he⟩ := hbun (A^2) (3*s*A) (3*s^2) c
    (by positivity) hno hfixed N
  have hcube := hpoly ℤ A s c (sopfr b) t hc
  rw [he] at hcube
  refine ⟨p, ?_, hp, s+A*t, ?_⟩
  · have hs : (s.natAbs : ℤ) ≥ -s := by
      simpa using (Int.le_natAbs (a := -s))
    have ht : A*(M : ℤ) + s.natAbs + sopfr b + 1 ≤ t := by
      dsimp [A]
      exact_mod_cast hNt
    have hP : (t : ℤ) ≤ A*t := by
      simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ A by omega)
        (show 0 ≤ (t : ℤ) by positivity)
    have hbig : A*(M : ℤ)+sopfr b+1 ≤ s+A*t := by linarith
    have haM : 0 ≤ A*(M : ℤ) := mul_nonneg hA.le (by positivity)
    have hx : (1:ℤ) ≤ s+A*t := by linarith
    have hx2 : (1:ℤ) ≤ (s+A*t)^2 := by nlinarith [sq_nonneg (s+A*t-1)]
    have hpow : s+A*t ≤ (s+A*t)^3 := by
      have hm := mul_le_mul_of_nonneg_right hx2 (show 0 ≤ s+A*t by omega)
      nlinarith only [hm]
    by_contra! hsmall
    have hsmall' : (p : ℤ) < M := by exact_mod_cast hsmall
    have hm := mul_lt_mul_of_pos_left hsmall' hA
    linarith
  · rw [sopfr_mul_prime hb hp]
    push_cast
    dsimp [A] at *
    nlinarith
