import OMAReductions.R_oeis_a305709_R1
import Mathlib

-- A072905(s t^2) is at least s (t+1)^2: a k > s t^2 with k s t^2 a square has the form s j^2 with j > t.
-- Write s = p c with p the least prime factor, so c > 1 and p does not divide c. With x just above
-- t sqrt(c) and y just above t sqrt(p), the numbers p x^2 and c y^2 lie strictly between s t^2 and
-- s (t+1)^2, are different (the exponent of p is odd in one, even in the other), and
-- (s t^2)(p x^2)(c y^2) = (s t x y)^2. So a(s t^2) <= max(p x^2, c y^2) < s (t+1)^2.

theorem OMA.solution : OMA.R_oeis_a305709_R1.H1 := by
  intro s t hsq hs1 hsp ht
  -- every k > s t^2 with k * (s t^2) a square is at least s (t+1)^2
  have hlow : ∀ k ∈ {k : ℕ | s * t ^ 2 < k ∧ IsSquare (k * (s * t ^ 2))}, s * (t + 1) ^ 2 ≤ k := by
    rintro k ⟨hk, r, hr⟩
    have htr : t ∣ r := by
      rw [← Nat.pow_dvd_pow_iff (two_ne_zero)]
      exact ⟨k * s, by rw [sq r, ← hr]; ring⟩
    obtain ⟨r2, rfl⟩ := htr
    have hks : k * s = r2 ^ 2 := by
      have ht2 : 0 < t ^ 2 := by positivity
      apply Nat.eq_of_mul_eq_mul_left ht2
      rw [show t ^ 2 * (k * s) = k * (s * t ^ 2) by ring, hr]; ring
    have hsr : s ∣ r2 := by
      rw [← hsq.dvd_pow_iff_dvd (two_ne_zero)]
      exact ⟨k, by rw [← hks]; ring⟩
    obtain ⟨j, rfl⟩ := hsr
    have hkj : k = s * j ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < s)
      rw [show s * k = k * s by ring, hks]; ring
    subst hkj
    have htj : t < j := by
      by_contra h
      have : j ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have := Nat.mul_le_mul_left s this
      omega
    exact Nat.mul_le_mul_left s (Nat.pow_le_pow_left htj 2)
  have hA : s * (t + 1) ^ 2 ≤ OMA.S_oeis_a305709.A072905 (s * t ^ 2) := by
    unfold OMA.S_oeis_a305709.A072905
    refine le_csInf ⟨s * (t + 1) ^ 2, ?_, s * (t + 1) * t, by ring⟩ hlow
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) two_ne_zero) (by omega)
  -- split s = p * c with p = minFac s prime, c > 1, p not dividing c
  have hp : s.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨c, hc⟩ := Nat.minFac_dvd s
  have hc1 : 1 < c := by
    have h1 : s.minFac < s := (Nat.not_prime_iff_minFac_lt (by omega)).mp hsp
    by_contra h
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · omega
  have hpc : ¬ s.minFac ∣ c := by
    rintro ⟨d, rfl⟩
    have hu := hsq s.minFac ⟨d, hc.trans (mul_assoc _ _ _).symm⟩
    have h1 := Nat.isUnit_iff.mp hu
    have := hp.one_lt
    omega
  generalize s.minFac = p at hp hc hpc
  subst hc
  -- a square root just above t * sqrt c and t * sqrt p
  have key : ∀ u : ℕ, 1 < u → u * t ^ 2 < (Nat.sqrt (u * t ^ 2) + 1) ^ 2 ∧
      (Nat.sqrt (u * t ^ 2) + 1) ^ 2 < u * (t + 1) ^ 2 := by
    intro u hu
    have h1 := Nat.lt_succ_sqrt (u * t ^ 2)
    have h2 := Nat.sqrt_le (u * t ^ 2)
    have hw : u * t ^ 2 ≤ (u * t) ^ 2 :=
      calc u * t ^ 2 = 1 * (u * t ^ 2) := by ring
        _ ≤ u * (u * t ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (u * t) ^ 2 := by ring
    generalize Nat.sqrt (u * t ^ 2) = r at h1 h2 ⊢
    have h3 : r ≤ u * t := by
      by_contra h
      have h4 : (u * t + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have h5 : u * t ^ 2 < (r + 1) ^ 2 := lt_of_lt_of_eq h1 (sq (r + 1)).symm
    refine ⟨h5, ?_⟩
    nlinarith
  obtain ⟨hx1, hx2⟩ := key c hc1
  obtain ⟨hy1, hy2⟩ := key p hp.one_lt
  set x := Nat.sqrt (c * t ^ 2) + 1 with hx
  set y := Nat.sqrt (p * t ^ 2) + 1 with hy
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  -- the two candidates p * x^2 and c * y^2 are different
  have hne : p * x ^ 2 ≠ c * y ^ 2 := by
    intro h
    have h1 := congrArg (fun z => z.factorization p) h
    simp only [Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hx0),
      Nat.factorization_mul hc0 (pow_ne_zero 2 hy0), Nat.factorization_pow,
      Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpc] at h1
    omega
  have hb1 : p * c * t ^ 2 < p * x ^ 2 := by nlinarith [hp.pos]
  have hb2 : p * x ^ 2 < p * c * (t + 1) ^ 2 := by nlinarith [hp.pos]
  have hb3 : p * c * t ^ 2 < c * y ^ 2 := by nlinarith
  have hb4 : c * y ^ 2 < p * c * (t + 1) ^ 2 := by nlinarith
  have hsqr : IsSquare (p * c * t ^ 2 * (p * x ^ 2) * (c * y ^ 2)) := ⟨p * c * t * x * y, by ring⟩
  have hsqr' : IsSquare (p * c * t ^ 2 * (c * y ^ 2) * (p * x ^ 2)) := ⟨p * c * t * x * y, by ring⟩
  have hmem : max (p * x ^ 2) (c * y ^ 2) ∈ {k : ℕ | ∃ b : ℕ, p * c * t ^ 2 < b ∧ b < k ∧
      IsSquare (p * c * t ^ 2 * b * k)} := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨p * x ^ 2, hb1, by rw [max_eq_right h.le]; exact h, by rw [max_eq_right h.le]; exact hsqr⟩
    · exact ⟨c * y ^ 2, hb3, by rw [max_eq_left h.le]; exact h, by rw [max_eq_left h.le]; exact hsqr'⟩
  have ha : OMA.S_oeis_a305709.a (p * c * t ^ 2) ≤ max (p * x ^ 2) (c * y ^ 2) := by
    unfold OMA.S_oeis_a305709.a
    exact Nat.sInf_le hmem
  exact lt_of_le_of_lt ha (lt_of_lt_of_le (max_lt hb2 hb4) hA)
