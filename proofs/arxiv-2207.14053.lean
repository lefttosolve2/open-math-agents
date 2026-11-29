import OMAStatements.S_arxiv_2207_14053

open Filter MeasureTheory Polynomial Set
open scoped Topology Interval

namespace OMA.S_arxiv_2207_14053

private noncomputable def p : ℤ[X] :=
  monomial 0 6 + monomial 1 (-3) + monomial 2 (-3) + monomial 3 2

private theorem coeff_p (i : ℕ) :
    p.coeff i = (if 0 = i then 6 else 0) + (if 1 = i then -3 else 0) +
      (if 2 = i then -3 else 0) + (if 3 = i then 2 else 0) := by
  simp only [p, coeff_add, coeff_monomial]

private theorem degree_p : p.natDegree = 3 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro i hi
    rw [coeff_p]
    simp [show 0 ≠ i by omega, show 1 ≠ i by omega, show 2 ≠ i by omega,
      show 3 ≠ i by omega]
  · norm_num [coeff_p]

private theorem irreducible_p : Irreducible p := by
  let I : Ideal ℤ := Ideal.span {3}
  have hp3 : Prime (3 : ℤ) := by norm_num
  have hi : I.IsPrime := (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr hp3
  have hn : p ≠ 0 := by
    intro h
    have hd := degree_p
    simp [h] at hd
  have hd : p.degree = (3 : ℕ) := by rw [degree_eq_natDegree hn, degree_p]
  refine irreducible_of_eisenstein_criterion hi ?_ ?_ (by rw [hd]; decide) ?_ ?_
  · rw [leadingCoeff, degree_p, coeff_p]
    norm_num [I, Ideal.mem_span_singleton]
  · intro n hn
    have hn' : n < 3 := by simpa [hd] using hn
    interval_cases n <;> norm_num [I, Ideal.mem_span_singleton, coeff_p]
  · norm_num [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_p]
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := ((C_dvd_iff_dvd_coeff r p).mp hr) 1
    have h3 := ((C_dvd_iff_dvd_coeff r p).mp hr) 3
    norm_num [coeff_p] at h1 h3
    have heq : r ∣ 1 := by
      rw [show (1 : ℤ) = 3 - 2 by norm_num]
      exact dvd_sub h1 h3
    exact isUnit_of_dvd_one heq

private theorem binary_p (a b : ℤ) :
    binaryValue 3 p a b = 6*a^3 - 3*a^2*b - 3*a*b^2 + 2*b^3 := by
  norm_num [binaryValue, Finset.sum_range_succ, coeff_p]
  ring

private theorem prime_only_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : (binaryValue 3 p a b).toNat.Prime) : a = 1 ∧ b = 1 := by
  rw [binary_p] at hp
  let x : ℤ := a
  let y : ℤ := b
  change (6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3).toNat.Prime at hp
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hy : 1 ≤ y := by dsimp [y]; omega
  have he : 2 ∣ x*y*(x+y) := by
    by_cases h₁ : 2 ∣ x
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₁ y) (x+y)
    by_cases h₂ : 2 ∣ y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₂ x) (x+y)
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ x+y) (x*y)
  have hv : (2 : ℤ) ∣ 6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3 := by
    rw [show 6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3 = 2*(3*x^3+y^3) - 3*(x*y*(x+y)) by ring]
    exact dvd_sub (dvd_mul_right (2 : ℤ) (3*x^3+y^3)) (dvd_mul_of_dvd_right he 3)
  have hv' : 2 ∣ (6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3).toNat := by
    exact ⟨(6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3).toNat / 2, by omega⟩
  have ht := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hv'
  have hval : 6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3 = 2 := by omega
  have hxy : x = y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let u := y - x
      have hu : 1 ≤ u := by dsimp [u]; omega
      have heq : 6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3 =
          x^3 + 2*u^3 + x*((x-u)^2 - x*u + 2*u^2) := by dsimp [u]; ring
      have hsq : 0 ≤ (x-u)^2 - x*u + 2*u^2 := by
        nlinarith [sq_nonneg (2*x - 3*u), sq_nonneg u]
      have hupos : 1 ≤ u^3 := one_le_pow₀ hu
      have hxpos : 1 ≤ x^3 := one_le_pow₀ hx
      linarith [mul_nonneg (by omega : 0 ≤ x) hsq]
    · let u := x - y
      have hu : 1 ≤ u := by dsimp [u]; omega
      have heq : 6*x^3 - 3*x^2*y - 3*x*y^2 + 2*y^3 =
          2*y^3 + 6*u^3 + 9*y^2*u + 15*y*u^2 := by dsimp [u]; ring
      have hupos : 1 ≤ u^3 := one_le_pow₀ hu
      have hypos : 1 ≤ y^3 := one_le_pow₀ hy
      have h₁ : 0 ≤ 9*y^2*u := by positivity
      have h₂ : 0 ≤ 15*y*u^2 := by positivity
      linarith
  have hcube : x^3 = 1 := by rw [← hxy] at hval; nlinarith
  have hx' : x = 1 := by
    by_contra hh
    have hh' : 2 ≤ x := by omega
    have hh'' := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hh' 3
    norm_num [hcube] at hh''
  have hy' := hxy.symm.trans hx'
  dsimp [x] at hx'
  dsimp [y] at hy'
  exact ⟨by omega, by omega⟩

private theorem mass_pos {T : ℝ} (hT : 0 < T) : 0 < slopeMass 3 p T := by
  have hpoly (t : ℝ) (ht : 0 ≤ t) : 0 < p.eval₂ (Int.castRingHom ℝ) t := by
    have hcalc : p.eval₂ (Int.castRingHom ℝ) t =
        2 + (t-1)^2*(2*t+1) + 3*(1-t) := by
      norm_num [p, eval₂_add, eval₂_monomial]
      ring
    by_cases h : t ≤ 1
    · rw [hcalc]
      nlinarith [mul_nonneg (sq_nonneg (t-1)) (by linarith : 0 ≤ 2*t+1)]
    · let u := t - 1
      have hu : 0 ≤ u := by dsimp [u]; linarith
      have hcalc' : p.eval₂ (Int.castRingHom ℝ) t =
          1 + 2*u^3 + ((1-u)^2 - u + 2*u^2) := by rw [hcalc]; dsimp [u]; ring
      rw [hcalc']
      nlinarith [sq_nonneg (2 - 3*u), sq_nonneg u, pow_nonneg hu 3]
  have hc : ContinuousOn (slopeWeight 3 p) (Icc 0 T) := by
    intro t ht
    have heval : Continuous (fun t : ℝ ↦ p.eval₂ (Int.castRingHom ℝ) t) := by
      simpa [eval_map] using (p.map (Int.castRingHom ℝ)).continuous
    have hcont : ContinuousAt (fun t : ℝ ↦
        p.eval₂ (Int.castRingHom ℝ) t ^ (-(2 : ℝ) / (3 : ℕ))) t :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (hpoly t ht.1).ne')).comp
        (f := fun t : ℝ ↦ p.eval₂ (Int.castRingHom ℝ) t) heval.continuousAt
    have heq : Set.EqOn (slopeWeight 3 p)
        (fun t : ℝ ↦ p.eval₂ (Int.castRingHom ℝ) t ^ (-(2 : ℝ) / (3 : ℕ))) (Icc 0 T) :=
      fun s hs ↦ if_pos (hpoly s hs.1)
    exact hcont.continuousWithinAt.congr heq (heq ht)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact hc.intervalIntegrable_of_Icc hT.le
  · intro t ht
    rw [slopeWeight, if_pos (hpoly t ht.1.le)]
    exact Real.rpow_pos_of_pos (hpoly t ht.1.le) _
  · exact hT

end OMA.S_arxiv_2207_14053

open OMA.S_arxiv_2207_14053

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_14053.main) := by
  intro h
  have hl := h 3 p (by decide) (Or.inl ⟨irreducible_p, degree_p⟩) (1/2) 2
    (by norm_num) (by norm_num) (mass_pos (by norm_num))
  have hnone (M : ℕ) : primeCount 3 p M (1 / 2) = 0 := by
    have heq : {x : ℕ × ℕ | 0 < x.1 ∧ 0 < x.2 ∧
        (binaryValue 3 p x.1 x.2).toNat.Prime ∧ (binaryValue 3 p x.1 x.2).toNat < M ∧
        (x.2 : ℝ) / x.1 < (1 / 2 : ℝ)} = ∅ := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨ha, hb, hp, _, hlt⟩
        obtain ⟨rfl, rfl⟩ := prime_only_one ha hb hp
        norm_num at hlt
      · simp
    rw [primeCount, heq]
    simp
  have hone (M : ℕ) (hM : 2 < M) : primeCount 3 p M 2 = 1 := by
    have heq : {x : ℕ × ℕ | 0 < x.1 ∧ 0 < x.2 ∧
        (binaryValue 3 p x.1 x.2).toNat.Prime ∧ (binaryValue 3 p x.1 x.2).toNat < M ∧
        (x.2 : ℝ) / x.1 < (2 : ℝ)} = {(1, 1)} := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨ha, hb, hp, _, _⟩
        obtain ⟨rfl, rfl⟩ := prime_only_one ha hb hp
        simp
      · intro hh
        have hab : (a, b) = (1, 1) := mem_singleton_iff.mp hh
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        norm_num [binary_p, hM]
        exact Nat.prime_two
    rw [primeCount, heq, ncard_singleton]
  have hzero : Tendsto
      (fun M : ℕ ↦ (primeCount 3 p M (1 / 2) : ℝ) / primeCount 3 p M 2)
      atTop (𝓝 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (2 : ℕ)] with M hM
    simp only [hnone M, hone M hM, Nat.cast_zero, Nat.cast_one, zero_div]
  have hz := tendsto_nhds_unique hzero hl
  exact (div_pos (mass_pos (by norm_num)) (mass_pos (by norm_num))).ne' hz.symm
