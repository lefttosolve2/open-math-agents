import OMAStatements.S_oeis_a230073

namespace OMA.A230073
open OMA.S_oeis_a230073 Polynomial Finset


private theorem chord_weight (g : ℕ → ℝ) (hg : g 0 = 0) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i < j then g (j - i) else 0) =
      ∑ d ∈ range n, ((n : ℝ) - d) * g d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∑ i ∈ range n, g (n - i)) = ∑ i ∈ range n, g (i + 1) := by
      rw [← sum_range_reflect (fun i => g (i + 1)) n]
      apply sum_congr rfl
      intro i hi
      congr 1
      have := mem_range.mp hi
      omega
    have hrows : (∑ j ∈ range (n + 1), if n < j then g (j - n) else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      simp [show ¬ n < j by omega]
    rw [sum_range_succ, hrows, add_zero]
    simp_rw [sum_range_succ (fun j => if _ < j then g (j - _) else 0) n]
    rw [sum_add_distrib, ih]
    have he : (∑ i ∈ range n, if i < n then g (n - i) else 0) = ∑ i ∈ range n, g (n - i) :=
      sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
    rw [he, hs, sum_range_succ]
    have hshift : (∑ i ∈ range n, g (i + 1)) = (∑ i ∈ range n, g i) + g n := by
      calc
        _ = ∑ i ∈ range (n + 1), g i := by rw [sum_range_succ', hg, add_zero]
        _ = _ := sum_range_succ g n
    rw [hshift]
    push_cast
    simp_rw [show ∀ d : ℕ, ((n : ℝ) + 1 - d) * g d = ((n : ℝ) - d) * g d + g d by
      intro d; ring, sum_add_distrib]
    ring

private theorem symmetric_weights (n : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0)
    (hs : ∀ d, 0 < d → d < n → f (n - d) = f d) :
    (∑ d ∈ range n, ((n : ℝ) - d) * (2 * f d)) = n * (∑ d ∈ range n, f d) := by
  cases n with
  | zero => simp
  | succ m =>
    have hreflect : (∑ d ∈ range (m + 1), ((m + 1 : ℕ) - (d : ℝ)) * f d) =
        ∑ d ∈ range (m + 1), (d : ℝ) * f d := by
      rw [sum_range_succ' (fun d => ((m + 1 : ℕ) - (d : ℝ)) * f d),
        sum_range_succ' (fun d => (d : ℝ) * f d)]
      simp only [hf, mul_zero, add_zero]
      rw [← sum_range_reflect (fun d => ((d + 1 : ℕ) : ℝ) * f (d + 1)) m]
      apply sum_congr rfl
      intro d hd
      have hlt := mem_range.mp hd
      have hi : m - 1 - d + 1 = m + 1 - (d + 1) := by omega
      rw [hi, hs _ (by omega) (by omega), Nat.cast_sub (by omega)]
    have hsum := congrArg (fun x : ℝ => x + ∑ d ∈ range (m + 1), ((m + 1 : ℕ) - (d : ℝ)) * f d) hreflect
    rw [← sum_add_distrib, ← sum_add_distrib] at hsum
    simp_rw [← add_mul, add_sub_cancel] at hsum
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl ?_) (hsum.trans (sum_congr rfl ?_))
    · intro d hd
      ring
    · intro d hd
      ring

private theorem chord_over_n {n : ℕ} (hn : 0 < n) :
    chordSum n / n = Real.cos (Real.pi / (2 * n)) / Real.sin (Real.pi / (2 * n)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let f (d : ℕ) := Real.sin (Real.pi * d / n)
  have hf : f 0 = 0 := by simp [f]
  have hs (d : ℕ) (_ : 0 < d) (hd : d < n) : f (n - d) = f d := by
    have he : Real.pi * ((n - d : ℕ) : ℝ) / n = Real.pi - Real.pi * d / n := by
      rw [Nat.cast_sub hd.le]
      field_simp
    exact (congrArg Real.sin he).trans (Real.sin_pi_sub _)
  have hweight : chordSum n = n * ∑ d ∈ range n, f d := by
    unfold chordSum
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range n, if i < j then 2 * f (j - i) else 0 := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        by_cases h : i < j
        · simp [h, f, Nat.cast_sub h.le]
        · simp [h]
      _ = _ := (chord_weight (fun d => 2 * f d) (by simp [hf]) n).trans
        (symmetric_weights n f hf hs)
  have htheta : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have htheta' : Real.pi / (2 * (n : ℝ)) < Real.pi := by
    apply (div_lt_iff₀ (by positivity)).2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin := (Real.sin_pos_of_pos_of_lt_pi htheta htheta').ne'
  have hsine := Real.sin_mul_sum_sin n (Real.pi / n) 0
  have h1 : (n : ℝ) * (Real.pi / n) / 2 = Real.pi / 2 := by field_simp
  have h2 : ((n : ℝ) - 1) * (Real.pi / n) / 2 + 0 =
      Real.pi / 2 - Real.pi / (2 * (n : ℝ)) := by field_simp; ring
  have h3 : (Real.pi / (n : ℝ)) / 2 = Real.pi / (2 * (n : ℝ)) := by ring
  rw [h1, h2, h3, Real.sin_pi_div_two, one_mul, Real.sin_pi_div_two_sub] at hsine
  have he : (∑ d ∈ range n, Real.sin (Real.pi / n * d + 0)) = ∑ d ∈ range n, f d := by
    apply sum_congr rfl
    intro d hd
    simp [f, div_mul_eq_mul_div]
  rw [he] at hsine
  rw [hweight, mul_div_cancel_left₀ _ hnR, eq_div_iff hsin, mul_comm]
  exact hsine


private noncomputable def candidate (m : ℕ) : ℚ[X] :=
  ∑ i ∈ range (m + 1), C ((-1 : ℚ) ^ i * ((2 * m).choose (2 * i) : ℚ)) * X ^ i

private theorem sum_even_indices (f : ℕ → ℂ) (m : ℕ) :
    (∑ i ∈ range (2 * m + 1), if Even i then f i else 0) =
      ∑ j ∈ range (m + 1), f (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ (fun j => f (2 * j)) (m + 1)]
    simp [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private theorem candidate_eval (m : ℕ) (z : ℂ) :
    aeval (-(z ^ 2)) (candidate m) = ((1 + z) ^ (2 * m) + (1 - z) ^ (2 * m)) / 2 := by
  have hbin (w : ℂ) : (1 + w) ^ (2 * m) =
      ∑ i ∈ range (2 * m + 1), ((2 * m).choose i : ℂ) * w ^ i := by
    rw [add_comm 1 w, add_pow]
    simp [mul_comm]
  calc
    aeval (-(z ^ 2)) (candidate m) =
        ∑ j ∈ range (m + 1), ((2 * m).choose (2 * j) : ℂ) * z ^ (2 * j) := by
      rw [candidate, map_sum]
      apply sum_congr rfl
      intro j hj
      simp only [map_mul, map_pow, aeval_X, map_neg, map_one, map_natCast]
      rw [mul_right_comm, ← mul_pow, neg_mul_neg, one_mul, ← pow_mul, mul_comm]
    _ = ∑ i ∈ range (2 * m + 1), if Even i then ((2 * m).choose i : ℂ) * z ^ i else 0 :=
      (sum_even_indices (fun i => ((2 * m).choose i : ℂ) * z ^ i) m).symm
    _ = _ := by
      rw [sub_eq_add_neg, hbin z, hbin (-z), ← sum_add_distrib, sum_div]
      apply sum_congr rfl
      intro i hi
      by_cases h : Even i
      · rw [if_pos h, h.neg_pow]
        ring
      · have ho := Nat.not_even_iff_odd.mp h
        rw [if_neg h, ho.neg_pow]
        ring

private theorem candidate_top (m : ℕ) : (candidate m).coeff m = (-1 : ℚ) ^ m := by
  rw [candidate, finsetSum_coeff, sum_eq_single m]
  · rw [coeff_C_mul_X_pow]
    simp
  · intro i hi him
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm him)]
  · intro hm
    exact (hm (mem_range.mpr (by omega))).elim

private theorem candidate_degree (m : ℕ) : (candidate m).natDegree = m := by
  have hu : (candidate m).natDegree ≤ m := by
    rw [candidate, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro i hi
    have hne : j ≠ i := by have := mem_range.mp hi; omega
    rw [coeff_C_mul_X_pow, if_neg hne]
  exact le_antisymm hu (le_natDegree_of_ne_zero (by simp [candidate_top]))

private theorem candidate_monic {m : ℕ} (hm : Even m) : (candidate m).Monic := by
  unfold Monic leadingCoeff
  rw [candidate_degree, candidate_top, hm.neg_pow, one_pow]


-- If alpha = -(zeta + 1)^2/(zeta - 1)^2, an equation of degree d for alpha
-- clears to a nonzero equation of degree at most 2*d for zeta.
private theorem lift_degree (ζ α : ℂ) (hα : -((ζ + 1) ^ 2) = α * (ζ - 1) ^ 2)
    (P : ℚ[X]) (hP : P.Monic) (hroot : aeval α P = 0) :
    (minpoly ℚ ζ).natDegree ≤ 2 * P.natDegree := by
  let d := P.natDegree
  let U : ℚ[X] := -((X + 1) ^ 2)
  let V : ℚ[X] := (X - 1) ^ 2
  let Q : ℚ[X] := ∑ i ∈ range (d + 1), C (P.coeff i) * U ^ i * V ^ (d - i)
  have hUdeg : U.natDegree ≤ 2 := by
    have h : (X + 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℚ)
    simpa [U, natDegree_neg] using natDegree_pow_le_of_le 2 h.le
  have hVdeg : V.natDegree ≤ 2 := by
    have h : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
    simpa [V] using natDegree_pow_le_of_le 2 h.le
  have hdeg : Q.natDegree ≤ 2 * d := by
    unfold Q
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' : i ≤ d := by simpa using mem_range.mp hi
    calc
      _ ≤ (C (P.coeff i) * U ^ i).natDegree + (V ^ (d - i)).natDegree := natDegree_mul_le
      _ ≤ (C (P.coeff i)).natDegree + (U ^ i).natDegree + (V ^ (d - i)).natDegree :=
        Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 0 + i * 2 + (d - i) * 2 := by
        simp only [natDegree_C, zero_add]
        exact Nat.add_le_add (natDegree_pow_le_of_le _ hUdeg) (natDegree_pow_le_of_le _ hVdeg)
      _ = _ := by omega
  have hQone : aeval (1 : ℚ) Q = (-4 : ℚ) ^ d := by
    dsimp only [Q]
    rw [map_sum, sum_eq_single d]
    · simp [U, V, d, hP.coeff_natDegree]
      ring
    · intro i hi hid
      have hs : d - i ≠ 0 := by have := mem_range.mp hi; omega
      simp [V, hs]
    · intro hi
      exact (hi (mem_range.mpr (by omega))).elim
  have hQne : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hQone
    exact (pow_ne_zero _ (by norm_num : (-4 : ℚ) ≠ 0)) hQone.symm
  have huv : aeval ζ U = α * aeval ζ V := by simpa [U, V] using hα
  have hQroot : aeval ζ Q = 0 := by
    calc
      aeval ζ Q = ∑ i ∈ range (d + 1), (aeval α (C (P.coeff i) * X ^ i)) * (aeval ζ V) ^ d := by
        dsimp only [Q]
        rw [map_sum]
        apply sum_congr rfl
        intro i hi
        have hi' : i ≤ d := by simpa using mem_range.mp hi
        simp only [map_mul, aeval_C, aeval_X, map_pow, huv, mul_pow]
        have hpow : (aeval ζ V) ^ i * (aeval ζ V) ^ (d - i) = (aeval ζ V) ^ d := by
          rw [← pow_add, Nat.add_sub_of_le hi']
        calc
          _ = (algebraMap ℚ ℂ) (P.coeff i) * α ^ i *
              ((aeval ζ V) ^ i * (aeval ζ V) ^ (d - i)) := by ring
          _ = _ := by rw [hpow]
      _ = aeval α P * (aeval ζ V) ^ d := by
        rw [← sum_mul, ← map_sum, ← P.as_sum_range_C_mul_X_pow]
      _ = 0 := by simp [hroot]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ ζ hQroot) hQne).trans hdeg


private noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / (n : ℂ))

private theorem zeta_pow {n : ℕ} (hn : 0 < n) : zeta n ^ n = -1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℂ) * (Real.pi * Complex.I / (n : ℂ)) = Real.pi * Complex.I := by
    field_simp
  rw [zeta, ← Complex.exp_nat_mul, he, Complex.exp_pi_mul_I]

private theorem zeta_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zeta n) (2 * n) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (2 : ℂ) * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ) =
      Real.pi * Complex.I / (n : ℂ) := by
    push_cast
    field_simp
  simpa only [zeta, he] using Complex.isPrimitiveRoot_exp (2 * n) (by omega)

private theorem sqLhat_zeta {n : ℕ} (hn : 0 < n) :
    (sqLhat n : ℂ) = -(((zeta n + 1) / (zeta n - 1)) ^ 2) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Complex.exp (2 * Complex.I * ((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ)) = zeta n := by
    unfold zeta
    congr 1
    push_cast
    field_simp
  rw [sqLhat, chord_over_n hn, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_cos,
    Complex.ofReal_sin, ← Complex.cot, Complex.cot_eq_exp_ratio, he]
  simp only [div_pow, mul_pow, Complex.I_sq, show 1 - zeta n = -(zeta n - 1) by ring,
    neg_sq, neg_one_mul, div_neg_eq_neg_div]

private theorem zeta_ne_one {n : ℕ} (hn : 0 < n) : zeta n ≠ 1 := by
  intro h
  have := zeta_pow hn
  norm_num [h] at this

private theorem candidate_root {m : ℕ} (hm : 0 < m) :
    aeval (sqLhat (2 * m) : ℂ) (candidate m) = 0 := by
  let n := 2 * m
  have hn : 0 < n := by dsimp [n]; omega
  let z := (zeta n + 1) / (zeta n - 1)
  have hne : zeta n - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hn)
  have hp : 1 + z = (2 * zeta n) / (zeta n - 1) := by
    dsimp [z]
    field_simp
    ring
  have hq : 1 - z = (-2) / (zeta n - 1) := by
    dsimp [z]
    field_simp
    ring
  have he : Even n := ⟨m, by dsimp [n]; omega⟩
  change aeval (sqLhat n : ℂ) (candidate m) = 0
  rw [sqLhat_zeta hn, candidate_eval]
  change ((1 + z) ^ n + (1 - z) ^ n) / 2 = 0
  rw [hp, hq, div_pow, div_pow, mul_pow, zeta_pow hn, he.neg_pow]
  ring

private theorem minpoly_result (k : ℕ) (hk : 1 ≤ k) :
    minpoly ℚ (sqLhat (2 * 2 ^ k)) = candidate (2 ^ k) := by
  let m := 2 ^ k
  let n := 2 * m
  let α : ℂ := sqLhat n
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; omega
  have hme : Even m := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ⟨2 ^ j, by dsimp [m]; rw [hj, pow_succ]; omega⟩
  have hmon := candidate_monic hme
  have hroot : aeval α (candidate m) = 0 := candidate_root hm
  have hmin_monic : (minpoly ℚ α).Monic := minpoly.monic ⟨candidate m, hmon, hroot⟩
  have hor : 2 * n = 2 ^ (k + 2) := by simp [n, m, pow_add]; ring
  have htot : (2 * n).totient = n := by
    rw [hor, Nat.totient_prime_pow Nat.prime_two (by omega), show k + 2 - 1 = k + 1 by omega]
    simp [n, m, pow_succ, mul_comm]
  let _ : NeZero (2 * n) := ⟨by omega⟩
  have hcyc := (zeta_primitive hn).minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat (by omega : 0 < 2 * n))
  have hzdeg : (minpoly ℚ (zeta n)).natDegree = n := by
    rw [← hcyc, natDegree_cyclotomic, htot]
  have htransform : -((zeta n + 1) ^ 2) = α * (zeta n - 1) ^ 2 := by
    have hne : zeta n - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hn)
    dsimp [α]
    rw [sqLhat_zeta hn]
    field_simp
  have hlift := lift_degree (zeta n) α htransform (minpoly ℚ α) hmin_monic (minpoly.aeval ℚ α)
  rw [hzdeg] at hlift
  have hdeg : (candidate m).natDegree ≤ (minpoly ℚ α).natDegree := by
    rw [candidate_degree]
    dsimp only [n] at hlift
    omega
  have hcomplex := (eq_of_monic_of_dvd_of_natDegree_le hmin_monic hmon (minpoly.dvd ℚ α hroot) hdeg).symm
  have hreal : minpoly ℚ α = minpoly ℚ (sqLhat n) :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective _
  exact hreal.symm.trans hcomplex

end OMA.A230073

theorem OMA.solution : type_of% @OMA.S_oeis_a230073.main :=
  OMA.A230073.minpoly_result
