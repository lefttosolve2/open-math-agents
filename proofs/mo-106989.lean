import OMAStatements.S_mo_106989
open OMA.S_mo_106989

private lemma mo106989_recip {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    1 / (n : ℝ) ≤ 1 / (m : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)

private lemma mo106989_sorted (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) < 1) :
    1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) ≤ 41 / 42 := by
  by_cases hp4 : 4 ≤ p
  · have a := mo106989_recip (m := 4) (n := p) (by decide) hp4
    have b := mo106989_recip (m := 4) (n := q) (by decide) (by omega)
    have c := mo106989_recip (m := 4) (n := r) (by decide) (by omega)
    norm_num at a b c ⊢
    linarith
  interval_cases p
  · exfalso
    norm_num at h
    have a : 0 ≤ (q : ℝ)⁻¹ := by positivity
    have b : 0 ≤ (r : ℝ)⁻¹ := by positivity
    linarith
  · by_cases hq5 : 5 ≤ q
    · have a := mo106989_recip (m := 5) (n := q) (by decide) hq5
      have b := mo106989_recip (m := 5) (n := r) (by decide) (by omega)
      norm_num at a b ⊢
      linarith
    interval_cases q
    · norm_num at h
      have a : 0 ≤ 1 / (r : ℝ) := by positivity
      linarith
    · have hr7 : 7 ≤ r := by
        by_contra hn
        have hr6 : r ≤ 6 := by omega
        have a := mo106989_recip (m := r) (n := 6) (by omega) hr6
        norm_num at a h
        linarith
      have a := mo106989_recip (m := 7) (n := r) (by decide) hr7
      norm_num at a ⊢
      linarith
    · have hr5 : 5 ≤ r := by
        by_contra hn
        have he : r = 4 := by omega
        subst r
        norm_num at h
      have a := mo106989_recip (m := 5) (n := r) (by decide) hr5
      norm_num at a ⊢
      linarith
  · by_cases hq4 : 4 ≤ q
    · have a := mo106989_recip (m := 4) (n := q) (by decide) hq4
      have b := mo106989_recip (m := 4) (n := r) (by decide) (by omega)
      norm_num at a b ⊢
      linarith
    have he : q = 3 := by omega
    subst q
    have hr4 : 4 ≤ r := by
      by_contra hn
      have he : r = 3 := by omega
      subst r
      norm_num at h
    have a := mo106989_recip (m := 4) (n := r) (by decide) hr4
    norm_num at a ⊢
    linarith

private lemma mo106989_gap (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) < 1) :
    1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) ≤ 41 / 42 := by
  rcases le_total p q with hpq | hqp <;>
    rcases le_total p r with hpr | hrp <;>
    rcases le_total q r with hqr | hrq
  all_goals
    first
    | exact mo106989_sorted p q r hp hpq hqr h
    | have h' := mo106989_sorted p r q hp hpr hrq (by linarith)
      linarith
    | have h' := mo106989_sorted q p r hq hqp hpr (by linarith)
      linarith
    | have h' := mo106989_sorted q r p hq hqr hrp (by linarith)
      linarith
    | have h' := mo106989_sorted r p q hr hrp hpq (by linarith)
      linarith
    | have h' := mo106989_sorted r q p hr hrq hqp (by linarith)
      linarith

private lemma mo106989_rad_pow (x n : ℕ) (hx : 0 < x) (hn : 0 < n) :
    rad (x ^ n) ≤ x := by
  unfold rad
  have he : (x ^ n).primeFactors = x.primeFactors := by
    ext d
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hd, hdiv, _⟩
      exact ⟨hd, hd.dvd_of_dvd_pow hdiv, hx.ne'⟩
    · rintro ⟨hd, hdiv, _⟩
      exact ⟨hd, dvd_trans hdiv (dvd_pow_self x hn.ne'), pow_ne_zero _ hx.ne'⟩
  rw [he]
  apply Nat.le_of_dvd hx
  exact Nat.prod_primeFactors_dvd x

private lemma mo106989_base_le {x n c : ℕ} (hx : 0 < x) (hn : 0 < n)
    (h : x ^ n ≤ c) : (x : ℝ) ≤ (c : ℝ) ^ (1 / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h' : (x : ℝ) ^ n ≤ (c : ℝ) := by exact_mod_cast h
  calc
    (x : ℝ) = ((x : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [mul_one_div_cancel hn', Real.rpow_one]
    _ ≤ (c : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) h' (by positivity)

private lemma mo106989_exp_le {x n : ℕ} (hx : 1 < x) : n ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < x ^ n := pow_pos (by omega) _
    have hmul := Nat.mul_le_mul_left (x ^ n) (show 2 ≤ x by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_106989.main := by
  intro habc
  obtain ⟨K, hK, hbound⟩ := habc (1 / 82) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ (84 : ℝ))
  refine ⟨N, ?_⟩
  intro x y z p q r hx hy hz hp hq hr hcop heq hsum
  let c : ℕ := z ^ r
  let C : ℝ := c
  have ha : x ^ p ≤ c := by dsimp [c]; omega
  have hb : y ^ q ≤ c := by dsimp [c]; omega
  have hcz : z ^ r ≤ c := le_rfl
  have hC : 1 ≤ C := by
    change (1 : ℝ) ≤ (c : ℝ)
    exact_mod_cast (show 1 ≤ c from pow_pos (show 0 < z by omega) _)
  have hxp : 0 < x ^ p := pow_pos (by omega) _
  have hyq : 0 < y ^ q := pow_pos (by omega) _
  have hab := hbound (x ^ p) (y ^ q) c hxp hyq hcop heq
  have hradN : rad (x ^ p) * rad (y ^ q) * rad c ≤ x * y * z :=
    Nat.mul_le_mul
      (Nat.mul_le_mul (mo106989_rad_pow x p (by omega) hp)
        (mo106989_rad_pow y q (by omega) hq))
      (mo106989_rad_pow z r (by omega) hr)
  have hradR : ((rad (x ^ p) * rad (y ^ q) * rad c : ℕ) : ℝ) ≤
      (x : ℝ) * (y : ℝ) * (z : ℝ) := by exact_mod_cast hradN
  let s : ℝ := 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)
  have hprod : (x : ℝ) * (y : ℝ) * (z : ℝ) ≤ C ^ s := by
    dsimp [s]
    rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
    exact mul_le_mul
      (mul_le_mul (mo106989_base_le (by omega) hp ha)
        (mo106989_base_le (by omega) hq hb) (by positivity) (by positivity))
      (mo106989_base_le (by omega) hr hcz) (by positivity) (by positivity)
  have hgap : s ≤ 41 / 42 := mo106989_gap p q r hp hq hr hsum
  have hexp : s * (1 + 1 / 82) ≤ (83 / 84 : ℝ) := by linarith
  have hCp : 0 < C := by linarith
  have hineq : C ≤ K * C ^ (83 / 84 : ℝ) := calc
    C ≤ K * ((rad (x ^ p) * rad (y ^ q) * rad c : ℕ) : ℝ) ^ (1 + (1 / 82 : ℝ)) := hab
    _ ≤ K * (C ^ s) ^ (1 + (1 / 82 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hradR.trans hprod) (by norm_num)) hK.le
    _ = K * C ^ (s * (1 + (1 / 82 : ℝ))) := by rw [Real.rpow_mul hCp.le]
    _ ≤ K * C ^ (83 / 84 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hC hexp) hK.le
  have hsmall : C ^ (1 / 84 : ℝ) ≤ K := by
    have h : C ^ (1 / 84 : ℝ) * C ^ (83 / 84 : ℝ) ≤ K * C ^ (83 / 84 : ℝ) := by
      rw [← Real.rpow_add hCp, show (1 / 84 + 83 / 84 : ℝ) = 1 by norm_num, Real.rpow_one]
      exact hineq
    exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hCp (83 / 84 : ℝ))
  have hfinal : C ≤ K ^ (84 : ℝ) := calc
    C = (C ^ (1 / 84 : ℝ)) ^ (84 : ℝ) := by
      rw [← Real.rpow_mul hCp.le, show (1 / 84 * 84 : ℝ) = 1 by norm_num, Real.rpow_one]
    _ ≤ K ^ (84 : ℝ) := Real.rpow_le_rpow (by positivity) hsmall (by norm_num)
  have hcN : c ≤ N := by
    have h : (c : ℝ) ≤ (N : ℝ) := hfinal.trans hN.le
    exact_mod_cast h
  have hbase (u n : ℕ) (hu : 1 < u) (hn : 0 < n) : u ≤ u ^ n := by
    exact Nat.le_of_dvd (pow_pos (by omega) _) (dvd_pow_self u hn.ne')
  exact ⟨(hbase x p hx hp).trans (ha.trans hcN), (hbase y q hy hq).trans (hb.trans hcN),
    (hbase z r hz hr).trans hcN, (mo106989_exp_le hx).trans (ha.trans hcN),
    (mo106989_exp_le hy).trans (hb.trans hcN), (mo106989_exp_le hz).trans hcN⟩
