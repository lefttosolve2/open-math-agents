import OMAStatements.S_oeis_a124571

open Filter OMA.S_oeis_a124571

private lemma mono (d : ℕ) : Monotone (fun k => (stage k).coeff d) :=
  monotone_nat_of_le_succ fun k => by simp [stage]

private lemma mul_c (j s t : ℕ) :
    (stage j).coeff s * (stage j).coeff t ≤ (stage (j + 1)).coeff (s + t + j) := by
  rw [stage, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul, pow_two, Polynomial.coeff_mul]
  exact (Finset.single_le_sum (f := fun x : ℕ × ℕ => (stage j).coeff x.1 * (stage j).coeff x.2)
    (fun _ _ => Nat.zero_le _) (by simp : (s, t) ∈ Finset.antidiagonal (s + t))).trans
    (Nat.le_add_left _ _)

private lemma balanced (K d : ℕ) : ∀ h M, 2 ^ h ≤ M → M ≤ 2 ^ (h + 1) →
    ∃ t, t + (K + h + 1) + 1 = M * (d + K) + 2 ^ (h + 1) ∧
      (stage K).coeff d ^ M ≤ (stage (K + h + 1)).coeff t
  | 0, M, hlo, hhi => by
    rcases (show M = 1 ∨ M = 2 by omega) with rfl | rfl
    · exact ⟨d, by ring, by simpa using mono d (Nat.le_succ K)⟩
    · exact ⟨d + d + K, by ring, by simpa [pow_two] using mul_c K d d⟩
  | h + 1, M, hlo, hhi => by
    have hlo' : 2 ^ h * 2 ≤ M := by simpa [pow_succ] using hlo
    have hhi' : M ≤ 2 ^ (h + 1) * 2 := by simpa [pow_succ] using hhi
    obtain ⟨s, hs, hcs⟩ := balanced K d h (M / 2) (by omega) (by omega)
    obtain ⟨t, ht, hct⟩ := balanced K d h (M - M / 2) (by omega) (by omega)
    have hM : M / 2 + (M - M / 2) = M := by omega
    refine ⟨s + t + (K + h + 1), ?_, ?_⟩
    · rw [← hM, Nat.add_mul, pow_succ (2 : ℕ) (h + 1)]; omega
    · rw [← hM, pow_add]; exact (Nat.mul_le_mul hcs hct).trans (mul_c _ s t)

theorem OMA.solution : type_of% @OMA.S_oeis_a124571.main := by
  have hphi := Real.one_lt_goldenRatio
  have hsq := Real.goldenRatio_sq
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨v, hv₁, hvφ⟩ := exists_between (max_lt hl hphi)
    have hv : 1 < v := (le_max_right l 1).trans_lt hv₁
    obtain ⟨w, hvw, hwφ⟩ := exists_between hvφ
    have hw : 1 < w := hv.trans hvw
    have hv0 : 0 < v := by linarith
    have hw0 : 0 < w := by linarith
    have hcrit : 1 < 1 / w + (1 / w) ^ 2 := by
      have : w ^ 2 < w + 1 := by
        nlinarith [mul_pos (sub_pos.mpr hwφ) (show 0 < w + Real.goldenRatio - 1 by linarith)]
      field_simp; linarith
    obtain ⟨K, d, hB⟩ : ∃ K d, 1 < ((stage K).coeff d : ℝ) * (1 / w) ^ (d + K + 2) := by
      let r := 1 / w
      have hr : 0 < r := by positivity
      let t := Real.goldenRatio - 1
      have ht0 : 0 < t := by linarith
      have ht : t + t ^ 2 = 1 := by dsimp [t]; nlinarith
      have htr : t < r := by by_contra! h; nlinarith [mul_self_le_mul_self hr.le h]
      let q := t / r
      have hq0 : 0 < q := div_pos ht0 hr
      have hq1 : q < 1 := (div_lt_one hr).2 htr
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < t * r ^ 2 * (1 - q) by positivity) hq1
      by_contra! h
      have ceval : ∀ k, t ^ k * (stage k).eval₂ (Nat.castRingHom ℝ) t = t := fun k => by
        induction k with
        | zero => simp [stage]
        | succ k ih =>
          simp only [stage, Polynomial.eval₂_add, Polynomial.eval₂_mul,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, pow_succ t k]
          calc _ = t * (t ^ k * (stage k).eval₂ (Nat.castRingHom ℝ) t) +
                t * (t ^ k * (stage k).eval₂ (Nat.castRingHom ℝ) t) ^ 2 := by ring
            _ = t := by rw [ih]; nlinarith
      let N := (stage K).natDegree + 1
      have sb : t * r ^ 2 ≤ (∑ i ∈ Finset.range N, q ^ i) * q ^ K := by
        calc t * r ^ 2 = (stage K).eval₂ (Nat.castRingHom ℝ) t * t ^ K * r ^ 2 := by
              rw [mul_comm _ (t ^ K), ceval]
          _ = ∑ i ∈ Finset.range N, ((stage K).coeff i : ℝ) * t ^ i * t ^ K * r ^ 2 := by
              rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul, Finset.sum_mul]; rfl
          _ ≤ ∑ i ∈ Finset.range N, q ^ i * q ^ K := Finset.sum_le_sum fun i _ => by
              have : ((stage K).coeff i : ℝ) * t ^ i * t ^ K * r ^ 2 =
                  ((stage K).coeff i : ℝ) * r ^ (i + K + 2) * (q ^ i * q ^ K) := by
                simp only [q, div_pow, pow_add]; field_simp
              rw [this]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (h K i) (by positivity : 0 ≤ q ^ i * q ^ K)
          _ = _ := (Finset.sum_mul ..).symm
      have gb : (∑ i ∈ Finset.range N, q ^ i) * (1 - q) ≤ 1 := by
        rw [geom_sum_mul_neg]; linarith [pow_nonneg hq0.le N]
      nlinarith [mul_le_mul_of_nonneg_right sb (sub_pos.mpr hq1).le,
        mul_le_mul_of_nonneg_right gb (pow_nonneg hq0.le K)]
    let D := d + K + 2
    have hD : 0 < D := by omega
    have hpw : w ^ D < ((stage K).coeff d : ℝ) := by
      change 1 < ((stage K).coeff d : ℝ) * (1 / w) ^ D at hB
      rwa [div_pow, one_pow, ← div_eq_mul_one_div, lt_div_iff₀ (pow_pos hw0 D), one_mul] at hB
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hv0).2 hvw)).eventually_gt_atTop (w ^ D),
      eventually_ge_atTop D] with n hn hnD
    have hnpos : 0 < n := hD.trans_le hnD
    have hpack : (stage K).coeff d ^ (n / D) ≤ a n := by
      let M := n / D
      have hM : 1 ≤ M := Nat.div_pos hnD hD
      let h := Nat.log 2 M
      have h1 : 2 ^ h ≤ M := Nat.pow_log_le_self 2 (by omega)
      obtain ⟨t, ht, hc⟩ := balanced K d h M h1 (Nat.lt_pow_succ_log_self (by decide) M).le
      have htn : t + (K + h + 1) + 1 ≤ n := by
        have : 2 ^ (h + 1) ≤ M * 2 := by rw [pow_succ]; omega
        have : (d + K + 2) * M ≤ n := Nat.mul_div_le n D
        calc t + (K + h + 1) + 1 = M * (d + K) + 2 ^ (h + 1) := ht
          _ ≤ M * (d + K) + M * 2 := by omega
          _ = (d + K + 2) * M := by ring
          _ ≤ n := this
      let k := n - t - 1
      have h1k : 1 ≤ (stage k).coeff 1 := by simpa [stage] using mono 1 (Nat.zero_le k)
      exact hc.trans ((mono t (by dsimp [k]; omega)).trans
        ((by simpa using Nat.mul_le_mul_left _ h1k : (stage k).coeff t ≤ (stage k).coeff t * (stage k).coeff 1).trans
        ((mul_c k t 1).trans (by rw [show t + 1 + k = n by dsimp [k]; omega]; exact mono n (by dsimp [k]; omega)))))
    have hest : w ^ (D * (n / D)) ≤ (a n : ℝ) := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg hw0.le _) hpw.le _).trans (by exact_mod_cast hpack)
    have hbound : w ^ n ≤ (a n : ℝ) * w ^ D := by
      calc w ^ n = w ^ (D * (n / D)) * w ^ (n % D) := by rw [← pow_add, Nat.div_add_mod]
        _ ≤ (a n : ℝ) * w ^ D :=
          mul_le_mul hest (pow_le_pow_right₀ hw.le (Nat.mod_lt _ hD).le) (pow_nonneg hw0.le _) (by positivity)
    rw [div_pow, lt_div_iff₀ (pow_pos hv0 n)] at hn
    have hlower : v ^ n < (a n : ℝ) :=
      lt_of_mul_lt_mul_right (by nlinarith [hn.trans_le hbound]) (pow_nonneg hw0.le _)
    have hh := Real.rpow_lt_rpow (pow_nonneg hv0.le _) hlower (by positivity : 0 < 1 / (n : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast hv0.le hnpos.ne'] at hh
    exact ((le_max_left l 1).trans_lt hv₁).trans (by simpa only [one_div] using hh)
  · intro u hu
    obtain ⟨t, htφ, htu⟩ := exists_between hu
    have ht0 : 0 < t := by linarith
    let x := 1 / t
    have hx : 0 < x := by positivity
    let q := x * (1 + x)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      have : t + 1 < t ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr htφ) (show 0 < t + Real.goldenRatio - 1 by linarith)]
      dsimp [q, x]; field_simp; linarith
    let s (n : ℕ) : ℝ := (stage n).eval₂ (Nat.castRingHom ℝ) x
    have ss (n : ℕ) : s (n + 1) = s n * (1 + x ^ n * s n) := by
      simp [s, stage, Polynomial.eval₂_pow]; ring
    have sn (n : ℕ) : 0 ≤ s n := by
      induction n with
      | zero => simp [s, stage, hx.le]
      | succ n ih => rw [ss]; positivity
    have tu (n : ℕ) : x ^ n * s n ≤ x * q ^ n := by
      induction n with
      | zero => simp [s, stage]
      | succ n ih =>
        have small : x ^ n * s n ≤ x := ih.trans (by
          simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le (n := n)) hx.le)
        calc x ^ (n + 1) * s (n + 1) = (x ^ n * s n) * (x * (1 + x ^ n * s n)) := by
              rw [ss, pow_succ]; ring
          _ ≤ (x * q ^ n) * q := mul_le_mul ih
              (mul_le_mul_of_nonneg_left (by linarith) hx.le) (by have := sn n; positivity) (by positivity)
          _ = x * q ^ (n + 1) := by ring
    let K := x / (1 - q)
    have hKq : K * (1 - q) = x := div_mul_cancel₀ _ (sub_pos.mpr hq1).ne'
    have bnd (n : ℕ) : s n ≤ x * Real.exp (K * (1 - q ^ n)) := by
      induction n with
      | zero => simp [s, stage]
      | succ n ih =>
        calc s (n + 1) = s n * (1 + x ^ n * s n) := ss n
          _ ≤ x * Real.exp (K * (1 - q ^ n)) * Real.exp (x * q ^ n) :=
            mul_le_mul ih (by linarith [tu n, Real.add_one_le_exp (x * q ^ n)]) (by have := sn n; positivity) (by positivity)
          _ = x * Real.exp (K * (1 - q ^ (n + 1))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; rw [pow_succ]; linear_combination -(q ^ n) * hKq
    let C := x * Real.exp K
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ht0).2 htu)).eventually_gt_atTop C,
      eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hC : (a n : ℝ) * x ^ n ≤ C := by
      have cbd : (a n : ℝ) * x ^ n ≤ s n := by
        dsimp [s, a]
        rw [Polynomial.eval₂_eq_sum_range' (n := max n (stage n).natDegree + 1) (Nat.castRingHom ℝ) (by omega) x]
        exact Finset.single_le_sum (f := fun i => ((stage n).coeff i : ℝ) * x ^ i)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
      exact cbd.trans ((bnd n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [div_pos hx (sub_pos.mpr hq1), pow_nonneg hq0 n])) hx.le))
    have h := hC.trans_lt hn
    rw [div_pow, div_pow, one_pow, ← div_eq_mul_one_div, div_lt_div_iff_of_pos_right (pow_pos ht0 n)] at h
    have hh := Real.rpow_lt_rpow (by positivity : 0 ≤ (a n : ℝ)) h (by positivity : 0 < 1 / (n : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast (ht0.trans htu).le hnpos.ne'] at hh
    simpa only [one_div] using hh
