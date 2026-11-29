import OMAStatements.S_oeis_a326805

/-!
# Proof of OEIS A326805

We prove Kotesovec's conjecture `a n ~ 2 * n * exp n` as `n -> infinity`, where
`a n = floor (sum_{k >= 0} n^(sqrt k) / Gamma (sqrt k + 1))`.

The proof avoids integrals and Stirling's formula:
1. Log-convexity of `Real.Gamma` (`Real.convexOn_log_Gamma`) bounds `Gamma (m + theta + 1)`
   between `m! * m^theta` (for `m >= 1`) and `m! * (m + 1)^theta` for `theta in [0, 1]`.
2. Grouping `k : Nat` into blocks `[m^2, (m + 1)^2)` of size `2 * m + 1` where
   `sqrt k = m + theta` with `theta in [0, 1)` yields pointwise bounds in terms of
   `u n m = n^m / m!`.
3. Summing the blocks against `sum u n m = exp n` and `sum m * u n m = n * exp n`
   squeezes `a n` between `(2 * n - 1) * (exp n - u n n) - 1` and
   `1 + (2 * n + 2) * (exp n + u n n)`.
4. An elementary product bound for `0 <= k <= Nat.sqrt n` gives
   `u n (n - k) >= (1 / 2) * u n n`, hence `u n n / exp n <= 2 / (Nat.sqrt n + 1) -> 0`,
   completing the squeeze.
-/

namespace OMA.P_oeis_a326805

open Filter Topology

private noncomputable def f (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) ^ t / Real.Gamma (t + 1)

private noncomputable def u (n m : ℕ) : ℝ :=
  (n : ℝ) ^ m / (m.factorial : ℝ)

private lemma u_nonneg (n m : ℕ) : 0 ≤ u n m := by
  unfold u
  positivity

private lemma f_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f n t := by
  unfold f
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) t)
    (Real.Gamma_pos_of_pos (by linarith)).le

private lemma f_zero (n : ℕ) : f n 0 = 1 := by
  simp [f, Real.Gamma_one]

private lemma gamma_upper (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.Gamma ((m : ℝ) + θ + 1) ≤ (m.factorial : ℝ) * ((m : ℝ) + 1) ^ θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hconv := Real.convexOn_log_Gamma.2 hm1 hm2 (by linarith : 0 ≤ 1 - θ) h0 (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hcomb : (1 - θ) * ((m : ℝ) + 1) + θ * ((m : ℝ) + 2) = (m : ℝ) + θ + 1 := by ring
  rw [hcomb] at hconv
  have hG1 : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
    exact Real.Gamma_nat_eq_factorial m
  have hG2 : Real.Gamma ((m : ℝ) + 2) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    have : (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [this, Real.Gamma_nat_eq_factorial (m + 1), Nat.factorial_succ]
    push_cast
    ring
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hGpos : 0 < Real.Gamma ((m : ℝ) + θ + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [hG1, hG2, Real.log_mul hm1.ne' hfac.ne'] at hconv
  have hlog : Real.log (Real.Gamma ((m : ℝ) + θ + 1)) ≤
      Real.log ((m.factorial : ℝ) * ((m : ℝ) + 1) ^ θ) := by
    rw [Real.log_mul hfac.ne' (Real.rpow_pos_of_pos hm1 θ).ne', Real.log_rpow hm1]
    linarith
  exact (Real.log_le_log_iff hGpos (mul_pos hfac (Real.rpow_pos_of_pos hm1 θ))).mp hlog

private lemma gamma_lower {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (h0 : 0 ≤ θ) :
    (m.factorial : ℝ) * (m : ℝ) ^ θ ≤ Real.Gamma ((m : ℝ) + θ + 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmtpos : (0 : ℝ) < (m : ℝ) + θ + 1 := by linarith
  have h1θ : (0 : ℝ) < 1 + θ := by linarith
  have hconv := Real.convexOn_log_Gamma.2 hmpos hmtpos
    (div_nonneg h0 h1θ.le) (div_nonneg zero_le_one h1θ.le)
    (by field_simp; ring)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hcomb : θ / (1 + θ) * (m : ℝ) + 1 / (1 + θ) * ((m : ℝ) + θ + 1) = (m : ℝ) + 1 := by
    field_simp
    ring
  rw [hcomb] at hconv
  have hmul : (1 + θ) * Real.log (Real.Gamma ((m : ℝ) + 1)) ≤
      θ * Real.log (Real.Gamma (m : ℝ)) + Real.log (Real.Gamma ((m : ℝ) + θ + 1)) := by
    have := mul_le_mul_of_nonneg_left hconv h1θ.le
    have h1 : (1 + θ) * (θ / (1 + θ) * Real.log (Real.Gamma (m : ℝ)) +
        1 / (1 + θ) * Real.log (Real.Gamma ((m : ℝ) + θ + 1))) =
        θ * Real.log (Real.Gamma (m : ℝ)) + Real.log (Real.Gamma ((m : ℝ) + θ + 1)) := by
      field_simp
    linarith
  have hGsucc : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
    Real.Gamma_add_one hmpos.ne'
  have hGmpos : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hmpos
  have hG1 : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial m
  have hlog_diff : Real.log (Real.Gamma ((m : ℝ) + 1)) - Real.log (Real.Gamma (m : ℝ)) =
      Real.log (m : ℝ) := by
    rw [hGsucc, Real.log_mul hmpos.ne' hGmpos.ne']
    ring
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hGpos : 0 < Real.Gamma ((m : ℝ) + θ + 1) := Real.Gamma_pos_of_pos hmtpos
  have hlog : Real.log ((m.factorial : ℝ) * (m : ℝ) ^ θ) ≤
      Real.log (Real.Gamma ((m : ℝ) + θ + 1)) := by
    rw [Real.log_mul hfac.ne' (Real.rpow_pos_of_pos hmpos θ).ne', Real.log_rpow hmpos]
    rw [← hG1, ← hlog_diff]
    linarith
  exact (Real.log_le_log_iff (mul_pos hfac (Real.rpow_pos_of_pos hmpos θ)) hGpos).mp hlog

private lemma f_ge_u_of_lt {n m : ℕ} (hmn : m < n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    u n m ≤ f n ((m : ℝ) + θ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hGpos : 0 < Real.Gamma ((m : ℝ) + θ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGu := gamma_upper m h0 h1
  have hpow : (n : ℝ) ^ ((m : ℝ) + θ) = (n : ℝ) ^ m * (n : ℝ) ^ θ := by
    rw [Real.rpow_add hn, Real.rpow_natCast]
  have hrat : 1 ≤ (n : ℝ) / ((m : ℝ) + 1) := by
    rw [one_le_div hm1]
    exact_mod_cast hmn
  have hrat_pow : 1 ≤ ((n : ℝ) / ((m : ℝ) + 1)) ^ θ := Real.one_le_rpow hrat h0
  have hdiv : ((n : ℝ) / ((m : ℝ) + 1)) ^ θ = (n : ℝ) ^ θ / ((m : ℝ) + 1) ^ θ :=
    Real.div_rpow hn.le hm1.le θ
  unfold f u
  rw [hpow]
  calc (n : ℝ) ^ m / (m.factorial : ℝ)
      ≤ ((n : ℝ) ^ m / (m.factorial : ℝ)) * (((n : ℝ) / ((m : ℝ) + 1)) ^ θ) :=
        le_mul_of_one_le_right (by positivity) hrat_pow
    _ = ((n : ℝ) ^ m * (n : ℝ) ^ θ) / ((m.factorial : ℝ) * ((m : ℝ) + 1) ^ θ) := by
        rw [hdiv]; ring
    _ ≤ ((n : ℝ) ^ m * (n : ℝ) ^ θ) / Real.Gamma ((m : ℝ) + θ + 1) :=
        div_le_div_of_nonneg_left (by positivity) hGpos hGu

private lemma f_ge_u_succ_of_ge {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    u n (m + 1) ≤ f n ((m : ℝ) + θ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hGpos : 0 < Real.Gamma ((m : ℝ) + θ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGu := gamma_upper m h0 h1
  have hpow : (n : ℝ) ^ ((m : ℝ) + θ) = (n : ℝ) ^ m * (n : ℝ) ^ θ := by
    rw [Real.rpow_add hn', Real.rpow_natCast]
  have hrat_le : (n : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm1]
    have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    linarith
  have hrat_pos : 0 < (n : ℝ) / ((m : ℝ) + 1) := div_pos hn' hm1
  have hrat_pow : (n : ℝ) / ((m : ℝ) + 1) ≤ ((n : ℝ) / ((m : ℝ) + 1)) ^ θ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le h1
  have hdiv : ((n : ℝ) / ((m : ℝ) + 1)) ^ θ = (n : ℝ) ^ θ / ((m : ℝ) + 1) ^ θ :=
    Real.div_rpow hn'.le hm1.le θ
  have hu_succ : u n (m + 1) = u n m * ((n : ℝ) / ((m : ℝ) + 1)) := by
    unfold u
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  rw [hu_succ]
  unfold f u
  rw [hpow]
  calc (n : ℝ) ^ m / (m.factorial : ℝ) * ((n : ℝ) / ((m : ℝ) + 1))
      ≤ ((n : ℝ) ^ m / (m.factorial : ℝ)) * (((n : ℝ) / ((m : ℝ) + 1)) ^ θ) :=
        mul_le_mul_of_nonneg_left hrat_pow (by positivity)
    _ = ((n : ℝ) ^ m * (n : ℝ) ^ θ) / ((m.factorial : ℝ) * ((m : ℝ) + 1) ^ θ) := by
        rw [hdiv]; ring
    _ ≤ ((n : ℝ) ^ m * (n : ℝ) ^ θ) / Real.Gamma ((m : ℝ) + θ + 1) :=
        div_le_div_of_nonneg_left (by positivity) hGpos hGu

private lemma f_le_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    f n ((m : ℝ) + θ) ≤ ((m : ℝ) + 1) / (m : ℝ) * u n (m + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hGl := gamma_lower hm h0
  have hpow : (n : ℝ) ^ ((m : ℝ) + θ) = (n : ℝ) ^ m * (n : ℝ) ^ θ := by
    rw [Real.rpow_add hn, Real.rpow_natCast]
  have hrat_ge : 1 ≤ (n : ℝ) / (m : ℝ) := by
    rw [one_le_div hmpos]
    exact Nat.cast_le.mpr hmn.le
  have hrat_pow : ((n : ℝ) / (m : ℝ)) ^ θ ≤ (n : ℝ) / (m : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hrat_ge h1
  have hdiv : ((n : ℝ) / (m : ℝ)) ^ θ = (n : ℝ) ^ θ / (m : ℝ) ^ θ :=
    Real.div_rpow hn.le hmpos.le θ
  have hu_eq : ((m : ℝ) + 1) / (m : ℝ) * u n (m + 1) = u n m * ((n : ℝ) / (m : ℝ)) := by
    unfold u
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hu_eq]
  unfold f u
  rw [hpow]
  calc ((n : ℝ) ^ m * (n : ℝ) ^ θ) / Real.Gamma ((m : ℝ) + θ + 1)
      ≤ ((n : ℝ) ^ m * (n : ℝ) ^ θ) / ((m.factorial : ℝ) * (m : ℝ) ^ θ) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos hfac (Real.rpow_pos_of_pos hmpos θ)) hGl
    _ = ((n : ℝ) ^ m / (m.factorial : ℝ)) * (((n : ℝ) / (m : ℝ)) ^ θ) := by
        rw [hdiv]; ring
    _ ≤ ((n : ℝ) ^ m / (m.factorial : ℝ)) * ((n : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hrat_pow (by positivity)

private lemma f_le_u_of_ge {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {θ : ℝ} (h0 : 0 ≤ θ) :
    f n ((m : ℝ) + θ) ≤ u n m := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hGl := gamma_lower (by omega : 1 ≤ m) h0
  have hpow : (n : ℝ) ^ ((m : ℝ) + θ) = (n : ℝ) ^ m * (n : ℝ) ^ θ := by
    rw [Real.rpow_add hn', Real.rpow_natCast]
  have hrat_le : (n : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]
    exact Nat.cast_le.mpr hnm
  have hrat_pow : ((n : ℝ) / (m : ℝ)) ^ θ ≤ 1 :=
    Real.rpow_le_one (div_nonneg hn'.le hmpos.le) hrat_le h0
  have hdiv : ((n : ℝ) / (m : ℝ)) ^ θ = (n : ℝ) ^ θ / (m : ℝ) ^ θ :=
    Real.div_rpow hn'.le hmpos.le θ
  unfold f u
  rw [hpow]
  calc ((n : ℝ) ^ m * (n : ℝ) ^ θ) / Real.Gamma ((m : ℝ) + θ + 1)
      ≤ ((n : ℝ) ^ m * (n : ℝ) ^ θ) / ((m.factorial : ℝ) * (m : ℝ) ^ θ) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos hfac (Real.rpow_pos_of_pos hmpos θ)) hGl
    _ = ((n : ℝ) ^ m / (m.factorial : ℝ)) * (((n : ℝ) / (m : ℝ)) ^ θ) := by
        rw [hdiv]; ring
    _ ≤ ((n : ℝ) ^ m / (m.factorial : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hrat_pow (by positivity)
    _ = (n : ℝ) ^ m / (m.factorial : ℝ) := mul_one _

private def blockEquiv : (Σ m : ℕ, Fin (2 * m + 1)) ≃ ℕ where
  toFun p := p.1 * p.1 + p.2.val
  invFun k := ⟨Nat.sqrt k, ⟨k - Nat.sqrt k * Nat.sqrt k, by
    have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
    have h3 : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) =
        Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 := by ring
    omega⟩⟩
  left_inv p := by
    rcases p with ⟨m, ⟨i, hi⟩⟩
    have hsq : Nat.sqrt (m * m + i) = m := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith))
      · exact Nat.le_sqrt.mpr (by omega)
    dsimp only
    exact Sigma.ext hsq (by
      refine (Fin.heq_ext_iff (by simp [hsq])).mpr ?_
      simp [hsq])
  right_inv k := by
    dsimp only
    have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    omega

private lemma sqrt_block_bounds (m : ℕ) (i : Fin (2 * m + 1)) :
    (m : ℝ) ≤ Real.sqrt ((m * m + i.val : ℕ) : ℝ) ∧
    Real.sqrt ((m * m + i.val : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
  have hlo : ((m : ℝ)) ^ 2 ≤ ((m * m + i.val : ℕ) : ℝ) := by
    push_cast
    nlinarith [i.isLt]
  have hhi : ((m * m + i.val : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have hi : (i.val : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    push_cast
    nlinarith
  constructor
  · rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt hlo
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    exact Real.sqrt_le_sqrt hhi

private lemma hasSum_u (n : ℕ) : HasSum (fun m : ℕ => u n m) (Real.exp (n : ℝ)) := by
  simpa [u, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (n : ℝ)

private lemma hasSum_mul_u (n : ℕ) :
    HasSum (fun m : ℕ => (m : ℝ) * u n m) ((n : ℝ) * Real.exp (n : ℝ)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hfun : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * u n (m + 1)) =
      (fun m : ℕ => (n : ℝ) * u n m) := by
    funext m
    unfold u
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hfun]
  exact (hasSum_u n).mul_left (n : ℝ)

private lemma summable_linear_u (n : ℕ) (a b : ℝ) :
    Summable (fun m : ℕ => (a * (m : ℝ) + b) * u n m) := by
  have h1 := ((hasSum_mul_u n).mul_left a).summable
  have h2 := ((hasSum_u n).mul_left b).summable
  have h3 := h1.add h2
  have h4 : (fun m : ℕ => a * ((m : ℝ) * u n m) + b * u n m) =
      (fun m : ℕ => (a * (m : ℝ) + b) * u n m) := by
    funext m; ring
  rwa [h4] at h3

private lemma tsum_linear_u (n : ℕ) (a b : ℝ) :
    (∑' m : ℕ, (a * (m : ℝ) + b) * u n m) = (a * (n : ℝ) + b) * Real.exp (n : ℝ) := by
  have h1 := (hasSum_mul_u n).mul_left a
  have h2 := (hasSum_u n).mul_left b
  have h3 := h1.add h2
  have h4 : (fun m : ℕ => a * ((m : ℝ) * u n m) + b * u n m) =
      (fun m : ℕ => (a * (m : ℝ) + b) * u n m) := by
    funext m; ring
  rw [h4] at h3
  rw [h3.tsum_eq]
  ring

private noncomputable def upperBlock (n m : ℕ) : ℝ :=
  if m = 0 then 1
  else if m < n then ((m : ℝ) + 1) / (m : ℝ) * u n (m + 1)
  else u n m

private lemma f_le_upperBlock {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (i : Fin (2 * m + 1)) :
    f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ)) ≤ upperBlock n m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [upperBlock, f_zero]
  · have hm1 : 1 ≤ m := by omega
    have ⟨hlo, hhi⟩ := sqrt_block_bounds m i
    set θ := Real.sqrt ((m * m + i.val : ℕ) : ℝ) - (m : ℝ)
    have hθ0 : 0 ≤ θ := by linarith
    have hθ1 : θ ≤ 1 := by linarith
    have hsq : Real.sqrt ((m * m + i.val : ℕ) : ℝ) = (m : ℝ) + θ := by ring
    rw [hsq]
    unfold upperBlock
    rw [if_neg hm0]
    by_cases hmn : m < n
    · rw [if_pos hmn]
      exact f_le_of_lt hm1 hmn hθ0 hθ1
    · rw [if_neg hmn]
      exact f_le_u_of_ge hn (by omega) hθ0

private lemma summable_block_f {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun p : Σ m : ℕ, Fin (2 * m + 1) =>
      f n (Real.sqrt ((blockEquiv p : ℕ) : ℝ))) := by
  have hB_nonneg : ∀ p : Σ m : ℕ, Fin (2 * m + 1), 0 ≤ upperBlock n p.1 := by
    intro p
    unfold upperBlock
    split_ifs
    · positivity
    · exact mul_nonneg (by positivity) (u_nonneg n (p.1 + 1))
    · exact u_nonneg n p.1
  have hB_sum : Summable (fun p : Σ m : ℕ, Fin (2 * m + 1) => upperBlock n p.1) := by
    rw [summable_sigma_of_nonneg hB_nonneg]
    refine ⟨fun m => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdom : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * u n m) :=
      summable_linear_u n 2 1
    rw [← summable_nat_add_iff n] at hdom ⊢
    refine hdom.congr_atTop ?_
    filter_upwards with k
    have hne0 : k + n ≠ 0 := by omega
    have hnotlt : ¬ (k + n < n) := by omega
    rw [upperBlock, if_neg hne0, if_neg hnotlt]
    push_cast
    ring
  refine Summable.of_nonneg_of_le (fun p => f_nonneg n (Real.sqrt_nonneg _)) ?_ hB_sum
  intro p
  exact f_le_upperBlock hn p.1 p.2

private lemma tsum_f_eq_blocks {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, f n (Real.sqrt (k : ℝ))) =
    ∑' m : ℕ, ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ)) := by
  rw [← blockEquiv.tsum_eq]
  rw [(summable_block_f hn).tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  congr 1
  funext m
  exact tsum_fintype _

private lemma tsum_f_lower {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℝ) - 1) * Real.exp (n : ℝ) - (2 * (n : ℝ) - 1) * u n n ≤
    ∑' k : ℕ, f n (Real.sqrt (k : ℝ)) := by
  rw [tsum_f_eq_blocks hn]
  let L : ℕ → ℝ := fun m => if m < n then (2 * (m : ℝ) + 1) * u n m
    else (2 * (m : ℝ) + 1) * u n (m + 1)
  have hL_sum : Summable L := by
    rw [← summable_nat_add_iff n]
    have hdom : Summable (fun m : ℕ => (2 * (m : ℝ) - 1) * u n m) :=
      summable_linear_u n 2 (-1)
    rw [← summable_nat_add_iff (n + 1)] at hdom
    refine hdom.congr_atTop ?_
    filter_upwards with k
    have hnotlt : ¬ (k + n < n) := by omega
    simp only [L, hnotlt, ↓reduceIte]
    have hidx : k + (n + 1) = k + n + 1 := by omega
    rw [hidx]
    push_cast
    ring
  have hf_sum : Summable (fun m : ℕ =>
      ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ))) := by
    have := ((summable_sigma_of_nonneg (fun p => f_nonneg n (Real.sqrt_nonneg _))).mp
      (summable_block_f hn)).2
    simpa [blockEquiv, tsum_fintype] using this
  have hle_block : ∀ m : ℕ, L m ≤
      ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ)) := by
    intro m
    have hcard : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    by_cases hmn : m < n
    · simp only [L, hmn, ↓reduceIte]
      calc (2 * (m : ℝ) + 1) * u n m
          = ∑ _i : Fin (2 * m + 1), u n m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
        _ ≤ ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum
            intro i _
            have ⟨hlo, hhi⟩ := sqrt_block_bounds m i
            set θ := Real.sqrt ((m * m + i.val : ℕ) : ℝ) - (m : ℝ)
            have hsq : Real.sqrt ((m * m + i.val : ℕ) : ℝ) = (m : ℝ) + θ := by ring
            rw [hsq]
            exact f_ge_u_of_lt hmn (by linarith) (by linarith)
    · simp only [L, hmn, ↓reduceIte]
      calc (2 * (m : ℝ) + 1) * u n (m + 1)
          = ∑ _i : Fin (2 * m + 1), u n (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
        _ ≤ ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum
            intro i _
            have ⟨hlo, hhi⟩ := sqrt_block_bounds m i
            set θ := Real.sqrt ((m * m + i.val : ℕ) : ℝ) - (m : ℝ)
            have hsq : Real.sqrt ((m * m + i.val : ℕ) : ℝ) = (m : ℝ) + θ := by ring
            rw [hsq]
            exact f_ge_u_succ_of_ge hn (by omega) (by linarith) (by linarith)
  have h1 : ∑' m : ℕ, L m ≤
      ∑' m : ℕ, ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ)) :=
    hL_sum.tsum_le_tsum hle_block hf_sum
  have hsplit : ∑' m : ℕ, L m =
      (∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * u n m) +
      ∑' k : ℕ, (2 * ((k + n + 1 : ℕ) : ℝ) - 1) * u n (k + n + 1) := by
    rw [← hL_sum.sum_add_tsum_nat_add n]
    congr 1
    · apply Finset.sum_congr rfl
      intro m hm
      simp [L, Finset.mem_range.mp hm]
    · congr 1
      funext k
      have hnotlt : ¬ (k + n < n) := by omega
      simp only [L, hnotlt, ↓reduceIte]
      push_cast
      ring
  have hlin : Summable (fun j : ℕ => (2 * (j : ℝ) - 1) * u n j) :=
    summable_linear_u n 2 (-1)
  have hlin_eq : (∑' j : ℕ, (2 * (j : ℝ) - 1) * u n j) =
      (∑ j ∈ Finset.range n, (2 * (j : ℝ) - 1) * u n j) +
      (2 * (n : ℝ) - 1) * u n n +
      ∑' k : ℕ, (2 * ((k + n + 1 : ℕ) : ℝ) - 1) * u n (k + n + 1) := by
    rw [← hlin.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
    congr 1
  have hlin_val : (∑' j : ℕ, (2 * (j : ℝ) - 1) * u n j) =
      (2 * (n : ℝ) - 1) * Real.exp (n : ℝ) := by
    simpa [sub_eq_add_neg] using tsum_linear_u n 2 (-1)
  have hrange_le : ∑ j ∈ Finset.range n, (2 * (j : ℝ) - 1) * u n j ≤
      ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * u n m := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith [u_nonneg n j]
  linarith

private lemma tsum_f_upper {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, f n (Real.sqrt (k : ℝ))) ≤
    1 + (2 * (n : ℝ) + 2) * Real.exp (n : ℝ) + (2 * (n : ℝ) + 2) * u n n := by
  rw [tsum_f_eq_blocks hn]
  let U : ℕ → ℝ := fun m => (2 * (m : ℝ) + 1) * upperBlock n m
  have hU_sum : Summable U := by
    rw [← summable_nat_add_iff n]
    have hdom : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * u n m) :=
      summable_linear_u n 2 1
    rw [← summable_nat_add_iff n] at hdom
    refine hdom.congr_atTop ?_
    filter_upwards with k
    have hne0 : k + n ≠ 0 := by omega
    have hnotlt : ¬ (k + n < n) := by omega
    dsimp only [U]
    rw [upperBlock, if_neg hne0, if_neg hnotlt]
  have hf_sum : Summable (fun m : ℕ =>
      ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ))) := by
    have := ((summable_sigma_of_nonneg (fun p => f_nonneg n (Real.sqrt_nonneg _))).mp
      (summable_block_f hn)).2
    simpa [blockEquiv, tsum_fintype] using this
  have hle_block : ∀ m : ℕ,
      (∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ))) ≤ U m := by
    intro m
    have hcard : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    calc (∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ)))
        ≤ ∑ _i : Fin (2 * m + 1), upperBlock n m :=
          Finset.sum_le_sum (fun i _ => f_le_upperBlock hn m i)
      _ = U m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
  have h1 : (∑' m : ℕ, ∑ i : Fin (2 * m + 1), f n (Real.sqrt ((m * m + i.val : ℕ) : ℝ))) ≤
      ∑' m : ℕ, U m :=
    hf_sum.tsum_le_tsum hle_block hU_sum
  have hsplit : ∑' m : ℕ, U m =
      (∑ m ∈ Finset.range n, U m) + ∑' k : ℕ, U (k + n) :=
    (hU_sum.sum_add_tsum_nat_add n).symm
  have hlin : Summable (fun j : ℕ => (2 * (j : ℝ) + 2) * u n j) :=
    summable_linear_u n 2 2
  have hlin_val : (∑' j : ℕ, (2 * (j : ℝ) + 2) * u n j) =
      (2 * (n : ℝ) + 2) * Real.exp (n : ℝ) :=
    tsum_linear_u n 2 2
  have hlin_split : (∑' j : ℕ, (2 * (j : ℝ) + 2) * u n j) =
      (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 2) * u n j) +
      ∑' k : ℕ, (2 * ((k + n : ℕ) : ℝ) + 2) * u n (k + n) :=
    (hlin.sum_add_tsum_nat_add n).symm
  have htail_le : ∑' k : ℕ, U (k + n) ≤
      ∑' k : ℕ, (2 * ((k + n : ℕ) : ℝ) + 2) * u n (k + n) := by
    apply (hU_sum.comp_injective (add_left_injective n)).tsum_le_tsum _
      (hlin.comp_injective (add_left_injective n))
    intro k
    have hne0 : k + n ≠ 0 := by omega
    have hnotlt : ¬ (k + n < n) := by omega
    dsimp only [Function.comp_apply, U]
    rw [upperBlock, if_neg hne0, if_neg hnotlt]
    nlinarith [u_nonneg n (k + n)]
  have hhead_le : ∑ m ∈ Finset.range n, U m ≤
      1 + (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 2) * u n j) + (2 * (n : ℝ) + 2) * u n n := by
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hU0 : U 0 = 1 := by simp [U, upperBlock]
    rw [hU0]
    have herase : ∑ m ∈ (Finset.range n).erase 0, U m ≤
        ∑ m ∈ (Finset.range n).erase 0, (2 * ((m + 1 : ℕ) : ℝ) + 2) * u n (m + 1) := by
      apply Finset.sum_le_sum
      intro m hm
      have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hlt : m < n := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      simp only [U, upperBlock, hne0, hlt, ↓reduceIte]
      have hcoeff : (2 * (m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) ≤
          2 * ((m + 1 : ℕ) : ℝ) + 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hmpos]
        push_cast
        nlinarith
      calc (2 * (m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ) * u n (m + 1))
          = ((2 * (m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ))) * u n (m + 1) := by ring
        _ ≤ (2 * ((m + 1 : ℕ) : ℝ) + 2) * u n (m + 1) :=
          mul_le_mul_of_nonneg_right hcoeff (u_nonneg n (m + 1))
    have hshift : ∑ m ∈ (Finset.range n).erase 0, (2 * ((m + 1 : ℕ) : ℝ) + 2) * u n (m + 1) ≤
        ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 2) * u n j := by
      rw [← Finset.sum_image (f := fun j : ℕ => (2 * (j : ℝ) + 2) * u n j)
        (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_erase.mp hm).2; omega)
      · intro j _ _
        exact mul_nonneg (by positivity) (u_nonneg n j)
    rw [Finset.sum_range_succ] at hshift
    linarith
  linarith

private lemma one_sub_sum_le_prod (k : ℕ) (x : ℕ → ℝ) (hx : ∀ j < k, 0 ≤ x j ∧ x j ≤ 1) :
    1 - ∑ j ∈ Finset.range k, x j ≤ ∏ j ∈ Finset.range k, (1 - x j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hih := ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    have hxk := hx k (Nat.lt_succ_self k)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, x j :=
      Finset.sum_nonneg (fun j hj => (hx j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).1)
    nlinarith

private lemma u_sub_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    ∀ k ≤ n, u n (n - k) = u n n * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkn
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : u n (n - (k + 1)) = u n (n - k) * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      rw [hnk]
      unfold u
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hpos : ((n - (k + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hstep, mul_div_assoc]
    congr 1
    rw [Nat.cast_sub (by omega)]
    field_simp

private lemma u_nn_div_exp_le {n : ℕ} (hn : 1 ≤ n) :
    u n n / Real.exp (n : ℝ) ≤ 2 / ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
  have hMle : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have hterm : ∀ k ∈ Finset.range (Nat.sqrt n + 1), (1 / 2 : ℝ) * u n n ≤ u n (n - k) := by
    intro k hk
    have hkM : k ≤ Nat.sqrt n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [u_sub_eq_prod hn k (by omega)]
    have hprod : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ)) := by
      have h1 := one_sub_sum_le_prod k (fun j => (j : ℝ) / (n : ℝ)) (by
        intro j hj
        have hjn : j ≤ n := by omega
        exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hjn)⟩)
      have hsum_nat : 2 * ∑ j ∈ Finset.range k, j ≤ k * k := by
        have := Finset.sum_range_id_mul_two k
        nlinarith [Nat.sub_le k 1]
      have hsum_real : ∑ j ∈ Finset.range k, (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [← Finset.sum_div]
        have hnat_cast : (2 : ℝ) * (∑ j ∈ Finset.range k, (j : ℝ)) ≤ (k : ℝ) * (k : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hsum_nat
          push_cast at this
          exact this
        have hk2 : (k : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
          have : k * k ≤ n := le_trans (Nat.mul_le_mul hkM hkM) (Nat.sqrt_le n)
          exact_mod_cast this
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ hnpos (by positivity : (0 : ℝ) < 2)]
        linarith
      linarith
    nlinarith [u_nonneg n n]
  have hexp_ge : ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * u n n) ≤ Real.exp (n : ℝ) := by
    calc ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * u n n)
        = ∑ _k ∈ Finset.range (Nat.sqrt n + 1), (1 / 2 : ℝ) * u n n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (Nat.sqrt n + 1), u n (n - k) := Finset.sum_le_sum hterm
      _ = ∑ m ∈ (Finset.range (Nat.sqrt n + 1)).image (fun k => n - k), u n m := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          dsimp only at hab
          have ha' : a ≤ n := by have := Finset.mem_range.mp ha; omega
          have hb' : b ≤ n := by have := Finset.mem_range.mp hb; omega
          omega
      _ ≤ ∑' m : ℕ, u n m :=
          (hasSum_u n).summable.sum_le_tsum _ (fun m _ => u_nonneg n m)
      _ = Real.exp (n : ℝ) := (hasSum_u n).tsum_eq
  have hexp_pos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
  have hMpos : (0 : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hexp_pos hMpos]
  linarith

private lemma tendsto_u_nn_div_exp :
    Tendsto (fun n : ℕ => u n n / Real.exp (n : ℝ)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun n : ℕ => ((Nat.sqrt n + 1 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(Nat.ceil (max b 0)) ^ 2, fun n hn => ?_⟩
    have h1 : Nat.ceil (max b 0) ≤ Nat.sqrt n := by
      exact Nat.le_sqrt.mpr (by simpa [sq] using hn)
    have h2 : b ≤ (Nat.ceil (max b 0) : ℝ) :=
      le_trans (le_max_left b 0) (Nat.le_ceil _)
    have h3 : (Nat.ceil (max b 0) : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ_of_le h1
    linarith
  have hzero : Tendsto (fun n : ℕ => 2 / ((Nat.sqrt n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall (fun n => div_nonneg (u_nonneg n n) (Real.exp_pos _).le)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact u_nn_div_exp_le hn

private lemma tendsto_ratio :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a326805.a n : ℝ) / (2 * (n : ℝ) * Real.exp (n : ℝ)))
      atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ))) atTop (nhds 0) := by
    have : (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ))) = (fun n : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ))) := by
      funext n; ring
    rw [this]
    simpa using hinv.const_mul (1 / 2 : ℝ)
  have hinv_exp : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) * Real.exp (n : ℝ))) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv2 ?_ ?_
    · exact Eventually.of_forall (fun n => by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hexp : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
      exact one_div_le_one_div_of_le hnpos (le_mul_of_one_le_right hnpos.le hexp)
  let L : ℕ → ℝ := fun n =>
    (1 - 1 / (2 * (n : ℝ))) - (1 - 1 / (2 * (n : ℝ))) * (u n n / Real.exp (n : ℝ)) -
      1 / (2 * (n : ℝ) * Real.exp (n : ℝ))
  let U : ℕ → ℝ := fun n =>
    1 / (2 * (n : ℝ) * Real.exp (n : ℝ)) + (1 + 1 / (n : ℝ)) +
      (1 + 1 / (n : ℝ)) * (u n n / Real.exp (n : ℝ))
  have hL : Tendsto L atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / (2 * (n : ℝ))) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv2
    have h2 : Tendsto L atTop (nhds ((1 - 0) - (1 - 0) * 0 - 0)) :=
      (h1.sub (h1.mul tendsto_u_nn_div_exp)).sub hinv_exp
    simpa using h2
  have hU : Tendsto U atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have h2 : Tendsto U atTop (nhds (0 + (1 + 0) + (1 + 0) * 0)) :=
      (hinv_exp.add h1).add (h1.mul tendsto_u_nn_div_exp)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hS_nonneg : 0 ≤ ∑' k : ℕ, f n (Real.sqrt (k : ℝ)) :=
      tsum_nonneg (fun k => f_nonneg n (Real.sqrt_nonneg _))
    have hfloor : (∑' k : ℕ, f n (Real.sqrt (k : ℝ))) - 1 ≤ (OMA.S_oeis_a326805.a n : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hlow := tsum_f_lower hn
    have hden : 0 < 2 * (n : ℝ) * Real.exp (n : ℝ) := by positivity
    have hcomb : (2 * (n : ℝ) - 1) * Real.exp (n : ℝ) - (2 * (n : ℝ) - 1) * u n n - 1 ≤
        (OMA.S_oeis_a326805.a n : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hden.le
    have hLeq : L n =
        ((2 * (n : ℝ) - 1) * Real.exp (n : ℝ) - (2 * (n : ℝ) - 1) * u n n - 1) /
          (2 * (n : ℝ) * Real.exp (n : ℝ)) := by
      simp only [L]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp' : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [hLeq]
    exact hdiv
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hS_nonneg : 0 ≤ ∑' k : ℕ, f n (Real.sqrt (k : ℝ)) :=
      tsum_nonneg (fun k => f_nonneg n (Real.sqrt_nonneg _))
    have hfloor : (OMA.S_oeis_a326805.a n : ℝ) ≤ ∑' k : ℕ, f n (Real.sqrt (k : ℝ)) :=
      Nat.floor_le hS_nonneg
    have hup := tsum_f_upper hn
    have hden : 0 < 2 * (n : ℝ) * Real.exp (n : ℝ) := by positivity
    have hcomb : (OMA.S_oeis_a326805.a n : ℝ) ≤
        1 + (2 * (n : ℝ) + 2) * Real.exp (n : ℝ) + (2 * (n : ℝ) + 2) * u n n := by linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hden.le
    have hUeq : U n =
        (1 + (2 * (n : ℝ) + 2) * Real.exp (n : ℝ) + (2 * (n : ℝ) + 2) * u n n) /
          (2 * (n : ℝ) * Real.exp (n : ℝ)) := by
      simp only [U]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp' : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [hUeq]
    exact hdiv

end OMA.P_oeis_a326805

theorem OMA.solution : type_of% @OMA.S_oeis_a326805.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact OMA.P_oeis_a326805.tendsto_ratio
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    positivity
