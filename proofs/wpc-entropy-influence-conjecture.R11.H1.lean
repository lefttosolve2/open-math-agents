import OMAReductions.R_wpc_entropy_influence_conjecture_R11

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R11.H1`
(Power-Law-to-Shannon Dominance Theorem)

We prove `OMA.R_wpc_entropy_influence_conjecture_R11.H1` unconditionally:
for every `n : ℕ` and every Boolean function `f : (Fin n → Bool) → Bool`,
```
spectralEntropy f ≤
  2 * totalInfluence f +
    (4 / (Real.exp 1 * Real.log 2)) *
      ∑_{S ≠ ∅} |S| * |f̂(S)|^{2 - 1 / (2 |S|)}.
```

## Proof outline
1. **Empty-set term (`empty_entropy_le_two_totalInfluence`)**: Using `ln(1/p) ≤ 1/p - 1`,
   `ln 2 > 1/2`, and Parseval's identity (`1 - f̂(∅)² = ∑_{S ≠ ∅} f̂(S)² ≤ I(f)`), we have
   `f̂(∅)² log₂(1 / f̂(∅)²) ≤ 2 · I(f)`.
2. **Pointwise power-law dominance (`nonempty_entropy_term_le`)**: For every nonempty `S` with
   `k = |S| ≥ 1` and `t = |f̂(S)| > 0`, setting `x = (1 / (2 k)) · ln(1 / t)` and applying
   `e · x ≤ e^x` (from `Real.add_one_le_exp (x - 1)`) yields
   `e · (1 / (4 k)) · ln(1 / t²) ≤ t^{-1 / (2 k)}`.
   Multiplying by `(4 / (e · ln 2)) · k · t²` gives
   `f̂(S)² · log₂(1 / f̂(S)²) ≤ (4 / (e · ln 2)) · k · |f̂(S)|^{2 - 1 / (2 k)}`.
3. Summing over `S ≠ ∅` and adding the empty-set bound completes the proof.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR11H1

open OMA.S_wpc_entropy_influence_conjecture

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma fourier_eq_div {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = (∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [one_div_mul_eq_div]

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have hS : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i) =
        if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin n), ∏ i ∈ S, sgn (x i) * sgn (y i) =
        ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin n => sgn (x i) * sgn (y i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hxy
    · subst hxy
      have hterm : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
        rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (x i) * sgn (y i) + 1 = 0 := by
        cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∀ S : Finset (Fin n),
      fourier f S ^ 2 =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i))) / ((2 : ℝ) ^ n) ^ 2 := by
    intro S
    rw [fourier_eq_div, div_pow, sq, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
      sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) = (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hS]
    simp [sgn_sq]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

private lemma empty_entropy_le_two_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) ≤ 2 * totalInfluence f := by
  set p := fourier f ∅ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hpar := parseval f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpar
  have hvar_eq : 1 - p = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 := by
    linarith
  have hvar_nn : 0 ≤ 1 - p := by
    rw [hvar_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvar_le : 1 - p ≤ totalInfluence f := by
    rw [hvar_eq]
    unfold totalInfluence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : 1 ≤ S.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
    have hcard_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    nlinarith [sq_nonneg (fourier f S)]
  have hent_le : p * Real.logb 2 (1 / p) ≤ 2 * (1 - p) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hlog : Real.log (1 / p) ≤ 1 / p - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr hp_pos)
      have hmul : p * Real.log (1 / p) ≤ 1 - p := by
        have h1 := mul_le_mul_of_nonneg_left hlog hp0
        have h2 : p * (1 / p - 1) = 1 - p := by field_simp [ne_of_gt hp_pos]
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
      nlinarith
  linarith

private lemma exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h1 : (x - 1) + 1 ≤ Real.exp (x - 1) := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp (x - 1) = Real.exp x / Real.exp 1 := Real.exp_sub x 1
  rw [h2, le_div_iff₀ (Real.exp_pos 1)] at h1
  linarith

private lemma nonempty_entropy_term_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    {S : Finset (Fin n)} (hS : S ≠ ∅) :
    fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) ≤
      (4 / (Real.exp 1 * Real.log 2)) *
        ((S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))) := by
  set t := |fourier f S|
  set k : ℝ := (S.card : ℝ)
  have hk_nat : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  have hk_ge1 : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hk_nat
  have hk_pos : 0 < k := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  by_cases ht0 : t = 0
  · have hf0 : fourier f S = 0 := abs_eq_zero.mp ht0
    simp only [hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · have ht_pos : 0 < t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht0)
    have hf_sq : fourier f S ^ 2 = t ^ 2 := by rw [sq_abs]
    set x := (1 / (2 * k)) * Real.log (1 / t)
    have hexp_le : Real.exp 1 * x ≤ Real.exp x := exp_one_mul_le_exp x
    have hexp_eq : Real.exp x = t ^ (-(1 / (2 * k))) := by
      rw [Real.rpow_def_of_pos ht_pos]
      congr 1
      dsimp only [x]
      rw [one_div t, Real.log_inv]
      ring
    have hlog_sq : Real.log (1 / t ^ 2) = 2 * Real.log (1 / t) := by
      have hdiv : 1 / t ^ 2 = (1 / t) ^ 2 := by rw [div_pow, one_pow]
      rw [hdiv, Real.log_pow]
      push_cast
      ring
    have hpow_mul : t ^ 2 * t ^ (-(1 / (2 * k))) = t ^ ((2 : ℝ) - 1 / (2 * k)) := by
      have h2 : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
      rw [h2, ← Real.rpow_add ht_pos, sub_eq_add_neg]
    have hfac_nn : 0 ≤ (4 / (Real.exp 1 * Real.log 2)) * (k * t ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hexp_eq ▸ hexp_le) hfac_nn
    have hlhs :
        (4 / (Real.exp 1 * Real.log 2)) * (k * t ^ 2) * (Real.exp 1 * x) =
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
      rw [hf_sq, Real.logb, hlog_sq]
      dsimp only [x]
      field_simp [ne_of_gt hexp_pos, ne_of_gt hlog2_pos, ne_of_gt hk_pos]
      ring
    have hrhs :
        (4 / (Real.exp 1 * Real.log 2)) * (k * t ^ 2) * t ^ (-(1 / (2 * k))) =
        (4 / (Real.exp 1 * Real.log 2)) * (k * t ^ ((2 : ℝ) - 1 / (2 * k))) := by
      calc (4 / (Real.exp 1 * Real.log 2)) * (k * t ^ 2) * t ^ (-(1 / (2 * k)))
          = (4 / (Real.exp 1 * Real.log 2)) * (k * (t ^ 2 * t ^ (-(1 / (2 * k))))) := by ring
        _ = (4 / (Real.exp 1 * Real.log 2)) * (k * t ^ ((2 : ℝ) - 1 / (2 * k))) := by
            rw [hpow_mul]
    rw [hlhs, hrhs] at hmul
    exact hmul

theorem r11_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R11.H1 := by
  intro n f
  have herase :
      Finset.univ.erase (∅ : Finset (Fin n)) =
      Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅) := by
    ext S
    simp
  have hsplit :
      spectralEntropy f =
      fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
    unfold spectralEntropy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))), herase]
  have h0 := empty_entropy_le_two_totalInfluence f
  have hrest :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) ≤
      (4 / (Real.exp 1 * Real.log 2)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
          (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS => nonempty_entropy_term_le f (Finset.mem_filter.mp hS).2
  linarith

end OMA.FEIR11H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R11.H1 :=
  OMA.FEIR11H1.r11_h1_proof
