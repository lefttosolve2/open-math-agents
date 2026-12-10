import OMAStatements.S_mo_149604
import Mathlib

namespace OMA.P149604

noncomputable def E (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ)

lemma dE (x : ℝ) : ∀ k : ℕ, HasDerivAt (E (k + 1)) (E k x) x
  | 0 => by
    have h : E 1 = fun _ => (1 : ℝ) := by funext y; simp [E]
    rw [h]; simpa [E] using hasDerivAt_const x (1 : ℝ)
  | k + 1 => by
    have h : E (k + 2) = fun y => E (k + 1) y + y ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      funext y; simp only [E]; rw [Finset.sum_range_succ]
    rw [h]
    have h2 : HasDerivAt (fun y : ℝ => y ^ (k + 1) / ((k + 1).factorial : ℝ))
        (((k + 1 : ℕ) : ℝ) * x ^ k / ((k + 1).factorial : ℝ)) x := by
      have := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
      simpa using this
    have h3 := (dE x k).add h2
    refine h3.congr_deriv ?_
    simp only [E]
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

lemma dG (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => -(Real.exp (-y) * E (k + 1) y))
      (Real.exp (-x) * x ^ k / (k.factorial : ℝ)) x := by
  have he : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
    have := (hasDerivAt_neg x).exp
    exact this.congr_deriv (by ring)
  have h := (he.mul (dE x k)).neg
  refine h.congr_deriv ?_
  have : E (k + 1) x = E k x + x ^ k / (k.factorial : ℝ) := by
    simp only [E]; rw [Finset.sum_range_succ]
  rw [this]; ring

lemma E0 (k : ℕ) : E (k + 1) 0 = 1 := by
  simp only [E]
  rw [Finset.sum_range_succ']
  simp

lemma integral_eq (k : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ k =
      (k.factorial : ℝ) * (1 - Real.exp (-t) * E (k + 1) t) := by
  have hf : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
      (fun y => (k.factorial : ℝ) * -(Real.exp (-y) * E (k + 1) y))
      (Real.exp (-x) * x ^ k) x := by
    intro x _
    have := (dG k x).const_mul (k.factorial : ℝ)
    refine this.congr_deriv ?_
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf]
  · simp only [neg_zero, Real.exp_zero, E0]; ring
  · apply Continuous.intervalIntegrable
    fun_prop

lemma Pf (k : ℕ) (t : ℝ) : OMA.S_mo_149604.P k t = 1 - Real.exp (-t) * E k t := by
  cases k with
  | zero => simp [OMA.S_mo_149604.P, E]
  | succ k =>
    simp only [OMA.S_mo_149604.P]
    rw [integral_eq, Real.Gamma_nat_eq_factorial]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

lemma E_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ E k x := by
  simp only [E]; positivity

lemma E_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : E k x ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx k

lemma P_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ OMA.S_mo_149604.P k t := by
  rw [Pf]
  have h1 := E_le k ht
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-t)
  nlinarith

lemma P_le_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : OMA.S_mo_149604.P k t ≤ 1 := by
  rw [Pf]
  have := E_nonneg k ht
  have h3 := Real.exp_pos (-t)
  nlinarith

lemma P_lower (k m : ℕ) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) (hkm : k ≤ m) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ OMA.S_mo_149604.P k t := by
  rw [Pf]
  have hrm : 0 < r ^ m := pow_pos hr m
  have key : E k t ≤ Real.exp (r * t) / r ^ m := by
    have h1 : E k t ≤ E k (r * t) / r ^ m := by
      simp only [E]
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro j hj
      have hj : j ≤ m := by
        have := Finset.mem_range.mp hj; omega
      have hp : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hj
      have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
      rw [mul_pow, le_div_iff₀ hrm, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hf]
      have htj : 0 ≤ t ^ j := pow_nonneg ht j
      nlinarith
    have h2 : E k (r * t) ≤ Real.exp (r * t) := E_le k (by positivity)
    calc E k t ≤ E k (r * t) / r ^ m := h1
      _ ≤ Real.exp (r * t) / r ^ m := by gcongr
  have he : Real.exp (t * (r - 1)) = Real.exp (-t) * Real.exp (r * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have h3 := Real.exp_pos (-t)
  have : Real.exp (-t) * E k t ≤ Real.exp (-t) * (Real.exp (r * t) / r ^ m) :=
    mul_le_mul_of_nonneg_left key h3.le
  rw [mul_div_assoc]
  linarith

lemma tail_hasSum (k : ℕ) (x : ℝ) :
    HasSum (fun n => x ^ (n + k) / ((n + k).factorial : ℝ)) (Real.exp x - E k x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  have := (hasSum_nat_add_iff' k).mpr h
  simpa [E] using this

lemma P_upper (k m : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) (hkm : m < k) :
    OMA.S_mo_149604.P k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  rw [Pf]
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s ^ (m + 1) := pow_pos hs0 _
  have h1 := tail_hasSum k t
  have h2 := (tail_hasSum k (s * t)).div_const (s ^ (m + 1))
  have hle : Real.exp t - E k t ≤ (Real.exp (s * t) - E k (s * t)) / s ^ (m + 1) := by
    apply hasSum_le _ h1 h2
    intro n
    have hf : (0 : ℝ) < ((n + k).factorial : ℝ) := by positivity
    have hp : s ^ (m + 1) ≤ s ^ (n + k) := pow_le_pow_right₀ hs (by omega)
    rw [mul_pow, div_div, le_div_iff₀ (by positivity)]
    have htj : 0 ≤ t ^ (n + k) := pow_nonneg ht _
    have : t ^ (n + k) * (((n + k).factorial : ℝ) * s ^ (m + 1)) ≤
        s ^ (n + k) * t ^ (n + k) * ((n + k).factorial : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg htj hf.le)]
    calc t ^ (n + k) / ((n + k).factorial : ℝ) * (((n + k).factorial : ℝ) * s ^ (m + 1))
        = t ^ (n + k) * s ^ (m + 1) := by field_simp
      _ ≤ t ^ (n + k) * s ^ (n + k) := mul_le_mul_of_nonneg_left hp htj
      _ = s ^ (n + k) * t ^ (n + k) := by ring
  have hE := E_nonneg k (show 0 ≤ s * t by positivity)
  have hle2 : Real.exp t - E k t ≤ Real.exp (s * t) / s ^ (m + 1) := by
    calc Real.exp t - E k t ≤ (Real.exp (s * t) - E k (s * t)) / s ^ (m + 1) := hle
      _ ≤ Real.exp (s * t) / s ^ (m + 1) := by gcongr; linarith
  have he : Real.exp (t * (s - 1)) = Real.exp (-t) * Real.exp (s * t) := by
    rw [← Real.exp_add]; ring_nf
  have h2' : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-t)
  rw [he, mul_div_assoc]
  have := mul_le_mul_of_nonneg_left hle2 h3.le
  nlinarith

end OMA.P149604

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a t _
    simp only [OMA.S_mo_149604.S]
    apply Finset.sum_congr rfl
    intro k _
    rw [OMA.P149604.Pf]
    rfl
  · have e1 := Real.exp_one_gt_d9
    have e2 := Real.exp_one_lt_d9
    have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hpos := Real.exp_pos 1
    have hlo : Real.exp (-1) < 1 / 2.7 := by
      rw [hinv, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num); linarith
    have hhi : 1 / 2.8 < Real.exp (-1) := by
      rw [hinv, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt hpos; linarith
    have hS1 : OMA.S_mo_149604.S 2 1 1 = 4 - 4 * Real.exp (-1) := by
      simp [OMA.S_mo_149604.S, OMA.P149604.Pf, OMA.P149604.E, Finset.sum_range_succ]
      norm_num; ring
    have hS2 : OMA.S_mo_149604.S 2 10 1 = 121 - 220 * Real.exp (-1) := by
      simp [OMA.S_mo_149604.S, OMA.P149604.Pf, OMA.P149604.E, Finset.sum_range_succ]
      norm_num; ring
    have hB1 : OMA.S_mo_149604.binomCut 2 1 1 = 3 := by
      simp [OMA.S_mo_149604.binomCut, Finset.sum_filter, Finset.sum_range_succ]
      norm_num
    have hB2 : OMA.S_mo_149604.binomCut 2 1 10 = 21 := by
      simp [OMA.S_mo_149604.binomCut, Finset.sum_filter, Finset.sum_range_succ]
      norm_num
    rw [hS1, hS2, hB1, hB2]
    constructor
    · norm_num at hhi ⊢; linarith
    · norm_num at hlo ⊢; linarith
  · intro n m a t r s ha ht hr hr1 hs
    have hsplit : OMA.S_mo_149604.S n a t =
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
          (n.choose k : ℝ) * a ^ k * OMA.S_mo_149604.P k t) +
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k * OMA.S_mo_149604.P k t :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpow : (1 + a) ^ n = OMA.S_mo_149604.binomCut n m a +
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k := by
      rw [add_comm 1 a, add_pow, OMA.S_mo_149604.binomCut,
        Finset.sum_filter_add_sum_filter_not]
      apply Finset.sum_congr rfl
      intro k _; simp; ring
    constructor
    · rw [hsplit, OMA.S_mo_149604.binomCut, Finset.mul_sum]
      have h2 : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k * OMA.S_mo_149604.P k t := by
        apply Finset.sum_nonneg
        intro k _
        have := OMA.P149604.P_nonneg k ht.le
        positivity
      have h1 : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
          (1 - Real.exp (t * (r - 1)) / r ^ m) * ((n.choose k : ℝ) * a ^ k)) ≤
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
          (n.choose k : ℝ) * a ^ k * OMA.S_mo_149604.P k t := by
        apply Finset.sum_le_sum
        intro k hk
        have hkm : k ≤ m := (Finset.mem_filter.mp hk).2
        have := OMA.P149604.P_lower k m ht.le hr hr1 hkm
        have hc : 0 ≤ (n.choose k : ℝ) * a ^ k := by positivity
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left this hc
      linarith
    · rw [hsplit]
      have hU : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k * OMA.S_mo_149604.P k t ≤
          Real.exp (t * (s - 1)) / s ^ (m + 1) * ((n.choose k : ℝ) * a ^ k) := by
        intro k hk
        have hkm : m < k := by have := (Finset.mem_filter.mp hk).2; omega
        have := OMA.P149604.P_upper k m ht.le hs hkm
        have hc : 0 ≤ (n.choose k : ℝ) * a ^ k := by positivity
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right this hc
      have h2 := Finset.sum_le_sum hU
      rw [← Finset.mul_sum] at h2
      have h1 : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
          (n.choose k : ℝ) * a ^ k * OMA.S_mo_149604.P k t) ≤
          OMA.S_mo_149604.binomCut n m a := by
        rw [OMA.S_mo_149604.binomCut]
        apply Finset.sum_le_sum
        intro k _
        have := OMA.P149604.P_le_one k ht.le
        have hc : 0 ≤ (n.choose k : ℝ) * a ^ k := by positivity
        exact mul_le_of_le_one_right hc this
      have h3 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k = (1 + a) ^ n - OMA.S_mo_149604.binomCut n m a := by
        rw [hpow]; ring
      rw [h3] at h2
      linarith
