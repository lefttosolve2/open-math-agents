import OMAStatements.S_mo_470495
import Mathlib

namespace MO470495

open scoped ENNReal

noncomputable def fS (s : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ) ^ s)⁻¹)

lemma fS_zero {s : ℝ} (hs : 1 < s) : fS s 0 = 0 := by
  simp [fS, Real.zero_rpow (by linarith : s ≠ 0)]

lemma fS_one (s : ℝ) : fS s 1 = 1 := by
  simp [fS]

lemma fS_mul (s : ℝ) (a b : ℕ) : fS s (a * b) = fS s a * fS s b := by
  unfold fS
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), mul_inv,
    ENNReal.ofReal_mul (by positivity)]

lemma fS_pow (s : ℝ) (a m : ℕ) : fS s (a ^ m) = fS s a ^ m := by
  induction m with
  | zero => simp [fS_one]
  | succ m ih => rw [pow_succ, fS_mul, ih, pow_succ]

lemma term_eq (s : ℝ) (n : ℕ) :
    ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) ^ s) =
      (ArithmeticFunction.cardFactors n : ℝ≥0∞) * fS s n := by
  unfold fS
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma tsum_fS {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, fS s n = ENNReal.ofReal (riemannZeta (s : ℂ)).re := by
  have h1 : riemannZeta (s : ℂ) = ((∑' n : ℕ, ((n : ℝ) ^ s)⁻¹ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n), one_div]
    simp
  rw [h1, Complex.ofReal_re, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
  · rfl
  · simpa [one_div] using (Real.summable_one_div_nat_rpow.mpr hs)

lemma tsum_dvd (s : ℝ) (d : ℕ) (hd : d ≠ 0) :
    ∑' n : ℕ, (if d ∣ n then fS s n else 0) = fS s d * ∑' m : ℕ, fS s m := by
  have hinj : Function.Injective (fun m : ℕ => d * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h
  rw [← hinj.tsum_eq (f := fun n => if d ∣ n then fS s n else 0)]
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp [fS_mul]
  · intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
    obtain ⟨⟨c, rfl⟩, _⟩ := hn
    exact ⟨c, rfl⟩

lemma count_eq {s : ℝ} (hs : 1 < s) (n : ℕ) :
    (ArithmeticFunction.cardFactors n : ℝ≥0∞) * fS s n =
      ∑' p : ℕ, ∑' j : ℕ, (if p.Prime ∧ p ^ (j + 1) ∣ n then fS s n else 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fS_zero hs]
  · have h1 : ∀ p : ℕ, ∑' j : ℕ, (if p.Prime ∧ p ^ (j + 1) ∣ n then fS s n else 0) =
        (n.factorization p : ℝ≥0∞) * fS s n := by
      intro p
      have h2 : ∀ j : ℕ, (p.Prime ∧ p ^ (j + 1) ∣ n) ↔ j < n.factorization p := by
        intro j
        by_cases hp : p.Prime
        · rw [hp.pow_dvd_iff_le_factorization hn]
          simp [hp]
        · simp [hp, Nat.factorization_eq_zero_of_not_prime n hp]
      simp_rw [h2]
      rw [tsum_eq_sum (s := Finset.range (n.factorization p))]
      · rw [Finset.sum_ite_of_true (fun j hj => Finset.mem_range.mp hj)]
        simp
      · intro j hj
        rw [if_neg]
        simpa using hj
    simp_rw [h1]
    rw [ENNReal.tsum_mul_right]
    congr 1
    rw [tsum_eq_sum (s := n.factorization.support)]
    · rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.cast_sum]
    · intro p hp
      rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero]

lemma lhs_eq {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) ^ s)) =
      (∑' m : ℕ, fS s m) * ∑' p : ℕ, ∑' j : ℕ, (if p.Prime then fS s p ^ (j + 1) else 0) := by
  simp_rw [term_eq, count_eq hs]
  rw [ENNReal.tsum_comm]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hp : p.Prime
  · simp only [hp, true_and, if_true]
    rw [tsum_dvd s _ (pow_ne_zero _ hp.ne_zero), fS_pow, mul_comm]
  · simp [hp]

lemma log_zeta {σ : ℝ} (hσ : 1 < σ) :
    ENNReal.ofReal (Real.log (riemannZeta (σ : ℂ)).re) =
      ∑' p : Nat.Primes, ∑' i : ℕ,
        ENNReal.ofReal ((((p : ℕ) : ℝ) ^ (-σ)) ^ (i + 1) / (i + 1)) := by
  have hy : ∀ p : Nat.Primes, |((p : ℕ) : ℝ) ^ (-σ)| < 1 := by
    intro p
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hsum : ∀ p : Nat.Primes, HasSum (fun i : ℕ => (((p : ℕ) : ℝ) ^ (-σ)) ^ (i + 1) / (i + 1))
      (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-σ))) :=
    fun p => Real.hasSum_pow_div_log_of_abs_lt_one (hy p)
  have hnn : ∀ p : Nat.Primes, 0 ≤ -Real.log (1 - ((p : ℕ) : ℝ) ^ (-σ)) := by
    intro p
    exact (hsum p).nonneg (fun i => by positivity)
  have hS : Summable (fun p : Nat.Primes => -Real.log (1 - ((p : ℕ) : ℝ) ^ (-σ))) := by
    have h0 : Summable (fun p : Nat.Primes => -(((p : ℕ) : ℝ) ^ (-σ))) :=
      (Nat.Primes.summable_rpow.mpr (by linarith)).neg
    have := (Real.summable_log_one_add_of_summable h0).neg
    simpa [sub_eq_add_neg] using this
  have hz : (riemannZeta (σ : ℂ)).re =
      Real.exp (∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-σ))) := by
    have hc : (∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))) =
        ((∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun p => ?_
      rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith [(abs_lt.mp (hy p)).2]),
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      simp
    rw [← riemannZeta_eulerProduct_exp_log (by simpa using hσ), hc, Complex.exp_ofReal_re]
  rw [hz, Real.log_exp, ENNReal.ofReal_tsum_of_nonneg hnn hS]
  refine tsum_congr fun p => ?_
  rw [← (hsum p).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hsum p).summable]

lemma term_rhs {s : ℝ} (hs : 1 < s) (k : ℕ) :
    ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
        Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) =
      ∑' p : Nat.Primes, ∑' i : ℕ,
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) *
          fS s p ^ ((k + 1) * (i + 1)) := by
  have hσ : 1 < s * (k + 1) := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [ENNReal.ofReal_mul (by positivity), log_zeta hσ, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hp : (((p : ℕ) : ℝ) ^ (-(s * (k + 1)))) = (((p : ℕ) : ℝ) ^ s)⁻¹ ^ (k + 1) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_mul (Nat.cast_nonneg _), inv_pow]
    congr 1
    exact_mod_cast Real.rpow_natCast _ (k + 1)
  rw [hp, ← pow_mul]
  unfold fS
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma coef_inner (j k : ℕ) :
    ∑' i : ℕ, (if j + 1 = (k + 1) * (i + 1) then
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) else 0) =
      if (k + 1) ∣ (j + 1) then ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (j + 1)) else 0 := by
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    obtain ⟨i₀, rfl⟩ : ∃ i₀, c = i₀ + 1 := by
      rcases c with _ | c
      · simp at hc
      · exact ⟨c, rfl⟩
    rw [tsum_eq_single i₀]
    · rw [if_pos hc]
      congr 2
      have : ((j : ℝ) + 1) = (k + 1) * (i₀ + 1) := by exact_mod_cast hc
      rw [this]
    · intro i hi
      rw [if_neg]
      intro h'
      apply hi
      have := h'.symm.trans hc
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) this)
  · refine ENNReal.tsum_eq_zero.mpr fun i => ?_
    rw [if_neg]
    intro h'
    exact h ⟨i + 1, h'⟩

lemma coef_sum (j : ℕ) :
    ∑' k : ℕ, (if (k + 1) ∣ (j + 1) then
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (j + 1)) else 0) = 1 := by
  have h0 : ∑' d : ℕ, (if d ∣ (j + 1) then
      ENNReal.ofReal ((Nat.totient d : ℝ) / (j + 1)) else 0) = 1 := by
    rw [tsum_eq_sum (s := (j + 1).divisors)]
    · rw [Finset.sum_ite_of_true (fun d hd => Nat.dvd_of_mem_divisors hd)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => by positivity)]
      rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient]
      rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring]
      rw [div_self (by positivity)]
      simp
    · intro d hd
      rw [if_neg]
      intro h
      exact hd (Nat.mem_divisors.mpr ⟨h, by omega⟩)
  have h1 := tsum_eq_zero_add' (f := fun d : ℕ => if d ∣ (j + 1) then
      ENNReal.ofReal ((Nat.totient d : ℝ) / (j + 1)) else 0) ENNReal.summable
  rw [h0] at h1
  rw [h1]
  simp

lemma lambert (x : ℝ≥0∞) :
    ∑' k : ℕ, ∑' i : ℕ,
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) *
          x ^ ((k + 1) * (i + 1)) =
      ∑' j : ℕ, x ^ (j + 1) := by
  have h1 : ∀ k i : ℕ,
      ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) * x ^ ((k + 1) * (i + 1)) =
      ∑' j : ℕ, (if j + 1 = (k + 1) * (i + 1) then
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) else 0) * x ^ (j + 1) := by
    intro k i
    rw [tsum_eq_single ((k + 1) * (i + 1) - 1)]
    · have : (k + 1) * (i + 1) - 1 + 1 = (k + 1) * (i + 1) :=
        Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos i))
      rw [if_pos this, this]
    · intro j hj
      rw [if_neg, zero_mul]
      intro h
      exact hj (Nat.eq_sub_of_add_eq h)
  simp_rw [h1]
  calc ∑' k : ℕ, ∑' i : ℕ, ∑' j : ℕ, (if j + 1 = (k + 1) * (i + 1) then
          ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) else 0) * x ^ (j + 1)
      = ∑' k : ℕ, ∑' j : ℕ, ∑' i : ℕ, (if j + 1 = (k + 1) * (i + 1) then
          ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) else 0) * x ^ (j + 1) :=
        tsum_congr fun k => ENNReal.tsum_comm
    _ = ∑' j : ℕ, ∑' k : ℕ, ∑' i : ℕ, (if j + 1 = (k + 1) * (i + 1) then
          ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k + 1) * (i + 1))) else 0) * x ^ (j + 1) :=
        ENNReal.tsum_comm
    _ = ∑' j : ℕ, x ^ (j + 1) := by
        refine tsum_congr fun j => ?_
        simp_rw [ENNReal.tsum_mul_right, coef_inner, coef_sum, one_mul]

lemma rhs_eq {s : ℝ} (hs : 1 < s) :
    ∑' k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
        Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) =
      ∑' p : Nat.Primes, ∑' j : ℕ, fS s p ^ (j + 1) := by
  simp_rw [term_rhs hs]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun p => lambert (fS s p)

lemma tsum_primes (g : ℕ → ℝ≥0∞) :
    ∑' p : Nat.Primes, g p = ∑' p : ℕ, (if p.Prime then g p else 0) := by
  have h := tsum_subtype {p : ℕ | p.Prime} g
  refine Eq.trans ?_ (h.trans (tsum_congr fun p => ?_))
  · rfl
  · simp [Set.indicator]

lemma fS_le_half {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : 2 ≤ p) : fS s p ≤ 2⁻¹ := by
  unfold fS
  have h1 : (2 : ℝ) ≤ (p : ℝ) ^ s := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    calc (2 : ℝ) ≤ p := h2
      _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
  have h3 : ((p : ℝ) ^ s)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h1
  calc ENNReal.ofReal (((p : ℝ) ^ s)⁻¹) ≤ ENNReal.ofReal (2⁻¹) := ENNReal.ofReal_le_ofReal h3
    _ = 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp

lemma prime_sum_le {s : ℝ} (hs : 1 < s) :
    ∑' p : ℕ, ∑' j : ℕ, (if p.Prime then fS s p ^ (j + 1) else 0) ≤ 2 * ∑' m : ℕ, fS s m := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p.Prime
  · simp only [hp, if_true]
    calc ∑' j : ℕ, fS s p ^ (j + 1) ≤ ∑' j : ℕ, fS s p * 2⁻¹ ^ j := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [pow_succ']
          gcongr
          exact fS_le_half hs hp.two_le
      _ = fS s p * 2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      _ = 2 * fS s p := mul_comm _ _
  · simp [hp]

end MO470495

theorem OMA.solution : type_of% @OMA.S_mo_470495.main := by
  intro s hs
  have hL := MO470495.lhs_eq hs
  have hR := MO470495.rhs_eq hs
  have hZ := MO470495.tsum_fS hs
  refine ⟨?_, ?_⟩
  · rw [hL, hR, hZ]
    congr 1
    refine Eq.trans ?_
      (MO470495.tsum_primes (fun p => ∑' j : ℕ, MO470495.fS s p ^ (j + 1))).symm
    refine tsum_congr fun p => ?_
    by_cases hp : p.Prime <;> simp [hp]
  · rw [hL, hZ]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    refine ne_top_of_le_ne_top ?_ (MO470495.prime_sum_le hs)
    rw [hZ]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
