import OMAStatements.S_mo_491064
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_491064 MeasureTheory Set
open scoped ENNReal

private lemma boxLower (n : ℕ) (x y : ℝ) (hx : radius n / 16 ≤ x) (hx' : x ≤ radius n)
    (hy : 0 ≤ y) (hy' : y ≤ radius n) : (8 : ℝ) ^ n ≤ K x y := by
  let a := (1 / 2 : ℝ) ^ n
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 0 < radius n := by unfold radius; positivity
  have xp : 0 < x := by linarith
  have ap : a ^ 4 = radius n := by
    unfold a radius
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have cont : Continuous (kernel x y) := by
    unfold kernel
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro t
    positivity
  have hi : IntegrableOn (kernel x y) (Icc (0 : ℝ) 1) volume :=
    cont.continuousOn.integrableOn_Icc
  calc
    (8 : ℝ) ^ n = ∫ _t in Icc (0 : ℝ) a, (1 / radius n) := by
      rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left ha.le, smul_eq_mul]
      unfold a radius
      rw [← div_eq_mul_one_div, ← div_pow]
      norm_num
    _ ≤ ∫ t in Icc (0 : ℝ) a, kernel x y t := by
      apply setIntegral_mono_on (continuousOn_const.integrableOn_Icc)
        (cont.continuousOn.integrableOn_Icc) measurableSet_Icc
      intro t ht
      have tp : t ^ 4 ≤ radius n := (pow_le_pow_left₀ ht.1 ht.2 4).trans_eq ap
      have hm : 0 < x + t ^ 4 := by positivity
      have e₁ : (x + t ^ 4) ^ 2 ≤ (2 * radius n) ^ 2 :=
        pow_le_pow_left₀ hm.le (by linarith) _
      have e₂ : y ^ 2 ≤ radius n ^ 2 := pow_le_pow_left₀ hy hy' _
      unfold kernel
      rw [div_le_div_iff₀ hr (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hx hr.le,
        mul_nonneg (show 0 ≤ t ^ 4 by positivity) hr.le]
    _ ≤ K x y := by
      apply setIntegral_mono_set hi
      · exact Filter.Eventually.of_forall fun t => by
          change 0 ≤ kernel x y t
          unfold kernel
          positivity
      · exact Filter.Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans ha'⟩

private lemma ascent (n k : ℕ) (hk : k < 8 ^ n) :
    ENNReal.ofReal (radius n * 2 ^ n) ≤ mass n k := by
  have hr : 0 < radius n := by unfold radius; positivity
  have hk' : (k : ℝ) + 1 ≤ (8 : ℝ) ^ n := by exact_mod_cast hk
  calc
    _ = ∫⁻ _s in Icc (0 : ℝ) 1, ENNReal.ofReal (radius n * 2 ^ n) := by
      simp [Real.volume_Icc]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      obtain ⟨hs, hs'⟩ := hs
      have u : ((k : ℝ) + s / 2) / 8 ^ n ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have xlo : radius n / 16 ≤ abscissa n k s :=
        le_add_of_nonneg_right (by positivity)
      have xhi : abscissa n k s ≤ radius n := by
        unfold abscissa
        linarith [mul_le_mul_of_nonneg_left u (show 0 ≤ 15 * radius n / 16 by positivity)]
      have h := boxLower n _ (radius n * s) xlo xhi (by positivity)
        (mul_le_of_le_one_right hr.le hs')
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hr.le
      apply Real.le_sqrt_of_sq_le
      refine le_trans ?_ h
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem OMA.solution : type_of% @OMA.S_mo_491064.main := by
  refine ⟨?_, boxLower, ?_⟩
  · simp only [radius, ← mul_pow]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · have per (n : ℕ) : (1 : ℝ≥0∞) ≤ ∑ k ∈ Finset.range (8 ^ n), mass n k := by
      calc
        1 = ∑ _k ∈ Finset.range (8 ^ n), ENNReal.ofReal (radius n * 2 ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          push_cast
          simp only [radius, ← mul_pow]
          norm_num
        _ ≤ _ := Finset.sum_le_sum (fun k hk => ascent n k (Finset.mem_range.mp hk))
    apply top_unique
    calc
      ∞ = ∑' _n : ℕ, (1 : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ _ := ENNReal.tsum_le_tsum per

