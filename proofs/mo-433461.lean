import OMAStatements.S_mo_433461
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set OMA.S_mo_433461

private theorem fluxBound (n : ℕ) : 1 ≤ |flux n| := by
  simp only [flux, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, freq,
    abs_of_pos (by positivity : 0 < (n:ℝ)+1), abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]

theorem OMA.solution : type_of% @OMA.S_mo_433461.main := by
  intro T hT F E L v C M w hC hM hf _ hv hb he
  let a := Real.pi^2*T/4
  have ha : 0 < a := by unfold a; positivity
  have hsum : Summable (fun n => weight T F n • v n) := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_exp_neg_nat.mul_left (C*M)) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((w+1)/a))] with n hn
    have hex : -a * ((n:ℝ)+1)^2 + w*((n:ℝ)+1) ≤ -(n:ℝ) := by
      have hh := (div_le_iff₀ ha).mp hn
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (n:ℝ)+1 by positivity),
        mul_nonneg ha.le (show 0 ≤ (n:ℝ)+1 by positivity)]
    have hi : |F n / flux n| ≤ C := by
      rw [abs_div]
      exact (div_le_self (abs_nonneg _) (fluxBound n)).trans (hf n)
    rw [norm_smul, Real.norm_eq_abs, weight, abs_mul, abs_neg,
      abs_of_pos (show 0 < decay T n from Real.exp_pos _)]
    calc
      _ ≤ C * decay T n * (M * Real.exp (w*((n:ℝ)+1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le) (hb n)
          (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = C*M*Real.exp (-a*((n:ℝ)+1)^2 + w*((n:ℝ)+1)) := by
        rw [Real.exp_add]
        unfold decay a
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (mul_nonneg hC hM)
  let q := ∑' n, weight T F n • v n
  have hm (i : ℕ) : L i q = weight T F i := by
    unfold q
    rw [(L i).map_tsum hsum, tsum_eq_single i]
    · simp [hv]
    · intro j hj
      simp [hv, Ne.symm hj]
  refine ⟨q, hsum.hasSum, hm, ?_⟩
  intro x hx
  rw [he q x hx]
  have zero (n : ℕ) : decay T n ^ 2 * F n + flux n * decay T n * L n q = 0 := by
    have hn : flux n ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one (fluxBound n))
    rw [hm, weight]
    field_simp
    ring
  simp [zero]
