import OMAStatements.S_arxiv_1811_05300

open OMA.S_arxiv_1811_05300

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  let c := t*δ
  have hc : 0 < c := mul_pos ht hδ
  have hfreq (n : ℕ) : frequency n = (2*(n:ℝ)+1)*(Real.pi/2) := by
    simp [frequency, Nat.cast_add, Nat.cast_mul]
  have hlo (n : ℕ) : (n : ℝ)+1 ≤ frequency n := by
    rw [hfreq]
    have hp : 1 ≤ Real.pi/2 := by linarith [Real.pi_gt_three]
    calc
      _ ≤ 2*(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = (2*(n:ℝ)+1)*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hhi (n : ℕ) : frequency n ≤ Real.pi*((n:ℝ)+1) := by
    rw [hfreq]
    nlinarith [Real.pi_pos]
  have hfn (n : ℕ) : 1 ≤ frequency n :=
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1:ℝ) ≤ (n:ℝ)+1).trans (hlo n)
  have hweight (n : ℕ) : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
  have hU : Summable (fun n => heatWeight δ t n * frequency n) := by
    have hs0 : Summable (fun n : ℕ => Real.exp (-c*n)) := by
      simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hc
    have hs1 : Summable (fun n : ℕ => (n:ℝ)*Real.exp (-c*n)) := by
      simpa using Real.summable_pow_mul_exp_neg_nat_mul 1 hc
    have hs : Summable (fun n : ℕ => (Real.pi/2)*((n:ℝ)+1)*Real.exp (-c*n)) := by
      have hEq : (fun n : ℕ => (Real.pi/2)*((n:ℝ)+1)*Real.exp (-c*n)) =
          fun n : ℕ => (Real.pi/2)*((n:ℝ)*Real.exp (-c*n)+Real.exp (-c*n)) := by
        funext n
        ring
      rw [hEq]
      exact (hs1.add hs0).mul_left (Real.pi/2)
    refine hs.of_nonneg_of_le (fun n => mul_nonneg (hweight n) (by linarith [hfn n])) ?_
    intro n
    have hn' : (n:ℝ) ≤ frequency n ^ 2 := by
      have hd := mul_nonneg (show 0 ≤ frequency n - 1 by linarith [hfn n])
        (show 0 ≤ frequency n by linarith [hfn n])
      nlinarith only [hd,hlo n]
    have he : Real.exp (-c*frequency n^2) ≤ Real.exp (-c*n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn' (neg_nonpos.mpr hc.le))
    calc
      _ = (frequency n/2)*Real.exp (-c*frequency n^2) := by unfold heatWeight c; ring
      _ ≤ _ := mul_le_mul (by linarith [hhi n]) he (Real.exp_nonneg _) (by positivity)
  have hD (f df : ℝ → ℝ) (hd : ∀ s, HasDerivAt f (df s) s)
      (hf : ∀ s, |f s| ≤ 1) (hdf : ∀ s, |df s| ≤ 1) (a b : ℝ) :
      deriv (fun z => kernel f δ t z b) a =
        ∑' n, heatWeight δ t n * (df (frequency n*a)*frequency n) * f (frequency n*b) := by
    unfold kernel
    refine (hasDerivAt_tsum (y₀ := (0:ℝ))
      (g := fun n z => heatWeight δ t n * f (frequency n*z) * f (frequency n*b))
      (g' := fun n z => heatWeight δ t n * (df (frequency n*z)*frequency n) * f (frequency n*b))
      hU ?_ ?_ ?_ a).deriv
    · intro n s
      have hh : HasDerivAt (fun z : ℝ => frequency n*z) (frequency n) s := by
        simpa using (hasDerivAt_id s).const_mul (frequency n)
      exact ((((hd (frequency n*s)).comp s hh).const_mul (heatWeight δ t n)).mul_const
        (f (frequency n*b)))
    · intro n s
      have hpos : 0 ≤ frequency n := by linarith [hfn n]
      rw [Real.norm_eq_abs]
      simp only [abs_mul, abs_of_nonneg (hweight n), abs_of_nonneg hpos]
      calc
        _ ≤ heatWeight δ t n * (1*frequency n) * 1 := by gcongr <;> first | apply hdf | apply hf | exact hweight n | exact mul_nonneg (hweight n) (mul_nonneg zero_le_one hpos)
        _ = _ := by ring
    · refine hU.of_norm_bounded fun n => ?_
      rw [Real.norm_eq_abs]
      simp only [abs_mul, abs_of_nonneg (hweight n)]
      calc
        _ ≤ heatWeight δ t n * 1 * 1 := by gcongr <;> first | apply hf | exact hweight n | exact mul_nonneg (hweight n) zero_le_one
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hfn n) (hweight n)
  have hC := hD Real.cos (fun s => -Real.sin s) Real.hasDerivAt_cos
    Real.abs_cos_le_one (fun s => by simpa only [abs_neg] using Real.abs_sin_le_one s)
  have hS := hD Real.sin Real.cos Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one
  have hsym (f : ℝ→ℝ) : (fun z => kernel f δ t x z) = (fun z => kernel f δ t z x) := by
    funext z
    unfold kernel
    apply tsum_congr
    intro n
    ring
  constructor
  · rw [hS, hsym, hC, ← tsum_neg]
    apply tsum_congr
    intro n
    ring
  · rw [hC, hsym, hS, ← tsum_neg]
    apply tsum_congr
    intro n
    ring
