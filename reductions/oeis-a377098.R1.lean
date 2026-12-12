import OMAStatements.S_oeis_a377098

/-!
A renewal reduction of the factorial asymptotic. The hypotheses are a
finite window, a positive recurrence with a small mass error, and a
contractive inequality for jumps. The estimates leading to these
hypotheses are given in the paper proof, desk notes 2406122, 2406131,
2406137. We prove the stability bound and convergence here.
-/

namespace OMA.R_oeis_a377098_R1

open OMA.S_oeis_a377098

open Finset Filter Topology

-- Sum the renewal inequality on a finite triangle. Each column contains
-- only an initial segment of the total variation, so no limiting
-- interchange or a priori summability of the jumps is needed.
theorem renewalLimit (v : ℕ → ℝ)
    (h : ∃ (N : ℕ) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) ∧
      (∀ t, (∑ i ∈ range t, u i) ≤ 4/5) ∧
      ∀ n ≥ N, |v (n+1) - v n| ≤ 1 / ((n:ℝ)+1)^2 +
        ∑ i ∈ range n, u i * |v (n-i) - v (n-i-1)|) :
    ∃ c : ℝ, Tendsto v atTop (𝓝 c) := by
  obtain ⟨N,u,hu,hU,hstep⟩ := h
  let d (n : ℕ) := |v (n+1) - v n|
  let f (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^2
  let e (n : ℕ) : ℝ := if n < N then d n else 0
  let w (n : ℕ) := ∑ i ∈ range n, u i * d (n-i-1)
  have hd (n : ℕ) : 0 ≤ d n := abs_nonneg _
  have hf (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have he (n : ℕ) : 0 ≤ e n := by unfold e; split <;> simp [hd]
  have sf : Summable f := by
    have s : Summable (fun n : ℕ => (1:ℝ) / (n:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa [f] using (summable_nat_add_iff 1).mpr s
  have se : Summable e := by
    apply summable_of_ne_finset_zero (s := range N)
    intro n hn
    simp only [mem_range] at hn
    exact if_neg hn
  have hmajor (n : ℕ) : d n ≤ e n + f n + w n := by
    by_cases hN : n < N
    · have hw : 0 ≤ w n := sum_nonneg fun i _ => mul_nonneg (hu i) (hd _)
      rw [show e n = d n from if_pos hN]
      linarith [hf n]
    · have eq : w n = ∑ i ∈ range n, u i * |v (n-i) - v (n-i-1)| := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        unfold d
        rw [show n-i-1+1 = n-i by omega]
      rw [show e n = 0 from if_neg hN, zero_add, eq]
      exact hstep n (le_of_not_gt hN)
  have triangle (t : ℕ) : ∑ n ∈ range t, w n =
      ∑ i ∈ range t, u i * ∑ j ∈ range (t-i-1), d j := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, ih, sum_range_succ (fun i => u i * ∑ j ∈ range (t+1-i-1), d j),
          show t+1-t-1 = 0 by omega, range_zero, sum_empty, mul_zero, add_zero]
      unfold w
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show t+1-i-1 = (t-i-1)+1 by omega, sum_range_succ, mul_add]
  have hw (t : ℕ) : ∑ n ∈ range t, w n ≤ (4/5) * ∑ n ∈ range t, d n := by
    rw [triangle]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hU t)
      (show 0 ≤ ∑ n ∈ range t, d n from sum_nonneg fun i _ => hd i))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hu i)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => hd j)
  have cap (t : ℕ) :
      ∑ n ∈ range t, d n ≤ 5 * ((∑' n, e n) + ∑' n, f n) := by
    have hsum := sum_le_sum (s := range t) (fun i _ => hmajor i)
    rw [sum_add_distrib, sum_add_distrib] at hsum
    linarith only [hsum, hw t, se.sum_le_tsum (range t) (fun i _ => he i),
      sf.sum_le_tsum (range t) (fun i _ => hf i)]
  have sd : Summable d := by
    apply summable_of_sum_le (c := 5 * ((∑' n, e n) + ∑' n, f n)) hd
    intro s
    refine le_trans ?_ (cap (s.sup id + 1))
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hd i)
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have jumps : Summable (fun n => v (n+1) - v n) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using sd
  refine ⟨(∑' n, (v (n+1) - v n)) + v 0, ?_⟩
  simpa only [sum_range_sub, sub_add_cancel] using
    jumps.hasSum.tendsto_sum_nat.add_const (v 0)


private theorem average_estimate (s : Finset ℕ) (v w : ℕ → ℝ)
    (c M ε : ℝ) (hc : |c| ≤ 1/2) (hm : 0 ≤ M) (hm' : M ≤ 1/2)
    (he : 0 ≤ ε)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hv : ∀ i ∈ s, |v i - c| ≤ M)
    (mass : |(∑ i ∈ s, w i) - 1| ≤ ε) :
    |(∑ i ∈ s, w i * v i) - c| ≤ M + ε := by
  have hsum : |∑ i ∈ s, w i * (v i - c)| ≤ (1 + ε)*M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hm0 : (∑ i ∈ s, w i) ≤ 1 + ε := by linarith [(abs_le.mp mass).2]
    calc
      _ ≤ ∑ i ∈ s, w i * M := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm0 hm
  have hconst : |((∑ i ∈ s, w i) - 1) * c| ≤ ε * (1/2) := by
    rw [abs_mul]
    exact mul_le_mul mass hc (abs_nonneg _) he
  have id : (∑ i ∈ s, w i * v i) - c =
      (∑ i ∈ s, w i * (v i - c)) + ((∑ i ∈ s, w i) - 1)*c := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [hsum, hconst, mul_le_mul_of_nonneg_left hm' he]

theorem amplitude (v : ℕ → ℝ)
    (base : ∀ n : ℕ, 325 ≤ n → n ≤ 650 →
      |v n - 0.099811159688050430| ≤ 1 / 10^17)
    (advance : ∀ n : ℕ, 650 < n →
      (∀ i ∈ Ico 325 n, |v i - 0.099811159688050430| ≤ 2 / 10^17) →
      ∃ w : ℕ → ℝ, (∀ i ∈ Ico 325 n, 0 ≤ w i) ∧
        |(∑ i ∈ Ico 325 n, w i) - 1| ≤ (1 / 10^15) / (n:ℝ)^2 ∧
        |v n - ∑ i ∈ Ico 325 n, w i * v i| ≤ (1 / 10^15) / (n:ℝ)^2) :
    ∀ n : ℕ, 325 ≤ n → |v n - 0.099811159688050430| ≤ 2 / 10^17 := by
  let c : ℝ := 0.099811159688050430
  let A : ℝ := 2 / 10^17
  let B : ℝ := 2 / 10^15
  have Bpos : 0 < B := by unfold B; norm_num
  have aux : ∀ n : ℕ, 325 ≤ n → |v n - c| ≤ A - B / (n:ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have nr : (325:ℝ) ≤ n := by exact_mod_cast hn
      have hn' : 0 < (n:ℝ) := by linarith
      by_cases h : n ≤ 650
      · have b := base n hn h
        have small := div_le_div_of_nonneg_left Bpos.le (by norm_num : (0:ℝ)<325) nr
        unfold c A
        unfold B at small ⊢
        linarith only [small,b]
      have den : (325:ℝ) ≤ (n:ℝ)-1 := by
        have : (650:ℝ) < (n:ℝ) := by exact_mod_cast lt_of_not_ge h
        linarith
      have dpos : 0 < (n:ℝ)-1 := by linarith
      let M := A - B / ((n:ℝ)-1)
      have bound (i : ℕ) (hi : i ∈ Ico 325 n) : |v i - c| ≤ M := by
        obtain ⟨a,b⟩ := mem_Ico.mp hi
        apply (ih i b a).trans
        have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
        have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast b
        exact sub_le_sub_left (div_le_div_of_nonneg_left Bpos.le ip (by linarith)) A
      have M0 : 0 ≤ M := (abs_nonneg _).trans (bound 325 (mem_Ico.mpr ⟨le_rfl, by omega⟩))
      have Mu : M ≤ A := sub_le_self _ (div_nonneg Bpos.le dpos.le)
      obtain ⟨w,hw,hm,hv⟩ := advance n (by omega) (fun i hi => (bound i hi).trans Mu)
      have err := average_estimate (Ico 325 n) v w c M _ (by unfold c; norm_num)
        M0 (Mu.trans (by unfold A; norm_num)) (by positivity) hw bound hm
      have budget : (1 / 10^15) / (n:ℝ)^2 + (M + (1 / 10^15) / (n:ℝ)^2) ≤
          A - B / (n:ℝ) := by
        unfold M B
        field_simp
        nlinarith only [hn']
      exact (abs_sub_le _ (∑ i ∈ Ico 325 n, w i * v i) _).trans
        ((add_le_add hv err).trans budget)
  intro n hn
  exact (aux n hn).trans (sub_le_self _ (by positivity))

/-- The finite window for the corrected sequence. -/
def H1 : Prop :=
  ∀ W : ℝ, W * Real.exp W = 1 →
  let Q : ℝ → ℝ := fun x => 1
    - 0.39488142940987034556 * x^1
    - 3.94338929012751103668 * x^2
    - 15.8283811770019364166 * x^3
    - 102.322876920934877875 * x^4
    - 872.039107933165015251 * x^5
    - 9048.00768079041712923 * x^6
    - 109181.791604282387340 * x^7
    - 1491007.35630715486032 * x^8
    - 22639218.7337507662167 * x^9
  let α := 2 * W - 3 + 4 / (1 + W)
  let v : ℕ → ℝ := fun n => ((a n : ℝ) * W^n) /
    ((n.factorial : ℝ) * (n : ℝ)^α * Q (1 / (n : ℝ)))
  ∀ n : ℕ, 325 ≤ n → n ≤ 650 →
      |v n - 0.099811159688050430| ≤ 1 / 10^17

/-- The one-large-part expansion and its mass and remainder bounds. -/
def H2 : Prop :=
  ∀ W : ℝ, W * Real.exp W = 1 →
  let Q : ℝ → ℝ := fun x => 1
    - 0.39488142940987034556 * x^1
    - 3.94338929012751103668 * x^2
    - 15.8283811770019364166 * x^3
    - 102.322876920934877875 * x^4
    - 872.039107933165015251 * x^5
    - 9048.00768079041712923 * x^6
    - 109181.791604282387340 * x^7
    - 1491007.35630715486032 * x^8
    - 22639218.7337507662167 * x^9
  let α := 2 * W - 3 + 4 / (1 + W)
  let v : ℕ → ℝ := fun n => ((a n : ℝ) * W^n) /
    ((n.factorial : ℝ) * (n : ℝ)^α * Q (1 / (n : ℝ)))
  ∀ n : ℕ, 650 < n →
      (∀ i ∈ Ico 325 n, |v i - 0.099811159688050430| ≤ 2 / 10^17) →
      ∃ w : ℕ → ℝ, (∀ i ∈ Ico 325 n, 0 ≤ w i) ∧
        |(∑ i ∈ Ico 325 n, w i) - 1| ≤ (1 / 10^15) / (n:ℝ)^2 ∧
        |v n - ∑ i ∈ Ico 325 n, w i * v i| ≤ (1 / 10^15) / (n:ℝ)^2

/-- The jump estimate from the limiting shifted Poisson kernel. -/
def H3 : Prop :=
  ∀ W : ℝ, W * Real.exp W = 1 →
  let Q : ℝ → ℝ := fun x => 1
    - 0.39488142940987034556 * x^1
    - 3.94338929012751103668 * x^2
    - 15.8283811770019364166 * x^3
    - 102.322876920934877875 * x^4
    - 872.039107933165015251 * x^5
    - 9048.00768079041712923 * x^6
    - 109181.791604282387340 * x^7
    - 1491007.35630715486032 * x^8
    - 22639218.7337507662167 * x^9
  let α := 2 * W - 3 + 4 / (1 + W)
  let v : ℕ → ℝ := fun n => ((a n : ℝ) * W^n) /
    ((n.factorial : ℝ) * (n : ℝ)^α * Q (1 / (n : ℝ)))
  (∀ n : ℕ, 325 ≤ n → |v n - 0.099811159688050430| ≤ 2 / 10^17) →
    ∃ (N : ℕ) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) ∧
      (∀ t, (∑ i ∈ range t, u i) ≤ 4/5) ∧
      ∀ n ≥ N, |v (n+1) - v n| ≤ 1 / ((n:ℝ)+1)^2 +
        ∑ i ∈ range n, u i * |v (n-i) - v (n-i-1)|

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a377098.main := by
  intro h1 h2 h3 W hw
  let Q : ℝ → ℝ := fun x => 1
    - 0.39488142940987034556 * x^1
    - 3.94338929012751103668 * x^2
    - 15.8283811770019364166 * x^3
    - 102.322876920934877875 * x^4
    - 872.039107933165015251 * x^5
    - 9048.00768079041712923 * x^6
    - 109181.791604282387340 * x^7
    - 1491007.35630715486032 * x^8
    - 22639218.7337507662167 * x^9
  let α := 2 * W - 3 + 4 / (1 + W)
  let v : ℕ → ℝ := fun n => ((a n : ℝ) * W^n) /
    ((n.factorial : ℝ) * (n : ℝ)^α * Q (1 / (n : ℝ)))
  have bound := amplitude v (h1 W hw) (h2 W hw)
  obtain ⟨c, lim⟩ := renewalLimit v (h3 W hw bound)
  have tight : |c - 0.099811159688050430| ≤ 2 / 10^17 := by
    apply le_of_tendsto (lim.sub_const _).abs
    filter_upwards [eventually_ge_atTop 325] with n hn
    exact bound n hn
  obtain ⟨cl,cu⟩ := abs_le.mp tight
  have cp : 0 < c := by linarith only [cl]
  refine ⟨c, by linarith only [cl], by linarith only [cu], ?_⟩
  have wp : W ≠ 0 := by intro e; rw [e, zero_mul] at hw; norm_num at hw
  have cont : Continuous Q := by unfold Q; fun_prop
  have zero : Q 0 = 1 := by unfold Q; norm_num
  have qlim : Tendsto (fun n : ℕ => Q (1 / (n:ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,zero] using
      (cont.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have good : ∀ᶠ n : ℕ in atTop, Q (1 / (n:ℝ)) ≠ 0 :=
    qlim.eventually_ne (by norm_num)
  have ratio := (lim.mul qlim).div_const c
  rw [mul_one, div_self cp.ne'] at ratio
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply ratio.congr'
  filter_upwards [good, eventually_gt_atTop 0] with n hq hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : (n:ℝ)^α ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  change (((a n : ℝ) * W^n) / ((n.factorial : ℝ) * (n : ℝ)^α * Q (1 / (n : ℝ)))) *
    Q (1 / (n:ℝ)) / c = (a n : ℝ) / (c * (n.factorial : ℝ) * (n : ℝ)^α / W^n)
  field_simp

end OMA.R_oeis_a377098_R1
