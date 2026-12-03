import OMAStatements.S_mo_239819
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology

namespace B239819
noncomputable def a (j : ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, s ^ k / ((k.factorial : ℝ) * (k + j).factorial)

lemma term_bound (j k : ℕ) {s R : ℝ} (hR : |s| ≤ R) :
    ‖s ^ k / ((k.factorial : ℝ) * (k + j).factorial)‖ ≤ R ^ k / k.factorial := by
  have hk : (0 : ℝ) < k.factorial := by positivity
  have hj : (1 : ℝ) ≤ (k + j).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + j))
  rw [norm_div, norm_pow, Real.norm_eq_abs, norm_mul, Real.norm_natCast, Real.norm_natCast]
  calc
    |s| ^ k / ((k.factorial : ℝ) * (k + j).factorial) ≤ R ^ k / ((k.factorial : ℝ) * (k + j).factorial) := by gcongr
    _ ≤ R ^ k / k.factorial := by
      apply div_le_div_of_nonneg_left (pow_nonneg ((abs_nonneg s).trans hR) _) hk
      nlinarith

lemma summable_a (j : ℕ) (s : ℝ) :
    Summable (fun k : ℕ => s ^ k / ((k.factorial : ℝ) * (k + j).factorial)) :=
  .of_norm_bounded (Real.summable_pow_div_factorial |s|) (fun k => term_bound j k le_rfl)

lemma a_zero (j : ℕ) : a j 0 = 1 / (j.factorial : ℝ) := by
  unfold a
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

lemma shift_deriv (j k : ℕ) (s : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ (k + 1) / (((k + 1).factorial : ℝ) * (k + 1 + j).factorial))
      (s ^ k / ((k.factorial : ℝ) * (k + (j + 1)).factorial)) s := by
  convert! ((hasDerivAt_pow (k + 1) s).div_const (((k + 1).factorial : ℝ) * (k + 1 + j).factorial)) using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hj : ((k + 1 + j).factorial : ℝ) ≠ 0 := by positivity
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show k + (j + 1) = k + 1 + j by omega]
  field_simp

lemma a_hasDerivAt (j : ℕ) (s : ℝ) : HasDerivAt (a j) (a (j + 1) s) s := by
  let R := |s| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hs : s ∈ Metric.ball (0 : ℝ) R := by simpa [Metric.mem_ball, Real.dist_eq, R] using (lt_add_one |s|)
  have hz : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := by simpa using hR
  have hd := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    (Metric.isOpen_ball) (convex_ball (0 : ℝ) R).isPreconnected
    (fun k z _ => shift_deriv j k z)
    (fun k z hz => term_bound (j + 1) k (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hz)))
    hz ((summable_a j 0).comp_injective Nat.succ_injective) hs
  have heq (z : ℝ) : a j z = 1 / (j.factorial : ℝ) +
      ∑' k : ℕ, z ^ (k + 1) / (((k + 1).factorial : ℝ) * (k + 1 + j).factorial) := by
    simpa [a] using (summable_a j z).tsum_eq_zero_add
  convert! hd.const_add (1 / (j.factorial : ℝ)) using 1
  funext z
  exact heq z

lemma a_cont (j : ℕ) : Continuous (a j) := continuous_iff_continuousAt.mpr (fun s => (a_hasDerivAt j s).continuousAt)

lemma recurrence (s : ℝ) : a 0 s = a 1 s + s * a 2 s := by
  rw [a, a, a, (summable_a 0 s).tsum_eq_zero_add, (summable_a 1 s).tsum_eq_zero_add]
  norm_num only [pow_zero, Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, div_one]
  have hs1 : Summable (fun k : ℕ => s ^ (k + 1) / (((k + 1).factorial : ℝ) * (k + 1 + 1).factorial)) := by
    simpa only [Function.comp_def, Nat.succ_eq_add_one] using (summable_a 1 s).comp_injective Nat.succ_injective
  rw [← tsum_mul_left, add_assoc, ← hs1.tsum_add ((summable_a 2 s).mul_left s)]
  congr 1
  apply tsum_congr
  intro k
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_zero]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  <;> ring

noncomputable def I (t : ℝ) : ℝ := a 0 (t ^ 2 / 4)
noncomputable def J (t : ℝ) : ℝ := t / 2 * a 1 (t ^ 2 / 4)

lemma I_deriv (t : ℝ) : HasDerivAt I (J t) t := by
  convert! (a_hasDerivAt 0 (t ^ 2 / 4)).comp t ((hasDerivAt_pow 2 t).div_const 4) using 1 <;>
    simp only [I, J, Nat.reduceAdd, Nat.reduceSub, pow_one] <;> ring
lemma J_deriv (t : ℝ) : HasDerivAt J (I t - a 1 (t ^ 2 / 4) / 2) t := by
  convert! (((hasDerivAt_id t).div_const 2).mul ((a_hasDerivAt 1 (t ^ 2 / 4)).comp t ((hasDerivAt_pow 2 t).div_const 4))) using 1
  dsimp [I]
  rw [recurrence]
  norm_num
  ring
lemma I_cont : Continuous I := continuous_iff_continuousAt.mpr (fun t => (I_deriv t).continuousAt)
lemma J_cont : Continuous J := continuous_iff_continuousAt.mpr (fun t => (J_deriv t).continuousAt)
lemma I_zero : I 0 = 1 := by simp [I, a_zero]
lemma J_zero : J 0 = 0 := by simp [J]
lemma a_pos (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < a j s := by
  apply lt_of_lt_of_le (show (0 : ℝ) < 1 / j.factorial by positivity)
  dsimp [a]
  convert! (summable_a j s).le_tsum 0 (fun k _ => by positivity) using 1 <;> simp
lemma I_pos (t : ℝ) : 0 < I t := a_pos 0 (by positivity)
lemma J_pos {t : ℝ} (ht : 0 < t) : 0 < J t := by
  dsimp [J]
  exact mul_pos (by positivity) (a_pos 1 (by positivity))

noncomputable def r (t : ℝ) : ℝ := J t / I t
lemma r_cont : Continuous r := J_cont.div I_cont (fun t => (I_pos t).ne')
lemma r_zero : r 0 = 0 := by simp [r, J_zero]
lemma r_pos {t : ℝ} (ht : 0 < t) : 0 < r t := div_pos (J_pos ht) (I_pos t)
lemma r_deriv {t : ℝ} (ht : t ≠ 0) : HasDerivAt r (1 - r t / t - r t ^ 2) t := by
  convert! (J_deriv t).div (I_deriv t) (I_pos t).ne' using 1
  dsimp [r, J]
  field_simp [ht, (I_pos t).ne']
  <;> ring
lemma r_deriv_zero : HasDerivAt r (1 / 2) 0 := by
  convert! (J_deriv 0).div (I_deriv 0) (I_pos 0).ne' using 1 <;> norm_num [I_zero, J_zero, a_zero]



lemma linear_nonneg {g c f : ℝ → ℝ} (hg : Continuous g) (hc : Continuous c)
    (h0 : 0 ≤ g 0) (hd : ∀ t : ℝ, 0 < t → HasDerivAt g (f t - c t * g t) t)
    (hf : ∀ t : ℝ, 0 < t → 0 ≤ f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  let C : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, c y
  have hC (x : ℝ) : HasDerivAt C (c x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hCc : Continuous C := continuous_iff_continuousAt.mpr (fun x => (hC x).continuousAt)
  have hpc : Continuous (fun x => Real.exp (C x) * g x) := (Real.continuous_exp.comp hCc).mul hg
  have hpd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => Real.exp (C y) * g y) (Real.exp (C x) * f x) x := by
    convert! ((hC x).exp.mul (hd x hx)) using 1 <;> ring
  have hm : MonotoneOn (fun x => Real.exp (C x) * g x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hpc.continuousOn
    · intro x hx
      exact (hpd x (by simpa only [interior_Ici, mem_Ioi] using hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hpd x (by simpa only [interior_Ici, mem_Ioi] using hx)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hf x (by simpa only [interior_Ici, mem_Ioi] using hx))
  have hp := hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have hC0 : C 0 = 0 := by simp [C]
  change Real.exp (C 0) * g 0 ≤ Real.exp (C t) * g t at hp
  rw [hC0, Real.exp_zero, one_mul] at hp
  exact nonneg_of_mul_nonneg_right (h0.trans hp) (Real.exp_pos _)

noncomputable def d (t : ℝ) : ℝ := a 1 (t ^ 2 / 4) / (2 * I t)
lemma d_cont : Continuous d :=
  ((a_cont 1).comp (by fun_prop)).div (continuous_const.mul I_cont) (fun t => mul_ne_zero (by norm_num) (I_pos t).ne')
lemma d_pos (t : ℝ) : 0 < d t := by
  dsimp [d]
  exact div_pos (a_pos 1 (by positivity)) (mul_pos (by norm_num) (I_pos t))
lemma d_zero : d 0 = 1 / 2 := by simp [d, I_zero, a_zero]
lemma r_eq_mul_d (t : ℝ) : r t = t * d t := by
  dsimp [r, J, d]
  ring
lemma d_eq_div {t : ℝ} (ht : t ≠ 0) : d t = r t / t := by
  rw [r_eq_mul_d]
  field_simp

noncomputable def H (t : ℝ) : ℝ := 2 * r t - r t ^ 3 - t + t * r t ^ 2
lemma H_cont : Continuous H :=
  (((r_cont.const_mul 2).sub (r_cont.pow 3)).sub continuous_id).add (continuous_id.mul (r_cont.pow 2))
lemma tH_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => s * H s)
      (r t ^ 5 - (2 * r t - r t * d t) * (t * H t)) t := by
  have hr := r_deriv ht.ne'
  have hH := (((hr.const_mul 2).sub (hr.pow 3)).sub (hasDerivAt_id t)).add
    ((hasDerivAt_id t).mul (hr.pow 2))
  convert! (hasDerivAt_id t).mul hH using 1
  rw [d_eq_div ht.ne']
  simp only [H, id_eq, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [ht.ne']
  <;> ring
lemma H_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ H t := by
  have hp := linear_nonneg (continuous_id.mul H_cont)
    ((r_cont.const_mul 2).sub (r_cont.mul d_cont)) (by simp)
    (fun s hs => tH_deriv hs) (fun s hs => pow_nonneg (r_pos hs).le 5) ht.le
  change 0 ≤ t * H t at hp
  exact nonneg_of_mul_nonneg_right hp ht

noncomputable def Q (t : ℝ) : ℝ := 1 / d t - 2 - Real.log (I t)
lemma Q_zero : Q 0 = 0 := by norm_num [Q, d_zero, I_zero]
lemma Q_cont : Continuous Q := by
  unfold Q
  exact ((continuous_const.div d_cont (fun t => (d_pos t).ne')).sub continuous_const).sub
    (I_cont.log (fun t => (I_pos t).ne'))
lemma Q_eq {t : ℝ} (ht : t ≠ 0) : Q t = t / r t - 2 - Real.log (I t) := by
  rw [Q, r_eq_mul_d]
  field_simp
lemma Q_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt Q (H t / r t ^ 2) t := by
  have hq := (((hasDerivAt_id t).div (r_deriv ht.ne') (r_pos ht).ne').sub_const 2).sub
    ((I_deriv t).log (I_pos t).ne')
  have he : Q =ᶠ[𝓝 t] (fun s => s / r s - 2 - Real.log (I s)) := by
    filter_upwards [eventually_ne_nhds ht.ne'] with s hs
    exact Q_eq hs
  convert! hq.congr_of_eventuallyEq he using 1
  simp only [H, r, id_eq, Pi.sub_apply, Pi.div_apply]
  have hI : I t ≠ 0 := (I_pos t).ne'
  have hJ : J t ≠ 0 := (J_pos ht).ne'
  field_simp [hI, hJ, ht.ne']
  <;> ring
lemma Q_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Q t := by
  have hm : MonotoneOn Q (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) Q_cont.continuousOn
    · intro x hx
      exact (Q_deriv (by simpa only [interior_Ici, mem_Ioi] using hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
      rw [(Q_deriv hx0).deriv]
      exact div_nonneg (H_nonneg hx0) (sq_nonneg _)
  simpa only [Q_zero] using hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht

noncomputable def b (t : ℝ) : ℝ := 1 - 1 / (2 * (1 + max t 0))
lemma b_cont : Continuous b := by
  unfold b
  exact continuous_const.sub (continuous_const.div
    (continuous_const.mul (continuous_const.add (continuous_id.max continuous_const)))
    (fun t => by have hm := le_max_right t 0; positivity))
lemma b_eq {t : ℝ} (ht : 0 ≤ t) : b t = 1 - 1 / (2 * (1 + t)) := by simp [b, max_eq_left ht]
lemma b_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt b (1 / (2 * (1 + t) ^ 2)) t := by
  have he : b =ᶠ[𝓝 t] (fun s : ℝ => 1 - 1 / (2 * (1 + s))) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact b_eq hs.le
  have hn : 2 * (1 + t) ≠ 0 := by positivity
  convert! (((hasDerivAt_const t 1).sub
    ((hasDerivAt_const t 1).div (((hasDerivAt_id t).const_add 1).const_mul 2) hn)).congr_of_eventuallyEq he) using 1
  simp only [id_eq]
  field_simp
  <;> ring
lemma barrier_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => s * (b s - r s))
      ((2 + 5 * t) / (4 * (1 + t) ^ 2) - (b t + r t) * (t * (b t - r t))) t := by
  convert! (hasDerivAt_id t).mul ((b_deriv ht).sub (r_deriv ht.ne')) using 1
  simp only [id_eq, Pi.sub_apply] 
  rw [b_eq ht.le]
  field_simp [ht.ne', show 1 + t ≠ 0 by positivity]
  <;> ring
lemma r_le_b {t : ℝ} (ht : 0 < t) : r t ≤ 1 - 1 / (2 * (1 + t)) := by
  have hp := linear_nonneg (continuous_id.mul (b_cont.sub r_cont)) (b_cont.add r_cont)
    (by simp) (fun s hs => barrier_deriv hs) (fun s hs => by positivity) ht.le
  change 0 ≤ t * (b t - r t) at hp
  have hd := nonneg_of_mul_nonneg_right hp ht
  rw [b_eq ht.le] at hd
  linarith


lemma J_deriv_pos {t : ℝ} (ht : t ≠ 0) : HasDerivAt J (I t - J t / t) t := by
  convert! J_deriv t using 1
  dsimp [J]
  field_simp
  <;> ring

lemma B_pos {t : ℝ} (ht : 0 < t) : 0 < 2 + t * r t - t / r t := by
  have hp := div_nonneg (H_nonneg ht) (r_pos ht).le
  have he : H t / r t = 2 + t * r t - t / r t - r t ^ 2 := by
    dsimp [H]
    field_simp [(r_pos ht).ne']
    <;> ring
  rw [he] at hp
  nlinarith [sq_pos_of_pos (r_pos ht)]

noncomputable def W (x n : ℝ) : ℝ := Real.log n + (n - 1) * Real.log (I (x / n)) + Real.log (J (x / n))
lemma W_deriv {x n : ℝ} (hx : 0 < x) (hn : 1 < n) :
    HasDerivAt (W x)
      (-Q (x / n) - (1 - 1 / n) * (2 + x / n * r (x / n) - (x / n) / r (x / n))) n := by
  have hn0 : 0 < n := by linarith
  have ht : 0 < x / n := div_pos hx hn0
  have harg : HasDerivAt (fun m : ℝ => x / m) (-x / n ^ 2) n := by
    convert! (hasDerivAt_const n x).div (hasDerivAt_id n) hn0.ne' using 1 <;> simp only [id_eq] <;> ring
  have hI := ((I_deriv (x / n)).comp n harg).log (I_pos (x / n)).ne'
  have hJ := ((J_deriv_pos ht.ne').comp n harg).log (J_pos ht).ne'
  have hlog : HasDerivAt Real.log (1 / n) n := by simpa using (hasDerivAt_id n).log hn0.ne'
  convert! (hlog.add (((hasDerivAt_id n).sub_const 1).mul hI)).add hJ using 1
  rw [Q_eq ht.ne']
  dsimp [r]
  field_simp [hn0.ne', hx.ne', (I_pos (x / n)).ne', (J_pos ht).ne']
  <;> ring
lemma W_strictAnti {x : ℝ} (hx : 0 < x) : StrictAntiOn (W x) (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro n hn
    exact (W_deriv hx hn).continuousAt.continuousWithinAt
  · intro n hn
    have hn1 : 1 < n := by simpa only [interior_Ioi, mem_Ioi] using hn
    have hn0 : 0 < n := by linarith
    rw [(W_deriv hx hn1).deriv]
    have hQ := Q_nonneg (div_pos hx hn0).le
    have hB := B_pos (div_pos hx hn0)
    have hfac : 0 < 1 - 1 / n := by rw [sub_pos, div_lt_one hn0]; exact hn1
    nlinarith [mul_pos hfac hB]

noncomputable def F (n x : ℝ) : ℝ := n * Real.exp (-x) * I (x / n) ^ (n - 1) * J (x / n)
lemma F_eq_exp {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    F n x = Real.exp (-x) * Real.exp (W x n) := by
  rw [F, W, Real.exp_add, Real.exp_add, Real.exp_log hn, Real.exp_log (J_pos (div_pos hx hn))]
  rw [Real.rpow_def_of_pos (I_pos _)]
  ring
lemma F_strict {x n m : ℝ} (hx : 0 < x) (hn : 1 < n) (hm : 1 < m) (hnm : n < m) : F m x < F n x := by
  rw [F_eq_exp hx (by linarith : 0 < m), F_eq_exp hx (by linarith : 0 < n)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (W_strictAnti hx hn hm hnm)) (Real.exp_pos _)

noncomputable def L (t : ℝ) : ℝ := Real.log (I t) - t + Real.log (1 + t) / 2
lemma L_cont : ContinuousOn L (Ici 0) := by
  unfold L
  apply ContinuousOn.add
  · exact (I_cont.log (fun t => (I_pos t).ne')).continuousOn.sub continuousOn_id
  · exact ((continuousOn_const.add continuousOn_id).log (fun t ht => by change 1 + t ≠ 0; linarith [mem_Ici.mp ht])).div_const 2
lemma L_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt L (r t - 1 + 1 / (2 * (1 + t))) t := by
  have h1 : 1 + t ≠ 0 := by positivity
  convert! (((I_deriv t).log (I_pos t).ne').sub (hasDerivAt_id t)).add
    ((((hasDerivAt_id t).const_add 1).log h1).div_const 2) using 1
  simp only [r, id_eq]
  field_simp [h1]
  <;> ring
lemma logI_bound {t : ℝ} (ht : 0 ≤ t) : Real.log (I t) ≤ t - Real.log (1 + t) / 2 := by
  have hm : AntitoneOn L (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) L_cont
    · intro s hs
      exact (L_deriv (by simpa only [interior_Ici, mem_Ioi] using hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 < s := by simpa only [interior_Ici, mem_Ioi] using hs
      rw [(L_deriv hs0).deriv]
      have hb := r_le_b hs0
      linarith
  have hp := hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have hL0 : L 0 = 0 := by simp [L, I_zero]
  rw [hL0] at hp
  dsimp [L] at hp
  linarith

lemma J_le_I {t : ℝ} (ht : 0 < t) : J t ≤ I t := by
  have hb := r_le_b ht
  have hr : r t ≤ 1 := le_trans hb (sub_le_self _ (by positivity))
  exact (div_le_one (I_pos t)).mp hr
lemma F_nonneg {n x : ℝ} (hn : 0 < n) (hx : 0 < x) : 0 ≤ F n x := by
  dsimp [F]
  exact mul_nonneg (mul_nonneg (mul_nonneg hn.le (Real.exp_pos _).le) (Real.rpow_pos_of_pos (I_pos _) _).le) (J_pos (div_pos hx hn)).le
lemma F_bound {n x : ℝ} (hn : 3 ≤ n) (hx : 0 < x) :
    F n x ≤ n * (1 + x / n) ^ (-n / 2) := by
  have hn0 : 0 < n := by linarith
  have ht : 0 < x / n := div_pos hx hn0
  have hpow : I (x / n) ^ (n - 1) * I (x / n) = I (x / n) ^ n := by
    simpa only [sub_add_cancel] using (Real.rpow_add_one (I_pos (x / n)).ne' (n - 1)).symm
  have h1 : Real.exp (-x) * I (x / n) ^ n ≤ (1 + x / n) ^ (-n / 2) := by
    rw [Real.rpow_def_of_pos (I_pos _), Real.rpow_def_of_pos (by positivity : 0 < 1 + x / n), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog := logI_bound ht.le
    have hscaled := mul_le_mul_of_nonneg_left hlog hn0.le
    have hxN : n * (x / n) = x := mul_div_cancel₀ x hn0.ne'
    nlinarith
  calc
    F n x ≤ n * (Real.exp (-x) * I (x / n) ^ n) := by
      calc
        F n x ≤ n * Real.exp (-x) * I (x / n) ^ (n - 1) * I (x / n) :=
          mul_le_mul_of_nonneg_left (J_le_I ht)
            (mul_nonneg (mul_nonneg hn0.le (Real.exp_pos _).le) (Real.rpow_pos_of_pos (I_pos _) _).le)
        _ = n * (Real.exp (-x) * I (x / n) ^ n) := by rw [← hpow]; ring
    _ ≤ n * (1 + x / n) ^ (-n / 2) := mul_le_mul_of_nonneg_left h1 hn0.le

lemma F_cont (n : ℝ) : Continuous (F n) := by
  unfold F
  apply Continuous.mul
  · exact (continuous_const.mul (Real.continuous_exp.comp continuous_id.neg)).mul
      ((I_cont.comp (continuous_id.div_const n)).rpow_const (fun x => Or.inl (I_pos _).ne'))
  · exact J_cont.comp (continuous_id.div_const n)
lemma F_integrable {n : ℝ} (hn : 3 ≤ n) : IntegrableOn (F n) (Ioi 0) := by
  have hn0 : 0 < n := by linarith
  have hbase : IntegrableOn (fun x : ℝ => (x + 1) ^ (-n / 2)) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by norm_num)
  have hcomp := (integrableOn_Ioi_comp_mul_right_iff (fun x : ℝ => (x + 1) ^ (-n / 2)) 0 (a := 1 / n) (by positivity)).mpr (by simpa using hbase)
  have hbound : IntegrableOn (fun x : ℝ => n * (1 + x / n) ^ (-n / 2)) (Ioi 0) := by
    change Integrable (fun x : ℝ => n * (1 + x / n) ^ (-n / 2)) (volume.restrict (Ioi 0))
    have hh : Integrable (fun x : ℝ => n * (x * (1 / n) + 1) ^ (-n / 2)) (volume.restrict (Ioi 0)) := hcomp.const_mul n
    convert! hh using 1
    funext x
    simp [div_eq_mul_inv, add_comm]
  apply hbound.mono' (F_cont n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (F_nonneg hn0 hx)]
  exact F_bound hn hx

lemma whole : StrictAntiOn (fun n : ℝ => ∫ x in Ioi 0, F n x) (Ici 3) := by
  intro n hn m hm hnm
  have hfn := F_integrable hn
  have hfm := F_integrable hm
  have hgap : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ F n x - F m x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (F_strict hx (by linarith [mem_Ici.mp hn]) (by linarith [mem_Ici.mp hm]) hnm).le
  have hsupport : Ioi (0 : ℝ) ⊆ Function.support (fun x => F n x - F m x) := by
    intro x hx
    exact sub_ne_zero.mpr (F_strict hx (by linarith [mem_Ici.mp hn]) (by linarith [mem_Ici.mp hm]) hnm).ne'
  have hp : 0 < ∫ x in Ioi 0, F n x - F m x := by
    apply (integral_pos_iff_support_of_nonneg_ae hgap (hfn.sub hfm)).mpr
    apply lt_of_lt_of_le (show (0 : ENNReal) < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) by simp)
    exact measure_mono hsupport
  rw [integral_sub hfn hfm] at hp
  linarith


end B239819

open OMA.S_mo_239819

theorem OMA.solution : type_of% @OMA.S_mo_239819.main := by
  have hi (t : ℝ) : besselI0 t = B239819.I t := by
    unfold besselI0 B239819.I B239819.a
    simp only [Nat.add_zero, pow_two]
  have hj (t : ℝ) : besselI1 t = B239819.J t := rfl
  have hp (n : ℝ) : psi n = ∫ x in Ioi 0, B239819.F n x := by
    unfold psi
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp only; rw [hi, hj]; unfold B239819.F; ring)
  intro n hn m hm hnm
  rw [hp n, hp m]
  exact B239819.whole hn hm hnm
