import OMAStatements.S_oeis_a357539
import Mathlib

-- Problem: A357539
-- Upstream: formal-conjectures statements/oeis-a357539.lean (declaration OMA.S_oeis_a357539.main)
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof.  `[x^n] (x e^x)^m = m^(n-m)/(n-m)!`, so `a(n)/n! = ∑_k f(n, T_k)` with
`f(n,m) = m^(n-m)/(n-m)!` and `T_k = k(k+1)/2`.  Let `w e^w = 1` (so `log w = -w`, `1/w = e^w`).
* Upper bound: `m^j/j! ≤ (m/j)^j e^j ≤ e^{w(m+j)}`, from `log u ≤ w u + w - 1`
  (i.e. `log (w u) ≤ w u - 1`).  Hence `a(n)/n! ≤ (n+1) e^{wn}`.
* Lower bound: `log j! ≤ (j+1) log (j+1) - j`; choose the first triangular number
  `m = T_k ≥ n/(1+w)` (so `m = n/(1+w) + O(√n)`); then
  `(1/n) log f(n,m) → (1-α)(1 + log(α/(1-α))) = w` with `α = 1/(1+w)`.
* Squeeze: `(a(n)/n!)^(1/n) → e^w = 1/w`.
-/

namespace OMA.A357539Proof

open Filter Topology

lemma coeff_formula (n m : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X * PowerSeries.exp ℚ) ^ m) =
      if m ≤ n then (m:ℚ)^(n-m) / ((n-m).factorial : ℚ) else 0 := by
  rw [mul_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv]
  · rfl

noncomputable def f (n m : ℕ) : ℝ := if m ≤ n then (m:ℝ)^(n-m) / ((n-m).factorial : ℝ) else 0

lemma f_nonneg (n m : ℕ) : 0 ≤ f n m := by
  unfold f; split_ifs <;> positivity

lemma b_eq (n : ℕ) : ((OMA.S_oeis_a357539.a n : ℚ) : ℝ) / (n.factorial : ℝ) =
    ∑ k ∈ Finset.range (n+1), f n (k*(k+1)/2) := by
  unfold OMA.S_oeis_a357539.a
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [mul_div_cancel_left₀ _ hf]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [coeff_formula]
  unfold f
  split_ifs <;> push_cast <;> rfl

lemma f_le {w : ℝ} (hw : 0 < w) (hlog : Real.log w = -w) (n m : ℕ) :
    f n m ≤ Real.exp (w * n) := by
  unfold f
  split_ifs with h
  swap
  · exact (Real.exp_pos _).le
  have hn : (n:ℝ) = m + ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub h]; ring
  set j := n - m with hj
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · rw [hj0]; simp
    positivity
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · rw [hm0]; simp [zero_pow hj0.ne']; positivity
  have hjr : (0:ℝ) < j := by exact_mod_cast hj0
  have hmr : (0:ℝ) < m := by exact_mod_cast hm0
  set u : ℝ := (m:ℝ) / j with hu_def
  have hu0 : 0 < u := by positivity
  have hu : u ≤ Real.exp (w*u + w - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < w*u by positivity)
    rw [Real.log_mul hw.ne' hu0.ne', hlog] at this
    calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h1 : (j:ℝ)^j / (j.factorial : ℝ) ≤ Real.exp j := Real.pow_div_factorial_le_exp (j:ℝ) hjr.le j
  have h2 : u^j ≤ Real.exp (w*u+w-1)^j := pow_le_pow_left₀ hu0.le hu j
  rw [← Real.exp_nat_mul] at h2
  have key : (m:ℝ)^j / (j.factorial : ℝ) = u^j * ((j:ℝ)^j / (j.factorial : ℝ)) := by
    rw [hu_def, div_pow]; field_simp
  calc (m:ℝ)^j / (j.factorial : ℝ) = u^j * ((j:ℝ)^j / (j.factorial : ℝ)) := key
    _ ≤ Real.exp (j*(w*u+w-1)) * Real.exp j :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = Real.exp (w*n) := by
        rw [← Real.exp_add]; congr 1; rw [hn, hu_def]; field_simp; ring

lemma log_fact_le (j : ℕ) : Real.log (j.factorial : ℝ) ≤ ((j:ℝ)+1) * Real.log ((j:ℝ)+1) - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ]
    push_cast
    have hj1 : (0:ℝ) < (j:ℝ) + 1 := by positivity
    have hj2 : (0:ℝ) < (j:ℝ) + 1 + 1 := by positivity
    rw [Real.log_mul hj1.ne' (by positivity)]
    have hl := Real.log_le_sub_one_of_pos (show 0 < ((j:ℝ)+1)/((j:ℝ)+1+1) by positivity)
    rw [Real.log_div hj1.ne' hj2.ne'] at hl
    have hfrac : ((j:ℝ)+1)/((j:ℝ)+1+1) - 1 = -1/((j:ℝ)+1+1) := by field_simp; ring
    rw [hfrac] at hl
    have h3 : ((j:ℝ)+1+1) * (Real.log ((j:ℝ)+1) - Real.log ((j:ℝ)+1+1)) ≤ -1 := by
      have := mul_le_mul_of_nonneg_left hl hj2.le
      rwa [mul_div_assoc', mul_neg_one, neg_div, div_self hj2.ne'] at this
    nlinarith

lemma f_ge (n m : ℕ) (h1 : 1 ≤ m) (h : m ≤ n) :
    Real.exp (((n-m:ℕ):ℝ) + ((n-m:ℕ):ℝ) * Real.log m - (((n-m:ℕ):ℝ)+1) * Real.log (((n-m:ℕ):ℝ)+1))
      ≤ f n m := by
  unfold f
  rw [if_pos h]
  set j := n - m
  have hmr : (0:ℝ) < m := by exact_mod_cast h1
  have hpos : 0 < (m:ℝ)^j / (j.factorial : ℝ) := by positivity
  rw [← Real.le_log_iff_exp_le hpos, Real.log_div (by positivity) (by positivity), Real.log_pow]
  have := log_fact_le j
  linarith

lemma exists_w : ∃ w : ℝ, 0 < w ∧ w * Real.exp w = 1 := by
  have hc : ContinuousOn (fun x : ℝ => x * Real.exp x) (Set.Icc 0 1) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have h1 : (1:ℝ) ∈ Set.Ioo ((fun x : ℝ => x * Real.exp x) 0) ((fun x : ℝ => x * Real.exp x) 1) := by
    simp only [zero_mul, one_mul, Set.mem_Ioo]
    exact ⟨one_pos, by have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith⟩
  obtain ⟨w, ⟨hw0, _⟩, hw⟩ := intermediate_value_Ioo zero_le_one hc h1
  exact ⟨w, hw0, hw⟩

def T (k : ℕ) : ℕ := k*(k+1)/2

lemma two_T (k : ℕ) : 2 * T k = k*(k+1) := by
  unfold T
  have hd : 2 ∣ k*(k+1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
  exact Nat.mul_div_cancel' hd

lemma T_succ (k : ℕ) : T (k+1) = T k + (k+1) := by
  have h1 := two_T (k+1)
  have h2 := two_T k
  ring_nf at h1 h2 ⊢
  nlinarith

lemma le_T (k : ℕ) : k ≤ T k := by
  induction k with
  | zero => simp [T]
  | succ k ih => rw [T_succ]; omega

lemma star {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    ∃ k, α*n ≤ (T k : ℝ) ∧ k ≤ n ∧ (T k : ℝ) ≤ α*n + k ∧ ((k:ℝ)-1)^2 ≤ 2*n + 1 := by
  classical
  have hex : ∃ k, α*n ≤ (T k : ℝ) := ⟨n, by
    have : (n:ℝ) ≤ T n := by exact_mod_cast le_T n
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (by
    have : (n:ℝ) ≤ T n := by exact_mod_cast le_T n
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]), ?_⟩
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp [T]; positivity
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ α*n ≤ (T k : ℝ) := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hk, T_succ]
    have h2 := two_T k
    have h2r : (2:ℝ) * T k = k*(k+1) := by exact_mod_cast h2
    push_cast
    constructor
    · linarith
    · nlinarith

theorem main_thm :
    ∃ w : ℝ, 0 < w ∧ w * Real.exp w = 1 ∧
      Filter.Tendsto
        (fun n : ℕ => (((OMA.S_oeis_a357539.a n : ℚ) : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds (1 / w)) := by
  obtain ⟨w, hw, hwe⟩ := exists_w
  refine ⟨w, hw, hwe, ?_⟩
  have hlog : Real.log w = -w := by
    have := congrArg Real.log hwe
    rw [Real.log_mul hw.ne' (Real.exp_pos w).ne', Real.log_exp, Real.log_one] at this
    linarith
  have hinv : 1 / w = Real.exp w := by
    field_simp; linarith [hwe]
  rw [hinv]
  set α : ℝ := 1 / (1 + w) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα, div_lt_one (by linarith)]; linarith
  have h1α : 1 - α = w / (1 + w) := by rw [hα]; field_simp; ring
  choose kk hkk using star hα0 hα1.le
  -- kk n ≤ 3 √n
  have hkk3 : ∀ n : ℕ, 1 ≤ n → (kk n : ℝ) ≤ 3 * Real.sqrt n := by
    intro n hn
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hs0 := Real.sqrt_nonneg (n:ℝ)
    have hs1 : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnr
    have h := (hkk n).2.2.2
    nlinarith
  have hr : Tendsto (fun n : ℕ => 3 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- eventual facts
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 3 / Real.sqrt n < 1 - α :=
    (eventually_ge_atTop 1).and (hr.eventually (gt_mem_nhds (by linarith)))
  have hkr : ∀ n : ℕ, 1 ≤ n → (kk n : ℝ) / n ≤ 3 / Real.sqrt n := by
    intro n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnr.le
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
    rw [div_le_div_iff₀ hnr hs0]
    have := hkk3 n hn
    nlinarith
  have hmn : ∀ n : ℕ, 1 ≤ n → 3 / Real.sqrt n < 1 - α → T (kk n) ≤ n ∧ 1 ≤ T (kk n) := by
    intro n hn hlt
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have h1 := hkr n hn
    have h2 : (kk n : ℝ) ≤ (1 - α) * n := by
      have := (div_le_iff₀ hnr).mp (h1.trans hlt.le); linarith
    have h3 := (hkk n).2.2.1
    have h4 := (hkk n).1
    constructor
    · have : (T (kk n) : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    · have : (0:ℝ) < T (kk n) := by nlinarith
      have : 0 < T (kk n) := by exact_mod_cast this
      omega
  -- x_n = m/n → α
  have hx : Tendsto (fun n : ℕ => (T (kk n) : ℝ) / n) atTop (𝓝 α) := by
    have hup : Tendsto (fun n : ℕ => α + 3 / Real.sqrt n) atTop (𝓝 α) := by
      simpa using (tendsto_const_nhds (x := α)).add hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (0:ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hnr]; exact (hkk n).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (0:ℝ) < n := by exact_mod_cast hn
      have := hkr n hn
      have h3 := (hkk n).2.2.1
      calc (T (kk n) : ℝ) / n ≤ (α * n + kk n) / n := by gcongr
        _ = α + (kk n : ℝ) / n := by field_simp
        _ ≤ α + 3 / Real.sqrt n := by linarith
  have hinvn : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  -- log(n+1)/n → 0
  have hlogn : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine (h.comp h2).congr (fun n => ?_)
    simp
  -- the limit function
  set H : ℕ → ℝ := fun n =>
    (1 - (T (kk n) : ℝ)/n) + (1 - (T (kk n) : ℝ)/n) *
      (Real.log ((T (kk n) : ℝ)/n) - Real.log (1 - (T (kk n) : ℝ)/n + 1/n)) -
      Real.log (((n - T (kk n) : ℕ) : ℝ) + 1) / n with hH
  have hHlim : Tendsto H atTop (𝓝 w) := by
    have hz : Tendsto (fun n : ℕ => 1 - (T (kk n) : ℝ)/n) atTop (𝓝 (1 - α)) :=
      tendsto_const_nhds.sub hx
    have hy : Tendsto (fun n : ℕ => 1 - (T (kk n) : ℝ)/n + 1/n) atTop (𝓝 (1 - α)) := by
      simpa using hz.add hinvn
    have hlx := hx.log hα0.ne'
    have hly := hy.log (by linarith)
    have hlast : Tendsto (fun n : ℕ => Real.log (((n - T (kk n) : ℕ) : ℝ) + 1) / n) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlogn ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        apply div_nonneg (Real.log_nonneg (by have := (Nat.cast_nonneg (n - T (kk n)) : (0:ℝ) ≤ _); linarith)) (Nat.cast_nonneg n)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        apply Real.log_le_log (by positivity)
        have : ((n - T (kk n) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n _
        linarith
    have hall := (hz.add (hz.mul (hlx.sub hly))).sub hlast
    have hval : (1 - α) + (1 - α) * (Real.log α - Real.log (1 - α)) - 0 = w := by
      have e1 : Real.log α - Real.log (1 - α) = w := by
        rw [← Real.log_div hα0.ne' (by linarith), h1α, hα]
        rw [show (1 / (1 + w)) / (w / (1 + w)) = 1 / w by field_simp]
        rw [one_div, Real.log_inv, hlog]; ring
      rw [e1, h1α]; field_simp; ring
    rw [hval] at hall
    exact hall
  -- G = H eventually and bounds
  have hlow : ∀ᶠ n : ℕ in atTop, Real.exp (H n) ≤
      (((OMA.S_oeis_a357539.a n : ℚ) : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) := by
    filter_upwards [hev] with n ⟨hn, hlt⟩
    obtain ⟨hmle, hm1⟩ := hmn n hn hlt
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    set m := T (kk n) with hm
    set j := n - m with hj
    have hjr : (j:ℝ) = n - m := by rw [hj, Nat.cast_sub hmle]
    have hmr : (0:ℝ) < m := by exact_mod_cast hm1
    have hj1 : (0:ℝ) < (j:ℝ) + 1 := by positivity
    -- n * H n = j + j log m - (j+1) log (j+1)
    have hnH : (n:ℝ) * H n = (j:ℝ) + (j:ℝ) * Real.log m - ((j:ℝ)+1) * Real.log ((j:ℝ)+1) := by
      have ex : (m:ℝ)/n = (m:ℝ)/n := rfl
      have ey : 1 - (m:ℝ)/n + 1/n = ((j:ℝ)+1)/n := by rw [hjr]; field_simp
      simp only [hH]
      rw [ey, Real.log_div hmr.ne' hnr.ne', Real.log_div hj1.ne' hnr.ne']
      rw [show 1 - (m:ℝ)/n = (j:ℝ)/n by rw [hjr]; field_simp]
      field_simp
      ring
    have hb : f n m ≤ ∑ k ∈ Finset.range (n+1), f n (k*(k+1)/2) :=
      Finset.single_le_sum (f := fun k => f n (k*(k+1)/2)) (fun k _ => f_nonneg _ _)
        (Finset.mem_range.mpr (by have := (hkk n).2.1; omega))
    have hfg := f_ge n m hm1 hmle
    rw [← hnH] at hfg
    rw [b_eq]
    have h1 : Real.exp (H n) = (Real.exp ((n:ℝ) * H n)) ^ (1 / (n:ℝ)) := by
      rw [← Real.exp_mul]; congr 1; field_simp
    rw [h1]
    exact Real.rpow_le_rpow (Real.exp_pos _).le (hfg.trans hb) (by positivity)
  have hupp : ∀ᶠ n : ℕ in atTop,
      (((OMA.S_oeis_a357539.a n : ℚ) : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) ≤
        ((n:ℝ)+1) ^ (1 / (n:ℝ)) * Real.exp w := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    rw [b_eq]
    have hs : ∑ k ∈ Finset.range (n+1), f n (k*(k+1)/2) ≤ ((n:ℝ)+1) * Real.exp (w * n) := by
      calc ∑ k ∈ Finset.range (n+1), f n (k*(k+1)/2)
          ≤ ∑ k ∈ Finset.range (n+1), Real.exp (w * n) :=
            Finset.sum_le_sum (fun k _ => f_le hw hlog _ _)
        _ = ((n:ℝ)+1) * Real.exp (w * n) := by simp
    calc (∑ k ∈ Finset.range (n+1), f n (k*(k+1)/2)) ^ (1 / (n:ℝ))
        ≤ (((n:ℝ)+1) * Real.exp (w * n)) ^ (1 / (n:ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg (fun k _ => f_nonneg _ _)) hs (by positivity)
      _ = ((n:ℝ)+1) ^ (1 / (n:ℝ)) * Real.exp w := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
          congr 2; field_simp
  have hroot : Tendsto (fun n : ℕ => ((n:ℝ)+1) ^ (1 / (n:ℝ))) atTop (𝓝 1) := by
    have h := tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one
    have h2 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine (h.comp h2).congr (fun n => ?_)
    simp
  have hU : Tendsto (fun n : ℕ => ((n:ℝ)+1) ^ (1 / (n:ℝ)) * Real.exp w) atTop (𝓝 (Real.exp w)) := by
    simpa using hroot.mul_const (Real.exp w)
  have hL : Tendsto (fun n => Real.exp (H n)) atTop (𝓝 (Real.exp w)) :=
    (Real.continuous_exp.tendsto w).comp hHlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU hlow hupp

end OMA.A357539Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357539.main :=
  OMA.A357539Proof.main_thm
