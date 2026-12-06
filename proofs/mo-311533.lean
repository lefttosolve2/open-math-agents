import OMAStatements.S_mo_311533
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace OMA.P_mo_311533

open Real Filter Topology Set

private noncomputable def D (n : ℕ) : ℝ :=
  √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ))

private noncomputable def Q (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / D n

private noncomputable def r (n : ℕ) : ℝ :=
  log (Q n)

private lemma D_pos {n : ℕ} (hn : 1 ≤ n) : 0 < D n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold D
  positivity

private lemma Q_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Q n :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (D_pos hn)

private lemma D_eq_stirling_denom {n : ℕ} (hn : 1 ≤ n) :
    D n = √π * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ ((n : ℝ) + 1 / 2) = (n : ℝ) ^ n * √(n : ℝ) := by
    rw [rpow_add hn0, rpow_natCast, sqrt_eq_rpow]
  have hexp : exp (-(n : ℝ)) = (exp 1)⁻¹ ^ n := by
    rw [exp_neg, inv_pow]
    congr 1
    rw [← exp_nat_mul, mul_one]
  unfold D
  rw [hrpow, hexp, div_eq_mul_inv, mul_pow]
  have hsqrt : √(2 * π) * √(n : ℝ) = √π * √(2 * (n : ℝ)) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1
    ring
  calc √(2 * π) * ((n : ℝ) ^ n * √(n : ℝ)) * (exp 1)⁻¹ ^ n
      = (√(2 * π) * √(n : ℝ)) * ((n : ℝ) ^ n * (exp 1)⁻¹ ^ n) := by ring
    _ = √π * (√(2 * (n : ℝ)) * ((n : ℝ) ^ n * (exp 1)⁻¹ ^ n)) := by
        rw [hsqrt]; ring

private lemma Q_eq_stirling {n : ℕ} (hn : 1 ≤ n) :
    Q n = Stirling.stirlingSeq n / √π := by
  unfold Q Stirling.stirlingSeq
  rw [D_eq_stirling_denom hn]
  ring

private lemma tendsto_r_zero : Tendsto r atTop (𝓝 0) := by
  have hst : Tendsto (fun n => Stirling.stirlingSeq n / √π) atTop (𝓝 (√π / √π)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (√π)
  have hpi : √π / √π = 1 := div_self (sqrt_pos.mpr pi_pos).ne'
  rw [hpi] at hst
  have hQ : Tendsto Q atTop (𝓝 1) := by
    refine hst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Q_eq_stirling hn).symm
  have hlog : Tendsto (fun n => log (Q n)) atTop (𝓝 (log 1)) :=
    (continuousAt_log one_ne_zero).tendsto.comp hQ
  rwa [log_one] at hlog

private lemma r_sub_r_succ {n : ℕ} (hn : 1 ≤ n) :
    r n - r (n + 1) = ((n : ℝ) + 1 / 2) * log (((n : ℝ) + 1) / (n : ℝ)) - 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hQ0 : Q n ≠ 0 := (Q_pos hn).ne'
  have hQ1 : Q (n + 1) ≠ 0 := (Q_pos (by omega)).ne'
  have hr : r n - r (n + 1) = log (Q n / Q (n + 1)) := by
    unfold r
    rw [log_div hQ0 hQ1]
  have hfact : (n.factorial : ℝ) / ((n + 1).factorial : ℝ) = 1 / ((n : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hf, hn1.ne']
  have hpow : (↑(n + 1) : ℝ) ^ ((↑(n + 1) : ℝ) + 1 / 2) / (n : ℝ) ^ ((n : ℝ) + 1 / 2) =
      (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) + 1 / 2) * ((n : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_one]
    have hsplit : (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 := by ring
    rw [hsplit, rpow_add hn1, rpow_one, div_rpow hn1.le hn0.le]
    ring
  have hexp : exp (-((n + 1 : ℕ) : ℝ)) / exp (-(n : ℝ)) = exp (-1) := by
    rw [← exp_sub]
    congr 1
    push_cast
    ring
  have hratio : Q n / Q (n + 1) = (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) + 1 / 2) * exp (-1) := by
    have hsp : √(2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hDp : D n ≠ 0 := (D_pos hn).ne'
    have hD1 : D (n + 1) ≠ 0 := (D_pos (by omega)).ne'
    calc Q n / Q (n + 1)
        = ((n.factorial : ℝ) / ((n + 1).factorial : ℝ)) * (D (n + 1) / D n) := by
            unfold Q; field_simp [hDp, hD1]
      _ = (1 / ((n : ℝ) + 1)) *
            ((↑(n + 1) : ℝ) ^ ((↑(n + 1) : ℝ) + 1 / 2) / (n : ℝ) ^ ((n : ℝ) + 1 / 2) *
              (exp (-((n + 1 : ℕ) : ℝ)) / exp (-(n : ℝ)))) := by
            rw [hfact]; unfold D; field_simp [hsp]
      _ = (1 / ((n : ℝ) + 1)) *
            ((((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) + 1 / 2) * ((n : ℝ) + 1) * exp (-1)) := by
            rw [hpow, hexp]
      _ = (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) + 1 / 2) * exp (-1) := by
            field_simp [hn1.ne']
  rw [hr, hratio]
  have hpos1 : (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) + 1 / 2) ≠ 0 :=
    (rpow_pos_of_pos (div_pos hn1 hn0) _).ne'
  rw [log_mul hpos1 (exp_pos (-1)).ne', log_rpow (div_pos hn1 hn0), log_exp]
  ring

private lemma hasDerivAt_log_ratio {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun x => log (1 + x) - log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => log (1 + x)) ((1 + t)⁻¹ * 1) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    rw [zero_add] at ha
    exact (hasDerivAt_log h1p).comp t ha
  have h2 : HasDerivAt (fun x : ℝ => log (1 - x)) ((1 - t)⁻¹ * (-1)) t := by
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    rw [zero_sub] at hb
    exact (hasDerivAt_log h1m).comp t hb
  have hd : HasDerivAt (fun x => log (1 + x) - log (1 - x))
      ((1 + t)⁻¹ * 1 - (1 - t)⁻¹ * (-1)) t := h1.sub h2
  have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
  rwa [show ((1 + t)⁻¹ * 1 - (1 - t)⁻¹ * (-1) : ℝ) = 2 / (1 - t ^ 2) by
    field_simp [h1p, h1m, hsq]; ring] at hd

private noncomputable def hUp (t : ℝ) : ℝ :=
  2 * t + (2 * t ^ 3) / (3 * (1 - t ^ 2)) - (log (1 + t) - log (1 - t))

private lemma hUp_hasDerivAt {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt hUp ((4 / 3) * t ^ 4 / (1 - t ^ 2) ^ 2) t := by
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hden : 3 * (1 - t ^ 2) ≠ 0 := by nlinarith
  have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    have h : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) t := (hasDerivAt_id t).const_mul (2 : ℝ)
    rwa [mul_one] at h
  have hb : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * t ^ 2) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 3) (((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1) t :=
      (hasDerivAt_id t).pow 3
    have h : HasDerivAt (fun x : ℝ => 2 * x ^ 3)
        (2 * (((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1)) t := hp.const_mul (2 : ℝ)
    rwa [show 2 * (((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1) = 6 * t ^ 2 by norm_num; ring] at h
  have hc : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (-6 * t) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) t :=
      (hasDerivAt_id t).pow 2
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2)
        (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) t := (hasDerivAt_const t (1 : ℝ)).sub hp
    have h2 : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2))
        (3 * (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1)) t := h1.const_mul (3 : ℝ)
    rwa [show 3 * (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) = -6 * t by norm_num; ring] at h2
  have hq := hb.div hc hden
  have hlog := hasDerivAt_log_ratio ht0 ht1
  have htot := (ha.add hq).sub hlog
  have hval : 2 + (6 * t ^ 2 * (3 * (1 - t ^ 2)) - 2 * t ^ 3 * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2 -
      2 / (1 - t ^ 2) = (4 / 3) * t ^ 4 / (1 - t ^ 2) ^ 2 := by
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [hsq]
    ring
  rw [hval] at htot
  exact htot

private lemma hUp_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    log ((1 + u) / (1 - u)) < 2 * u + (2 * u ^ 3) / (3 * (1 - u ^ 2)) := by
  have hcont : ContinuousOn hUp (Ico 0 1) := by
    intro x hx
    exact (hUp_hasDerivAt (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Ico (0 : ℝ) 1), 0 < deriv hUp x := by
    intro x hx
    rw [interior_Ico] at hx
    rw [(hUp_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
    have hx0 : 0 < x := hx.1
    have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity
  have hmono : StrictMonoOn hUp (Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont hderiv
  have hlt := hmono (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Ico 0 1) ⟨hu0.le, hu1⟩ hu0
  have h0 : hUp 0 = 0 := by simp [hUp]
  rw [h0] at hlt
  have hlog : log ((1 + u) / (1 - u)) = log (1 + u) - log (1 - u) :=
    log_div (by linarith) (by linarith)
  rw [hlog]
  unfold hUp at hlt
  linarith

private noncomputable def hLo (t : ℝ) : ℝ :=
  (log (1 + t) - log (1 - t)) - (2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / 5)

private lemma hLo_hasDerivAt {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt hLo (2 * t ^ 6 / (1 - t ^ 2)) t := by
  have hlog := hasDerivAt_log_ratio ht0 ht1
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    have h : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) t := (hasDerivAt_id t).const_mul (2 : ℝ)
    rwa [mul_one] at h
  have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / 3) (2 * t ^ 2) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 3) (((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1) t :=
      (hasDerivAt_id t).pow 3
    have h : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / 3)
        (2 * (((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1) / 3) t := (hp.const_mul (2 : ℝ)).div_const (3 : ℝ)
    rwa [show 2 * (((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1) / 3 = 2 * t ^ 2 by norm_num; ring] at h
  have h5 : HasDerivAt (fun x : ℝ => 2 * x ^ 5 / 5) (2 * t ^ 4) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 5) (((5 : ℕ) : ℝ) * t ^ (5 - 1) * 1) t :=
      (hasDerivAt_id t).pow 5
    have h : HasDerivAt (fun x : ℝ => 2 * x ^ 5 / 5)
        (2 * (((5 : ℕ) : ℝ) * t ^ (5 - 1) * 1) / 5) t := (hp.const_mul (2 : ℝ)).div_const (5 : ℝ)
    rwa [show 2 * (((5 : ℕ) : ℝ) * t ^ (5 - 1) * 1) / 5 = 2 * t ^ 4 by norm_num; ring] at h
  have htot := hlog.sub ((h1.add h3).add h5)
  have hval : 2 / (1 - t ^ 2) - (2 + 2 * t ^ 2 + 2 * t ^ 4) = 2 * t ^ 6 / (1 - t ^ 2) := by
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [hsq]
    ring
  rw [hval] at htot
  exact htot

private lemma hLo_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u + 2 * u ^ 3 / 3 + 2 * u ^ 5 / 5 < log ((1 + u) / (1 - u)) := by
  have hcont : ContinuousOn hLo (Ico 0 1) := by
    intro x hx
    exact (hLo_hasDerivAt (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Ico (0 : ℝ) 1), 0 < deriv hLo x := by
    intro x hx
    rw [interior_Ico] at hx
    rw [(hLo_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
    have hx0 : 0 < x := hx.1
    have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity
  have hmono : StrictMonoOn hLo (Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont hderiv
  have hlt := hmono (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Ico 0 1) ⟨hu0.le, hu1⟩ hu0
  have h0 : hLo 0 = 0 := by simp [hLo]
  rw [h0] at hlt
  have hlog : log ((1 + u) / (1 - u)) = log (1 + u) - log (1 - u) :=
    log_div (by linarith) (by linarith)
  rw [hlog]
  unfold hLo at hlt
  linarith

private lemma r_diff_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) < r n - r (n + 1) ∧
      r n - r (n + 1) < 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
  set k : ℝ := 2 * (n : ℝ) + 1
  have hk3 : 3 ≤ k := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hk0 : 0 < k := by linarith
  set u : ℝ := 1 / k
  have hu0 : 0 < u := div_pos one_pos hk0
  have hu1 : u < 1 := by
    rw [div_lt_one hk0]
    linarith
  have h1mu : 1 - u ≠ 0 := by linarith
  have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hratio_arg : ((n : ℝ) + 1) / (n : ℝ) = (1 + u) / (1 - u) := by
    dsimp [u, k]
    field_simp [hk0.ne', hn0]
    ring
  have hhalf : (n : ℝ) + 1 / 2 = 1 / (2 * u) := by
    dsimp [u, k]
    field_simp [hk0.ne']
  have hdiff : r n - r (n + 1) = (1 / (2 * u)) * log ((1 + u) / (1 - u)) - 1 := by
    rw [r_sub_r_succ hn, hratio_arg, hhalf]
  have hup_raw := hUp_pos hu0 hu1
  have hlo_raw := hLo_pos hu0 hu1
  have hup_u : (1 / (2 * u)) * log ((1 + u) / (1 - u)) - 1 < u ^ 2 / (3 * (1 - u ^ 2)) := by
    have hmul := mul_lt_mul_of_pos_left hup_raw (by positivity : 0 < 1 / (2 * u))
    have hsimp : (1 / (2 * u)) * (2 * u + (2 * u ^ 3) / (3 * (1 - u ^ 2))) =
        1 + u ^ 2 / (3 * (1 - u ^ 2)) := by
      field_simp [hu0.ne', h1mu2]
    linarith
  have hlo_u : u ^ 2 / 3 + u ^ 4 / 5 < (1 / (2 * u)) * log ((1 + u) / (1 - u)) - 1 := by
    have hmul := mul_lt_mul_of_pos_left hlo_raw (by positivity : 0 < 1 / (2 * u))
    have hsimp : (1 / (2 * u)) * (2 * u + 2 * u ^ 3 / 3 + 2 * u ^ 5 / 5) =
        1 + u ^ 2 / 3 + u ^ 4 / 5 := by
      field_simp [hu0.ne']
    linarith
  have hup_id : u ^ 2 / (3 * (1 - u ^ 2)) =
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
    push_cast
    have h1mu2' : 1 - u ^ 2 = (4 * (n : ℝ) * ((n : ℝ) + 1)) / k ^ 2 := by
      dsimp [u, k]; field_simp [hk0.ne']; ring
    rw [h1mu2']
    dsimp [u]
    have hnn1 : 4 * (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    have h12n : 12 * (n : ℝ) ≠ 0 := by positivity
    have h12n1 : 12 * ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk0.ne', hnn1, h12n, h12n1]
    ring
  have hlo_lt : 1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) <
      u ^ 2 / 3 + u ^ 4 / 5 := by
    push_cast
    have ha : 0 < 12 * (n : ℝ) + 1 := by linarith
    have hb : 0 < 12 * ((n : ℝ) + 1) + 1 := by linarith
    have hLHS : 1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n : ℝ) + 1) + 1) =
        12 / ((6 * k - 5) * (6 * k + 7)) := by
      have h6a : 6 * k - 5 = 12 * (n : ℝ) + 1 := by dsimp [k]; ring
      have h6b : 6 * k + 7 = 12 * ((n : ℝ) + 1) + 1 := by dsimp [k]; ring
      rw [← h6a, ← h6b]
      have ha' : 6 * k - 5 ≠ 0 := by linarith
      have hb' : 6 * k + 7 ≠ 0 := by linarith
      field_simp [ha', hb']
      ring
    have hRHS : u ^ 2 / 3 + u ^ 4 / 5 = (5 * k ^ 2 + 3) / (15 * k ^ 4) := by
      dsimp [u]
      field_simp [hk0.ne']
      ring
    rw [hLHS, hRHS, div_lt_div_iff₀ (by nlinarith) (by positivity)]
    have hpoly : 0 < k ^ 2 * (60 * (k - 3) + 113) + 36 * (k - 3) + 3 := by
      have hk_sub : 0 ≤ k - 3 := sub_nonneg.mpr hk3
      nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · rw [hdiff]; linarith
  · rw [hdiff, ← hup_id]; exact hup_u

private lemma r_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) < r n ∧ r n < 1 / (12 * (n : ℝ)) := by
  let A : ℕ → ℝ := fun m => r m - 1 / (12 * (m : ℝ))
  let B : ℕ → ℝ := fun m => r m - 1 / (12 * (m : ℝ) + 1)
  have hA_step : ∀ m : ℕ, 1 ≤ m → A m < A (m + 1) := by
    intro m hm
    dsimp [A]
    linarith [(r_diff_bounds hm).2]
  have hB_step : ∀ m : ℕ, 1 ≤ m → B (m + 1) < B m := by
    intro m hm
    dsimp [B]
    linarith [(r_diff_bounds hm).1]
  have hA_mono : ∀ k : ℕ, A (n + 1) ≤ A (k + (n + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) + (n + 1) = (k + (n + 1)) + 1 by omega]
      exact ih.trans (hA_step (k + (n + 1)) (by omega)).le
  have hB_anti : ∀ k : ℕ, B (k + (n + 1)) ≤ B (n + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) + (n + 1) = (k + (n + 1)) + 1 by omega]
      exact (hB_step (k + (n + 1)) (by omega)).le.trans ih
  have hinvA : Tendsto (fun m : ℕ => 1 / (12 * (m : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity : (0 : ℝ) < 12))
    simpa [div_eq_mul_inv] using h
  have hinvB : Tendsto (fun m : ℕ => 1 / (12 * (m : ℝ) + 1)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m : ℕ => 12 * (m : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity : (0 : ℝ) < 12)).atTop_add
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hmul
  have hA_lim : Tendsto (fun k : ℕ => A (k + (n + 1))) atTop (𝓝 0) := by
    have h : Tendsto A atTop (𝓝 (0 - 0)) := tendsto_r_zero.sub hinvA
    rw [sub_zero] at h
    exact h.comp (tendsto_add_atTop_nat (n + 1))
  have hB_lim : Tendsto (fun k : ℕ => B (k + (n + 1))) atTop (𝓝 0) := by
    have h : Tendsto B atTop (𝓝 (0 - 0)) := tendsto_r_zero.sub hinvB
    rw [sub_zero] at h
    exact h.comp (tendsto_add_atTop_nat (n + 1))
  have hA_le0 : A (n + 1) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hA_lim (Eventually.of_forall hA_mono)
  have hB_ge0 : 0 ≤ B (n + 1) :=
    le_of_tendsto_of_tendsto hB_lim tendsto_const_nhds (Eventually.of_forall hB_anti)
  have hA_lt0 : A n < 0 := (hA_step n hn).trans_le hA_le0
  have hB_gt0 : 0 < B n := hB_ge0.trans_lt (hB_step n hn)
  dsimp [A, B] at hA_lt0 hB_gt0
  exact ⟨by linarith, by linarith⟩

end OMA.P_mo_311533

open OMA.S_mo_311533 OMA.P_mo_311533 Real in
theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨hlo, hup⟩ := r_bounds hn
  have hD : 0 < D n := D_pos hn
  have hQ : 0 < Q n := Q_pos hn
  have hexp_r : exp (r n) = Q n := exp_log hQ
  have h1 : exp (1 / (12 * (n : ℝ) + 1)) < Q n := by
    rw [← hexp_r]
    exact exp_lt_exp.mpr hlo
  have h2 : Q n < exp (1 / (12 * (n : ℝ))) := by
    rw [← hexp_r]
    exact exp_lt_exp.mpr hup
  have hmul1 : D n * exp (1 / (12 * (n : ℝ) + 1)) < D n * Q n :=
    mul_lt_mul_of_pos_left h1 hD
  have hmul2 : D n * Q n < D n * exp (1 / (12 * (n : ℝ))) :=
    mul_lt_mul_of_pos_left h2 hD
  have hDQ : D n * Q n = (n.factorial : ℝ) := by
    unfold Q
    field_simp [hD.ne']
  rw [hDQ] at hmul1 hmul2
  refine ⟨?_, ?_⟩
  · calc √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + 1 / (12 * (n : ℝ) + 1))
        = (√(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2)) *
            (exp (-(n : ℝ)) * exp (1 / (12 * (n : ℝ) + 1))) := by rw [exp_add]
      _ = D n * exp (1 / (12 * (n : ℝ) + 1)) := by unfold D; ring
      _ < (n.factorial : ℝ) := hmul1
  · calc (n.factorial : ℝ) < D n * exp (1 / (12 * (n : ℝ))) := hmul2
      _ = (√(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2)) *
            (exp (-(n : ℝ)) * exp (1 / (12 * (n : ℝ)))) := by unfold D; ring
      _ = √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + 1 / (12 * (n : ℝ))) := by
          rw [← exp_add]
