import OMAStatements.S_mo_369865
import Mathlib

/-!
Put p(d) = d ^ (1/4) and w(d) = p(d)⁻¹ ^ 3 = p(d) / d. Since log (2x/d) ≥ log 2 > 1/2 and
log d ≤ 4c d ^ (1/(4c)), we get log (2x) ≤ (1 + 8c) d ^ (1/(4c)) log (2x/d), hence
log (2x) ^ c ≤ (1 + 8c) ^ c p(d) log (2x/d) ^ c, so each term is at most
B (1 + 8c) ^ c (x / log (2x) ^ c) |a_d| w(d). Summation by parts (an induction) with
S(n) ≤ A p(n) ^ 2 and the algebraic inequality u ^ 3 - v ^ 3 ≤ 3 u ^ 2 (u - v) gives
∑ |a_d| w(d) ≤ 3A. So K = 3 (1 + 8c) ^ c works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369865.main := by
  intro c hc
  refine ⟨3 * (1 + 8 * c) ^ c, mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
  intro A B a F hA hB hS hF x hx
  unfold OMA.S_mo_369865.convolution
  simp only [OMA.S_mo_369865.scale, Real.rpow_eq_pow] at hF ⊢
  have hp1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ (n : ℝ) ^ (1/4 : ℝ) := fun n hn =>
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hp2 : ∀ n : ℕ, ((n : ℝ) ^ (1/4 : ℝ)) ^ 2 = Real.sqrt n := by
    intro n
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hp4 : ∀ n : ℕ, ((n : ℝ) ^ (1/4 : ℝ)) ^ 4 = n := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ d ∈ Finset.Icc 1 N, ‖a d‖ * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3 ≤
        (∑ d ∈ Finset.Icc 1 N, ‖a d‖) * (((N : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3 +
          3 * A * (1 - ((N : ℝ) ^ (1/4 : ℝ))⁻¹) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hpn := hp1 n hn
      have hpm : (n : ℝ) ^ (1/4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (1/4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) (by norm_num)
      have hvu := inv_anti₀ (by linarith) hpm
      have hv0 : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ (1/4 : ℝ))⁻¹ := inv_nonneg.mpr (by linarith)
      have hSn := hS n
      rw [← hp2 n] at hSn
      have hpu : A * ((n : ℝ) ^ (1/4 : ℝ)) ^ 2 * (((n : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 2 = A := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow, mul_one]
      have hS0 : 0 ≤ ∑ d ∈ Finset.Icc 1 n, ‖a d‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hSu := mul_le_mul_of_nonneg_right hSn (sq_nonneg (((n : ℝ) ^ (1/4 : ℝ))⁻¹))
      set P := (n : ℝ) ^ (1/4 : ℝ)
      set v := (((n + 1 : ℕ) : ℝ) ^ (1/4 : ℝ))⁻¹
      set S := ∑ d ∈ Finset.Icc 1 n, ‖a d‖
      have h1 : 0 ≤ S * (P⁻¹ - v) * ((P⁻¹ - v) * (2 * P⁻¹ + v)) := by
        apply mul_nonneg (mul_nonneg hS0 (by linarith))
        apply mul_nonneg (by linarith)
        linarith
      have h2 : 0 ≤ (P⁻¹ - v) * (A - S * P⁻¹ ^ 2) := mul_nonneg (by linarith) (by linarith)
      nlinarith [ih, h1, h2]
  have hx0 : 0 < x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hsum : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖a d‖ * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3 ≤ 3 * A := by
    have h := habel _ hN1
    have hpN := hp1 _ hN1
    have hSN := hS ⌊x⌋₊
    rw [← hp2] at hSN
    have hSu := mul_le_mul_of_nonneg_right hSN
      (sq_nonneg (((⌊x⌋₊ : ℕ) : ℝ) ^ (1/4 : ℝ))⁻¹)
    set P := ((⌊x⌋₊ : ℕ) : ℝ) ^ (1/4 : ℝ)
    set S := ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖a d‖
    have hu0 : 0 < P⁻¹ := inv_pos.mpr (by linarith)
    have hu1 : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpN
    have hPu : A * P ^ 2 * P⁻¹ ^ 2 = A := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow, mul_one]
    have hSu2 : S * P⁻¹ ^ 2 ≤ A := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hSu2 hu0.le, mul_nonneg hA hu0.le]
  have hL : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hG : 0 < Real.log (2 * x) ^ c := Real.rpow_pos_of_pos hL c
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hc0 : 0 ≤ c := by linarith
  have hεc : 1 / (4 * c) * c = 1 / 4 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (ne_of_gt (by linarith)) (by norm_num)]
    ring
  have hterm : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖a d * F (x / d)‖ ≤
      B * (1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) *
        (‖a d‖ * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
    have hdx : (d : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hd.2
    have hxd : 1 ≤ x / d := (one_le_div hdpos).mpr hdx
    have hFd := hF (x / d) hxd
    have hL'2 : Real.log 2 ≤ Real.log (2 * (x / d)) := Real.log_le_log (by norm_num) (by linarith)
    have hL'0 : 0 < Real.log (2 * (x / d)) := by linarith
    have hsplit : Real.log (2 * x) = Real.log (2 * (x / d)) + Real.log d := by
      rw [← Real.log_mul (x := 2 * (x / d)) (y := d) (ne_of_gt (by linarith)) hdpos.ne', mul_assoc,
        div_mul_cancel₀ x hdpos.ne']
    have hε : 0 < 1 / (4 * c) := div_pos one_pos (by linarith)
    have hlogd := Real.log_le_rpow_div (Nat.cast_nonneg d) hε
    rw [div_div_eq_mul_div, div_one] at hlogd
    have he1 : 1 ≤ (d : ℝ) ^ (1 / (4 * c)) := Real.one_le_rpow hd1 hε.le
    have hlin : Real.log (2 * x) ≤
        (1 + 8 * c) * (d : ℝ) ^ (1 / (4 * c)) * Real.log (2 * (x / d)) := by
      rw [hsplit]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) hL'0.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log (2 * (x / d)) - 1)
          (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * c) (by linarith : (0 : ℝ) ≤ (d : ℝ) ^ (1 / (4 * c))))]
    have hpow : Real.log (2 * x) ^ c ≤
        (1 + 8 * c) ^ c * (d : ℝ) ^ (1/4 : ℝ) * Real.log (2 * (x / d)) ^ c := by
      calc Real.log (2 * x) ^ c
          ≤ ((1 + 8 * c) * (d : ℝ) ^ (1 / (4 * c)) * Real.log (2 * (x / d))) ^ c :=
            Real.rpow_le_rpow hL.le hlin hc0
        _ = (1 + 8 * c) ^ c * ((d : ℝ) ^ (1 / (4 * c))) ^ c * Real.log (2 * (x / d)) ^ c := by
            rw [Real.mul_rpow (mul_nonneg (by linarith) (by linarith)) hL'0.le,
              Real.mul_rpow (by linarith) (by linarith)]
        _ = (1 + 8 * c) ^ c * (d : ℝ) ^ (1/4 : ℝ) * Real.log (2 * (x / d)) ^ c := by
            rw [← Real.rpow_mul (Nat.cast_nonneg d), hεc]
    have hH : 0 < Real.log (2 * (x / d)) ^ c := Real.rpow_pos_of_pos hL'0 c
    have hP : 0 < (d : ℝ) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hdpos _
    have hPP : ((d : ℝ) ^ (1/4 : ℝ))⁻¹ * (d : ℝ) ^ (1/4 : ℝ) = 1 := inv_mul_cancel₀ hP.ne'
    have hd' : (d : ℝ)⁻¹ = (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 4 := by rw [inv_pow, hp4]
    have hcore : x / d / Real.log (2 * (x / d)) ^ c ≤
        (1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3 := by
      rw [div_le_iff₀ hH]
      calc x / d = x / d * 1 := (mul_one _).symm
        _ ≤ x / d * ((1 + 8 * c) ^ c * (d : ℝ) ^ (1/4 : ℝ) * Real.log (2 * (x / d)) ^ c /
              Real.log (2 * x) ^ c) :=
          mul_le_mul_of_nonneg_left ((one_le_div hG).mpr hpow) (div_nonneg hx0.le hdpos.le)
        _ = (1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3 *
              Real.log (2 * (x / d)) ^ c := by
          linear_combination (x * (1 + 8 * c) ^ c * Real.log (2 * (x / d)) ^ c /
              Real.log (2 * x) ^ c * (d : ℝ) ^ (1/4 : ℝ)) * hd' +
            (x * (1 + 8 * c) ^ c * Real.log (2 * (x / d)) ^ c / Real.log (2 * x) ^ c *
              (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3) * hPP
    rw [norm_mul]
    calc ‖a d‖ * ‖F (x / d)‖ ≤ ‖a d‖ * (B * (x / d / Real.log (2 * (x / d)) ^ c)) :=
          mul_le_mul_of_nonneg_left hFd (norm_nonneg _)
      _ ≤ ‖a d‖ * (B * ((1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) *
            (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore hB) (norm_nonneg _)
      _ = B * (1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) *
            (‖a d‖ * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3) := by ring
  calc ‖∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d * F (x / d)‖
      ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖a d * F (x / d)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, B * (1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) *
          (‖a d‖ * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3) := Finset.sum_le_sum hterm
    _ = B * (1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) *
          ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖a d‖ * (((d : ℝ) ^ (1/4 : ℝ))⁻¹) ^ 3 := by
        rw [Finset.mul_sum]
    _ ≤ B * (1 + 8 * c) ^ c * (x / Real.log (2 * x) ^ c) * (3 * A) :=
        mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (by linarith) _)) (div_nonneg hx0.le hG.le))
    _ = 3 * (1 + 8 * c) ^ c * A * B * (x / Real.log (2 * x) ^ c) := by ring
