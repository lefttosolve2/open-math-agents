import OMAStatements.S_mo_403337
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OMA.P_mo_403337

open OMA.S_mo_403337 Filter Real

private lemma rpow_inv_gap {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (1 / c) + 1 ≤ ((m : ℝ) + 1) ^ (1 / c) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : 0 < 1 / c - 1 := by
    rw [sub_pos, one_lt_div hc0]; exact hc1
  have hsplit1 : ((m : ℝ) + 1) ^ (1 / c) = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (1 / c - 1) := by
    conv_lhs => rw [show (1 / c : ℝ) = 1 + (1 / c - 1) by ring]
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hsplit2 : (m : ℝ) ^ (1 / c) = (m : ℝ) * (m : ℝ) ^ (1 / c - 1) := by
    conv_lhs => rw [show (1 / c : ℝ) = 1 + (1 / c - 1) by ring]
    rw [Real.rpow_add hm_pos, Real.rpow_one]
  have hmono : (m : ℝ) ^ (1 / c - 1) ≤ ((m : ℝ) + 1) ^ (1 / c - 1) :=
    Real.rpow_le_rpow hm_pos.le (by linarith) hsub.le
  have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / c - 1) :=
    Real.one_le_rpow hm1 hsub.le
  rw [hsplit1, hsplit2]
  nlinarith

private lemma values_eq {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hx : 1 ≤ x) :
    (Finset.Icc 1 ⌊x⌋₊).image (fun n : ℕ => ⌊(n : ℝ) ^ c⌋₊) =
      Finset.Icc 1 ⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ := by
  have hflx_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast)
  ext m
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨n, ⟨hn1, hnx⟩, rfl⟩
    constructor
    · exact Nat.le_floor (by exact_mod_cast Real.one_le_rpow (by exact_mod_cast hn1) hc0.le)
    · apply Nat.floor_mono
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnx) hc0.le
  · rintro ⟨hm1, hmle⟩
    let n : ℕ := ⌈(m : ℝ) ^ (1 / c)⌉₊
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hflx_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
    have hinv_pos : 0 < 1 / c := one_div_pos.mpr hc0
    have hn1 : 1 ≤ n := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / c) := Real.one_le_rpow (by exact_mod_cast hm1) hinv_pos.le
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hle : (m : ℝ) ^ (1 / c) ≤ (n : ℝ) := Nat.le_ceil ((m : ℝ) ^ (1 / c))
        rw [h0, Nat.cast_zero] at hle
        linarith)
    have hnx : n ≤ ⌊x⌋₊ := by
      apply Nat.ceil_le.mpr
      have hmle' : (m : ℝ) ≤ (⌊x⌋₊ : ℝ) ^ c := (Nat.le_floor_iff (by positivity)).mp hmle
      calc (m : ℝ) ^ (1 / c) ≤ ((⌊x⌋₊ : ℝ) ^ c) ^ (1 / c) :=
            Real.rpow_le_rpow hm_pos.le hmle' hinv_pos.le
        _ = (⌊x⌋₊ : ℝ) ^ (c * (1 / c)) := (Real.rpow_mul hflx_pos.le c (1 / c)).symm
        _ = (⌊x⌋₊ : ℝ) := by rw [mul_one_div_cancel hc0.ne', Real.rpow_one]
    have hlow : (m : ℝ) ≤ (n : ℝ) ^ c := by
      calc (m : ℝ) = (m : ℝ) ^ ((1 / c) * c) := by rw [one_div_mul_cancel hc0.ne', Real.rpow_one]
        _ = ((m : ℝ) ^ (1 / c)) ^ c := Real.rpow_mul hm_pos.le (1 / c) c
        _ ≤ (n : ℝ) ^ c := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hc0.le
    have hhigh : (n : ℝ) ^ c < (m : ℝ) + 1 := by
      have hceil_lt : (n : ℝ) < (m : ℝ) ^ (1 / c) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hgap := rpow_inv_gap hc0 hc1 hm1
      have hn_lt : (n : ℝ) < ((m : ℝ) + 1) ^ (1 / c) := lt_of_lt_of_le hceil_lt hgap
      calc (n : ℝ) ^ c < (((m : ℝ) + 1) ^ (1 / c)) ^ c :=
            Real.rpow_lt_rpow (by positivity) hn_lt hc0
        _ = ((m : ℝ) + 1) ^ ((1 / c) * c) := (Real.rpow_mul (by linarith) (1 / c) c).symm
        _ = (m : ℝ) + 1 := by rw [one_div_mul_cancel hc0.ne', Real.rpow_one]
    refine ⟨n, ⟨hn1, hnx⟩, ?_⟩
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlow, hhigh⟩

private lemma primeCountFloorPowers_eq_primeCounting {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hx : 1 ≤ x) :
    primeCountFloorPowers c x = Nat.primeCounting ⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ := by
  unfold primeCountFloorPowers
  dsimp only
  rw [values_eq hc0 hc1 hx, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨Nat.lt_succ_of_le h2, hp⟩
  · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_le, Nat.le_of_lt_succ h1⟩, hp⟩

private lemma primeCountFloorPowers_le {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hx : 1 ≤ x) :
    (primeCountFloorPowers c x : ℝ) ≤ x ^ c := by
  rw [primeCountFloorPowers_eq_primeCounting hc0 hc1 hx]
  have h1 : Nat.primeCounting ⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ ≤ ⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    calc ((Finset.range (⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ + 1)).filter Nat.Prime).card
        ≤ (Finset.Icc 1 ⌊(⌊x⌋₊ : ℝ) ^ c⌋₊).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.2.one_le, Nat.le_of_lt_succ hp.1⟩
      _ = ⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ := by simp
  calc (Nat.primeCounting ⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ : ℝ)
      ≤ (⌊(⌊x⌋₊ : ℝ) ^ c⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ (⌊x⌋₊ : ℝ) ^ c := Nat.floor_le (by positivity)
    _ ≤ x ^ c := Real.rpow_le_rpow (by positivity) (Nat.floor_le (by linarith)) hc0.le

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (-1 / 2 : ℝ) + 1 < Real.exp (-1 / 2) := Real.add_one_lt_exp (by norm_num)
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) := by
    have : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by linarith
    exact mul_lt_mul_of_pos_right this hpos
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  linarith

private lemma log_add_two_le {y : ℝ} (hy : 100 ≤ y) : Real.log (y + 2) ≤ y / 10 + 3 := by
  have h1 : Real.log ((y + 2) / 10) ≤ (y + 2) / 10 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have h10 : Real.log 10 ≤ 3 := by
    have hlt : (10 : ℝ) < Real.exp 3 := by
      have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
        have := Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)
        linarith
      have h6 : Real.exp 3 = (Real.exp (1 / 2)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      have hpow : (3 / 2 : ℝ) ^ 6 < (Real.exp (1 / 2)) ^ 6 :=
        pow_lt_pow_left₀ hhalf (by norm_num) (by norm_num)
      linarith [show (10 : ℝ) < (3 / 2 : ℝ) ^ 6 by norm_num]
    exact le_of_lt ((Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt)
  linarith

end OMA.P_mo_403337

theorem OMA.solution : type_of% @OMA.S_mo_403337.main := by
  intro c hc0 hc1
  let e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  have he_gt1 : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  let K : ℝ := c * e * (1 / (2 * e)) ^ c / 4
  have hK_pos : 0 < K := by positivity
  have h_ev_y : ∀ᶠ x : ℝ in Filter.atTop,
      100 ≤ (x / (2 * e)) ^ c ∧ 2 * e ≤ x := by
    have htend : Filter.Tendsto (fun x : ℝ => (x / (2 * e)) ^ c) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hc0).comp (Filter.Tendsto.atTop_div_const (by positivity) Filter.tendsto_id)
    exact (htend.eventually_ge_atTop 100).and (Filter.eventually_ge_atTop (2 * e))
  have h_ev_log : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 2 < K * x ^ (1 - c) := by
    have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 - c) / 2 by linarith)
    have hbound := ho.bound (show (0 : ℝ) < Real.sqrt (K / 2) by positivity)
    filter_upwards [hbound, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hrpow_nn : 0 ≤ x ^ ((1 - c) / 2) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hx
    have hsq : (Real.log x) ^ 2 ≤ (Real.sqrt (K / 2) * x ^ ((1 - c) / 2)) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hrpow2 : (x ^ ((1 - c) / 2)) ^ (2 : ℕ) = x ^ (1 - c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    rw [hrpow2] at hsq
    have hxpow_pos : 0 < x ^ (1 - c) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h_ev_y.and h_ev_log)
  refine ⟨max X₀ 2, by linarith [le_max_right X₀ 2], fun x hx => ?_⟩
  have hxX₀ : X₀ ≤ x := le_trans (le_max_left X₀ 2) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right X₀ 2) hx
  obtain ⟨⟨hy100, hx2e⟩, hlogsq⟩ := hX₀ x hxX₀
  have hx1 : 1 ≤ x := by linarith
  have hxe1 : 1 ≤ x / e := by
    rw [one_le_div he_pos]; linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLHS : (OMA.S_mo_403337.primeCountFloorPowers c x : ℝ) ^ 2 ≤ x ^ (2 * c) := by
    have hle := OMA.P_mo_403337.primeCountFloorPowers_le hc0 hc1 hx1
    calc (OMA.S_mo_403337.primeCountFloorPowers c x : ℝ) ^ 2
        ≤ (x ^ c) ^ 2 := by gcongr
      _ = x ^ (2 * c) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring
  let y : ℝ := (⌊x / e⌋₊ : ℝ) ^ c
  have hfl_ge : x / (2 * e) ≤ (⌊x / e⌋₊ : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (x / e)
    have h1 : x / (2 * e) ≤ x / e - 1 := by
      have : 2 * e ≤ x := hx2e
      have : 1 ≤ x / (2 * e) := by rw [one_le_div (by positivity)]; exact this
      have hhalf : x / e - x / (2 * e) = x / (2 * e) := by field_simp [he_pos.ne']; ring
      linarith
    linarith
  have hy_ge : (x / (2 * e)) ^ c ≤ y :=
    Real.rpow_le_rpow (by positivity) hfl_ge hc0.le
  have hy_ge100 : 100 ≤ y := le_trans hy100 hy_ge
  have hy_le_x : y ≤ x := by
    have hfl_le : (⌊x / e⌋₊ : ℝ) ≤ x := by
      have h1 : (⌊x / e⌋₊ : ℝ) ≤ x / e := Nat.floor_le (by positivity)
      have h2 : x / e ≤ x := div_le_self (by linarith) he_gt1.le
      linarith
    calc y = (⌊x / e⌋₊ : ℝ) ^ c := rfl
      _ ≤ x ^ c := Real.rpow_le_rpow (by positivity) hfl_le hc0.le
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hc1.le
      _ = x := Real.rpow_one x
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy_le : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hy_le_x
  have hpi_ge : y / (4 * Real.log x) ≤ (OMA.S_mo_403337.primeCountFloorPowers c (x / e) : ℝ) := by
    rw [OMA.P_mo_403337.primeCountFloorPowers_eq_primeCounting hc0 hc1 hxe1]
    have hcheb := Chebyshev.pi_ge' (show (1 : ℝ) < y by linarith)
    have hlog2 := OMA.P_mo_403337.log_two_gt_half
    have hlogadd := OMA.P_mo_403337.log_add_two_le hy_ge100
    have hnum : y / 4 ≤ (y - 1) * Real.log 2 - Real.log (y + 2) := by nlinarith
    calc y / (4 * Real.log x)
        = (y / 4) / Real.log x := by ring
      _ ≤ (y / 4) / Real.log y := div_le_div_of_nonneg_left (by linarith) hlogy_pos hlogy_le
      _ ≤ ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y :=
            div_le_div_of_nonneg_right hnum hlogy_pos.le
      _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := hcheb
  have hRHS : K * x ^ (1 + c) / (Real.log x) ^ 2 ≤
      c * (e * x / Real.log x) * (OMA.S_mo_403337.primeCountFloorPowers c (x / e) : ℝ) := by
    have hy_split : (x / (2 * e)) ^ c = (1 / (2 * e)) ^ c * x ^ c := by
      rw [show x / (2 * e) = (1 / (2 * e)) * x by ring, Real.mul_rpow (by positivity) (by linarith)]
    have hmul_pow : x * x ^ c = x ^ (1 + c) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    calc K * x ^ (1 + c) / (Real.log x) ^ 2
        = c * (e * x / Real.log x) * ((1 / (2 * e)) ^ c * x ^ c / (4 * Real.log x)) := by
            dsimp [K]; rw [← hmul_pow]; field_simp [hlogx_pos.ne']
      _ = c * (e * x / Real.log x) * ((x / (2 * e)) ^ c / (4 * Real.log x)) := by rw [← hy_split]
      _ ≤ c * (e * x / Real.log x) * (y / (4 * Real.log x)) := by
            gcongr
      _ ≤ c * (e * x / Real.log x) * (OMA.S_mo_403337.primeCountFloorPowers c (x / e) : ℝ) := by
            gcongr
  have hgap : x ^ (2 * c) < K * x ^ (1 + c) / (Real.log x) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hpow_mul : x ^ (2 * c) * x ^ (1 - c) = x ^ (1 + c) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hx2c_pos : 0 < x ^ (2 * c) := Real.rpow_pos_of_pos (by linarith) _
    calc x ^ (2 * c) * (Real.log x) ^ 2
        < x ^ (2 * c) * (K * x ^ (1 - c)) := mul_lt_mul_of_pos_left hlogsq hx2c_pos
      _ = K * (x ^ (2 * c) * x ^ (1 - c)) := by ring
      _ = K * x ^ (1 + c) := by rw [hpow_mul]
  exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hgap hRHS)
