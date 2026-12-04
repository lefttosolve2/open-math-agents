import OMAStatements.S_mo_429976
import Mathlib

-- Credit: @Oceanswave

open Filter
open scoped Topology ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro H_main
  let a : ℝ → ℝ := fun t =>
    (Real.sqrt (3 + 4 * t) - 2 * Real.sqrt (3 + t)) / (4 * Real.sqrt (3 - 2 * t))
  let b : ℕ → ℝ := fun n => a ((n : ℝ)⁻¹)
  let D1 : ℝ → ℝ := fun t => Real.sqrt (3 + 4 * t) + Real.sqrt (3 - 2 * t) + 2 * Real.sqrt (3 + t)
  let D2 : ℝ → ℝ := fun t => Real.sqrt (9 + 6 * t - 8 * t ^ 2) + (3 + t)
  let H : ℝ → ℝ := fun t => 2 * Real.sqrt (3 - 2 * t) * D1 t * D2 t
  have ha_cd : ContDiffAt ℝ ω a 0 := by
    have h1 : ContDiffAt ℝ ω (fun t : ℝ => Real.sqrt (3 + 4 * t)) 0 :=
      ((contDiffAt_const (c := (3 : ℝ))).add
        ((contDiffAt_const (c := (4 : ℝ))).mul contDiffAt_id)).sqrt (by norm_num)
    have h2 : ContDiffAt ℝ ω (fun t : ℝ => Real.sqrt (3 + t)) 0 :=
      ((contDiffAt_const (c := (3 : ℝ))).add contDiffAt_id).sqrt (by norm_num)
    have h3 : ContDiffAt ℝ ω (fun t : ℝ => Real.sqrt (3 - 2 * t)) 0 :=
      ((contDiffAt_const (c := (3 : ℝ))).sub
        ((contDiffAt_const (c := (2 : ℝ))).mul contDiffAt_id)).sqrt (by norm_num)
    have hden0 : (4 : ℝ) * Real.sqrt (3 - 2 * 0) ≠ 0 := by
      rw [mul_zero, sub_zero]
      positivity
    exact (h1.sub ((contDiffAt_const (c := (2 : ℝ))).mul h2)).div
      ((contDiffAt_const (c := (4 : ℝ))).mul h3) hden0
  have ha : AnalyticAt ℝ a 0 := ha_cd.analyticAt
  have hH0 : H 0 = 144 := by
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [H, D1, D2]
    simp only [mul_zero, zero_pow two_ne_zero, add_zero, sub_zero, hs9]
    linear_combination 48 * hs3
  have hH_pos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < H t := by
    intro t ht0 ht1
    have h1 : 0 < Real.sqrt (3 + 4 * t) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < Real.sqrt (3 + t) := Real.sqrt_pos.mpr (by linarith)
    have h3 : 0 < Real.sqrt (3 - 2 * t) := Real.sqrt_pos.mpr (by linarith)
    have h4 : 0 ≤ Real.sqrt (9 + 6 * t - 8 * t ^ 2) := Real.sqrt_nonneg _
    dsimp only [H, D1, D2]
    have hd1 : 0 < Real.sqrt (3 + 4 * t) + Real.sqrt (3 - 2 * t) + 2 * Real.sqrt (3 + t) := by
      linarith
    have hd2 : 0 < Real.sqrt (9 + 6 * t - 8 * t ^ 2) + (3 + t) := by linarith
    positivity
  have ha_id : ∀ t : ℝ, 0 < t → t ≤ 1 → a t + 1 / 4 = -9 * t ^ 2 / H t := by
    intro t ht0 ht1
    have h34 : 0 ≤ 3 + 4 * t := by linarith
    have h31 : 0 ≤ 3 + t := by linarith
    have h32 : 0 < 3 - 2 * t := by linarith
    have h9 : 0 ≤ 9 + 6 * t - 8 * t ^ 2 := by nlinarith
    have hs1 : Real.sqrt (3 + 4 * t) ^ 2 = 3 + 4 * t := Real.sq_sqrt h34
    have hs2 : Real.sqrt (3 + t) ^ 2 = 3 + t := Real.sq_sqrt h31
    have hs3 : Real.sqrt (3 - 2 * t) ^ 2 = 3 - 2 * t := Real.sq_sqrt h32.le
    have hs4 : Real.sqrt (9 + 6 * t - 8 * t ^ 2) ^ 2 = 9 + 6 * t - 8 * t ^ 2 := Real.sq_sqrt h9
    have hmul : Real.sqrt (3 + 4 * t) * Real.sqrt (3 - 2 * t) =
        Real.sqrt (9 + 6 * t - 8 * t ^ 2) := by
      rw [← Real.sqrt_mul h34]
      congr 1
      ring
    have h3pos : 0 < Real.sqrt (3 - 2 * t) := Real.sqrt_pos.mpr h32
    have hHpos : 0 < H t := hH_pos t ht0 ht1
    dsimp only [a, H, D1, D2] at hHpos ⊢
    rw [div_add_div _ _ (by positivity) (by norm_num), div_eq_div_iff (by positivity) hHpos.ne']
    set s1 := Real.sqrt (3 + 4 * t)
    set s2 := Real.sqrt (3 + t)
    set s3 := Real.sqrt (3 - 2 * t)
    set s4 := Real.sqrt (9 + 6 * t - 8 * t ^ 2)
    have hstep1 : (s1 + s3 - 2 * s2) * (s1 + s3 + 2 * s2) = 2 * (s4 - (3 + t)) := by
      linear_combination hs1 + hs3 - 4 * hs2 + 2 * hmul
    have hstep2 : (s4 - (3 + t)) * (s4 + (3 + t)) = -9 * t ^ 2 := by
      linear_combination hs4
    calc
      ((s1 - 2 * s2) * 4 + 4 * s3 * 1) * (2 * s3 * (s1 + s3 + 2 * s2) * (s4 + (3 + t)))
          = 8 * s3 * ((s1 + s3 - 2 * s2) * (s1 + s3 + 2 * s2)) * (s4 + (3 + t)) := by ring
      _ = 16 * s3 * ((s4 - (3 + t)) * (s4 + (3 + t))) := by rw [hstep1]; ring
      _ = 16 * s3 * (-9 * t ^ 2) := by rw [hstep2]
      _ = -9 * t ^ 2 * (4 * s3 * 4) := by ring
  have hb_le : ∀ n : ℕ, b n ≤ -1 / 4 := by
    intro n
    cases n with
    | zero =>
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      dsimp only [b, a]
      simp only [Nat.cast_zero, inv_zero, mul_zero, add_zero, sub_zero]
      have : (Real.sqrt 3 - 2 * Real.sqrt 3) / (4 * Real.sqrt 3) = -1 / 4 := by
        field_simp; ring
      linarith
    | succ k =>
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have ht0 : 0 < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr hk
      have ht1 : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
      have hid := ha_id ((k + 1 : ℕ) : ℝ)⁻¹ ht0 ht1
      have hHp := hH_pos ((k + 1 : ℕ) : ℝ)⁻¹ ht0 ht1
      have hneg : -9 * (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 / H ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (((k + 1 : ℕ) : ℝ)⁻¹)]) hHp.le
      change a ((k + 1 : ℕ) : ℝ)⁻¹ ≤ -1 / 4
      linarith
  have hb_ne : ∀ n : ℕ, b n ≠ 0 := fun n => by linarith [hb_le n]
  have hH_diff : DifferentiableAt ℝ H 0 := by
    have hd1 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (3 + 4 * t)) 0 :=
      ((differentiableAt_const (3 : ℝ)).add
        ((differentiableAt_const (4 : ℝ)).mul differentiableAt_id)).sqrt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (3 + t)) 0 :=
      ((differentiableAt_const (3 : ℝ)).add differentiableAt_id).sqrt (by norm_num)
    have hd3 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (3 - 2 * t)) 0 :=
      ((differentiableAt_const (3 : ℝ)).sub
        ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id)).sqrt (by norm_num)
    have hd4 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (9 + 6 * t - 8 * t ^ 2)) 0 :=
      (((differentiableAt_const (9 : ℝ)).add
        ((differentiableAt_const (6 : ℝ)).mul differentiableAt_id)).sub
        ((differentiableAt_const (8 : ℝ)).mul (differentiableAt_pow 2))).sqrt (by norm_num)
    have hD1 : DifferentiableAt ℝ D1 0 :=
      (hd1.add hd3).add ((differentiableAt_const (2 : ℝ)).mul hd2)
    have hD2 : DifferentiableAt ℝ D2 0 :=
      hd4.add ((differentiableAt_const (3 : ℝ)).add differentiableAt_id)
    exact (((differentiableAt_const (2 : ℝ)).mul hd3).mul hD1).mul hD2
  have hc_ex : ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 3 * (b n + 1 / 4 + 1 / (16 * (n : ℝ) ^ 2))) atTop (𝓝 c) := by
    refine ⟨(1 : ℝ) / (16 * 144) * deriv H 0, ?_⟩
    have hinv_gt : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    have hH_tend : Tendsto (fun n : ℕ => H (n : ℝ)⁻¹) atTop (𝓝 144) := by
      rw [← hH0]
      exact hH_diff.continuousAt.tendsto.comp (hinv_gt.mono_right nhdsWithin_le_nhds)
    have hdenom : Tendsto (fun n : ℕ => (1 : ℝ) / (16 * H (n : ℝ)⁻¹)) atTop
        (𝓝 ((1 : ℝ) / (16 * 144))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hH_tend) (by norm_num)
    have hslope : Tendsto (fun n : ℕ => (n : ℝ) * (H (n : ℝ)⁻¹ - H 0)) atTop (𝓝 (deriv H 0)) := by
      have h0 := hH_diff.hasDerivAt.tendsto_slope_zero_right.comp hinv_gt
      simpa only [Function.comp_def, inv_inv, zero_add, smul_eq_mul] using h0
    refine (hdenom.mul hslope).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ht0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    have ht1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    have hid := ha_id (n : ℝ)⁻¹ ht0 ht1
    have hHp : H (n : ℝ)⁻¹ ≠ 0 := (hH_pos (n : ℝ)⁻¹ ht0 ht1).ne'
    change (1 : ℝ) / (16 * H (n : ℝ)⁻¹) * ((n : ℝ) * (H (n : ℝ)⁻¹ - H 0)) =
      (n : ℝ) ^ 3 * (a (n : ℝ)⁻¹ + 1 / 4 + 1 / (16 * (n : ℝ) ^ 2))
    rw [hid, hH0]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hHp, hn_ne]
    ring
  have hb_succ : ∀ n : ℕ, b (n + 1) =
      (Real.sqrt (3 * (n : ℝ) + 7) - 2 * Real.sqrt (3 * (n : ℝ) + 4)) /
        (4 * Real.sqrt (3 * (n : ℝ) + 1)) := by
    intro n
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have hm_eq : m = (n : ℝ) + 1 := by push_cast [m]; rfl
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h1 : 3 + 4 * m⁻¹ = (3 * (n : ℝ) + 7) / m := by
      rw [hm_eq]; field_simp; ring
    have h2 : 3 + m⁻¹ = (3 * (n : ℝ) + 4) / m := by
      rw [hm_eq]; field_simp; ring
    have h3 : 3 - 2 * m⁻¹ = (3 * (n : ℝ) + 1) / m := by
      rw [hm_eq]; field_simp; ring
    dsimp only [b, a]
    change (Real.sqrt (3 + 4 * m⁻¹) - 2 * Real.sqrt (3 + m⁻¹)) /
        (4 * Real.sqrt (3 - 2 * m⁻¹)) = _
    rw [h1, h2, h3, Real.sqrt_div (by positivity) m, Real.sqrt_div (by positivity) m,
      Real.sqrt_div (by positivity) m]
    have hs1 : Real.sqrt (3 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hq_pair : ∀ n : ℕ,
      (OMA.S_mo_429976.convergentPair b n).2 = (2 : ℝ)⁻¹ ^ n * Real.sqrt (3 * (n : ℝ) + 1) ∧
      (OMA.S_mo_429976.convergentPair b (n + 1)).2 =
        (2 : ℝ)⁻¹ ^ (n + 1) * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [OMA.S_mo_429976.convergentPair]
      · simp only [OMA.S_mo_429976.convergentPair, zero_add, pow_one, Nat.cast_one]
        have hs4 : Real.sqrt (3 * 1 + 1 : ℝ) = 2 := by
          rw [show (3 * 1 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hs4]
        norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [OMA.S_mo_429976.convergentPair]
      rw [ih.2, ih.1, hb_succ k]
      have hcast1 : (3 * ((k + 1 : ℕ) : ℝ) + 1) = 3 * (k : ℝ) + 4 := by push_cast; ring
      have hcast2 : (3 * ((k + 2 : ℕ) : ℝ) + 1) = 3 * (k : ℝ) + 7 := by push_cast; ring
      rw [hcast1, hcast2]
      have hp1 : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ := pow_succ _ _
      have hp2 : (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
        rw [pow_succ, pow_succ]
      rw [hp1, hp2]
      have hs1 : Real.sqrt (3 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
  have hq_eq : ∀ n : ℕ,
      (OMA.S_mo_429976.convergentPair b n).2 = (2 : ℝ)⁻¹ ^ n * Real.sqrt (3 * (n : ℝ) + 1) :=
    fun n => (hq_pair n).1
  have hq_pos : ∀ n : ℕ, 0 < (OMA.S_mo_429976.convergentPair b n).2 := by
    intro n
    rw [hq_eq n]
    positivity
  have hq_ne : ∀ n : ℕ, (OMA.S_mo_429976.convergentPair b n).2 ≠ 0 :=
    fun n => (hq_pos n).ne'
  obtain ⟨L, hL⟩ := H_main b hb_ne hq_ne ⟨a, ha, fun _ => rfl⟩ hc_ex
  let W : ℕ → ℝ := fun n =>
    (OMA.S_mo_429976.convergentPair b n).1 * (OMA.S_mo_429976.convergentPair b (n + 1)).2 -
    (OMA.S_mo_429976.convergentPair b (n + 1)).1 * (OMA.S_mo_429976.convergentPair b n).2
  have hW_ge : ∀ n : ℕ, (1 / 4 : ℝ) ^ (n + 1) ≤ W n := by
    intro n
    induction n with
    | zero =>
      dsimp only [W, OMA.S_mo_429976.convergentPair]
      linarith [hb_le 0]
    | succ k ih =>
      have hrec : W (k + 1) = (-b (k + 1)) * W k := by
        dsimp only [W, OMA.S_mo_429976.convergentPair]
        ring
      rw [hrec, pow_succ]
      have h1 : (1 / 4 : ℝ) ≤ -b (k + 1) := by linarith [hb_le (k + 1)]
      have h2 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
      nlinarith
  let r : ℕ → ℝ := fun n =>
    (OMA.S_mo_429976.convergentPair b n).1 / (OMA.S_mo_429976.convergentPair b n).2
  have hstep : ∀ n : ℕ, (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ r n - r (n + 1) := by
    intro n
    have hdiff : r n - r (n + 1) = W n /
        ((OMA.S_mo_429976.convergentPair b n).2 * (OMA.S_mo_429976.convergentPair b (n + 1)).2) := by
      dsimp only [r, W]
      have h1 := hq_ne n
      have h2 := hq_ne (n + 1)
      field_simp
    rw [hdiff]
    have hqprod : (OMA.S_mo_429976.convergentPair b n).2 *
        (OMA.S_mo_429976.convergentPair b (n + 1)).2 ≤
        8 * (1 / 4 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) := by
      rw [hq_eq n, hq_eq (n + 1)]
      have hcast : 3 * ((n + 1 : ℕ) : ℝ) + 1 = 3 * (n : ℝ) + 4 := by push_cast; ring
      rw [hcast]
      have hle_sqrt : Real.sqrt (3 * (n : ℝ) + 1) ≤ Real.sqrt (3 * (n : ℝ) + 4) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt (3 * (n : ℝ) + 4) * Real.sqrt (3 * (n : ℝ) + 4) = 3 * (n : ℝ) + 4 :=
        Real.mul_self_sqrt (by positivity)
      have hprod_sqrt : Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * (n : ℝ) + 4) ≤
          4 * ((n : ℝ) + 1) := by
        have hnonneg : 0 ≤ Real.sqrt (3 * (n : ℝ) + 4) := Real.sqrt_nonneg _
        nlinarith
      have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ (n + 1) = 2 * (1 / 4 : ℝ) ^ (n + 1) := by
        have h4 : (1 / 4 : ℝ) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by norm_num
        rw [h4, mul_pow, pow_succ]
        ring
      calc
        (2 : ℝ)⁻¹ ^ n * Real.sqrt (3 * (n : ℝ) + 1) *
            ((2 : ℝ)⁻¹ ^ (n + 1) * Real.sqrt (3 * (n : ℝ) + 4))
            = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ (n + 1)) *
                (Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * (n : ℝ) + 4)) := by ring
        _ = 2 * (1 / 4 : ℝ) ^ (n + 1) *
              (Real.sqrt (3 * (n : ℝ) + 1) * Real.sqrt (3 * (n : ℝ) + 4)) := by rw [hpow]
        _ ≤ 2 * (1 / 4 : ℝ) ^ (n + 1) * (4 * ((n : ℝ) + 1)) := by
              gcongr
        _ = 8 * (1 / 4 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) := by ring
    have hqprod_pos : 0 < (OMA.S_mo_429976.convergentPair b n).2 *
        (OMA.S_mo_429976.convergentPair b (n + 1)).2 := mul_pos (hq_pos n) (hq_pos (n + 1))
    rw [le_div_iff₀ hqprod_pos]
    have hW := hW_ge n
    have hkey : (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1)) * (8 * (1 / 4 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) =
        (1 / 4 : ℝ) ^ (n + 1) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    calc
      (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1)) *
          ((OMA.S_mo_429976.convergentPair b n).2 * (OMA.S_mo_429976.convergentPair b (n + 1)).2)
          ≤ (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1)) *
              (8 * (1 / 4 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) := by gcongr
      _ = (1 / 4 : ℝ) ^ (n + 1) := hkey
      _ ≤ W n := hW
  have htel : ∀ N : ℕ, (1 / 8 : ℝ) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤ 1 - r N := by
    intro N
    induction N with
    | zero =>
      simp [r, OMA.S_mo_429976.convergentPair]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep m]
  have ev1 : ∀ᶠ N in atTop, L - 1 < r N :=
    hL.eventually (Ioi_mem_nhds (by linarith))
  have ev2 : ∀ᶠ N in atTop, 8 * (2 - L) < ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (8 * (2 - L)))
  obtain ⟨N, h1, h2⟩ := (ev1.and ev2).exists
  linarith [htel N]
