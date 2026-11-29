import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Proof of H3: Moving Local Reference to Stopped Prime Product

This file proves `H3` of
`Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1`.

Given the uniform moving local reference bound for primes `m` with `N ≤ log m / log w ≤ b * K * (log w)^2`,
we specialize to `η = 1 / 1000`, identify `P.filter (· < m)` with
`(Nat.primesLE (m - 1)).filter (w < ·)`, combine the Euler products `v Q * v P_m = v (Nat.primesLE (m - 1))`,
and absorb the single-prime factor `(1 - m⁻¹)⁻¹ = 1 + (m - 1)⁻¹` into the remaining `1 / 1000` margin
for sufficiently large `z`.
-/

namespace H3MoveH3

open Filter Finset Real
open scoped Topology

lemma tendsto_div_log_sq : Tendsto (fun L : ℝ => L / (Real.log L) ^ 2) atTop atTop := by
  have h1 : Tendsto (fun L : ℝ => L ^ ((1 : ℝ) / 2) / 16) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hL0 : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos hL
  have hlog_le : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
    have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL0 (1 / 4 : ℝ))
    rw [Real.log_rpow hL0] at h0
    linarith
  have hsq_le : (Real.log L) ^ 2 ≤ 16 * L ^ ((1 : ℝ) / 2) := by
    have hrw : (L ^ ((1 : ℝ) / 4)) ^ 2 = L ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have h16 := pow_le_pow_left₀ hlog_pos.le hlog_le 2
    nlinarith
  have hmul : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (sq_pos_of_pos hlog_pos)]
  nlinarith [Real.rpow_pos_of_pos hL0 (1 / 2 : ℝ)]

lemma tendsto_w_atTop : Tendsto (fun z : ℝ => Real.log z / (Real.log (Real.log z)) ^ 2) atTop atTop :=
  tendsto_div_log_sq.comp Real.tendsto_log_atTop

lemma primesLE_split {w : ℝ} (hw : 0 ≤ w) {m : ℕ} (hm : ⌊w⌋₊ + 1 ≤ m) :
    let Q := (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime
    let Pm := (Nat.primesLE (m - 1)).filter (fun p : ℕ => w < (p : ℝ))
    (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ Pm, (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ Nat.primesLE (m - 1), (1 - (p : ℝ)⁻¹) := by
  intro Q Pm
  have hdisj : Disjoint Q Pm := by
    rw [Finset.disjoint_left]
    intro p hpQ hpPm
    have hp_le : p ≤ ⌊w⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hpQ).1)
    have hle : (p : ℝ) ≤ w := (Nat.le_floor_iff hw).mp hp_le
    have hgt : w < (p : ℝ) := (Finset.mem_filter.mp hpPm).2
    linarith
  have hunion : Q ∪ Pm = Nat.primesLE (m - 1) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE, Q, Pm]
    constructor
    · rintro (⟨hplt, hpr⟩ | ⟨⟨hple, hpr⟩, _⟩)
      · exact ⟨by omega, hpr⟩
      · exact ⟨hple, hpr⟩
    · rintro ⟨hple, hpr⟩
      by_cases hpw : (p : ℝ) ≤ w
      · left
        have : p ≤ ⌊w⌋₊ := (Nat.le_floor_iff hw).mpr hpw
        exact ⟨by omega, hpr⟩
      · right
        exact ⟨⟨hple, hpr⟩, lt_of_not_ge hpw⟩
  rw [← Finset.prod_union hdisj, hunion]

lemma prod_primesLE_pred {m : ℕ} (hm : m.Prime) :
    ∏ p ∈ Nat.primesLE (m - 1), (1 - (p : ℝ)⁻¹) =
      (1 - (m : ℝ)⁻¹)⁻¹ * ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹) := by
  have hins : Nat.primesLE m = insert m (Nat.primesLE (m - 1)) := by
    ext p
    simp only [Finset.mem_insert, Nat.mem_primesLE]
    have hm1 : 1 ≤ m := hm.one_le
    constructor
    · rintro ⟨hple, hpr⟩
      rcases eq_or_lt_of_le hple with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, hpr⟩
    · rintro (rfl | ⟨hple, hpr⟩)
      · exact ⟨le_rfl, hm⟩
      · exact ⟨by omega, hpr⟩
  have hnot : m ∉ Nat.primesLE (m - 1) := by
    simp only [Nat.mem_primesLE]
    have hm1 : 1 ≤ m := hm.one_le
    omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.two_le
  have h1sub_pos : 0 < 1 - (m : ℝ)⁻¹ := by
    have : (m : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm2
    linarith
  rw [hins, Finset.prod_insert hnot, inv_mul_cancel_left₀ h1sub_pos.ne']

lemma prod_one_sub_inv_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith

end H3MoveH3

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  open Filter Finset Real in
  intro hmov K b hK hb
  have hbK : 0 < b * K := mul_pos (by linarith) hK
  obtain ⟨N, W, hN⟩ := hmov (b * K) (1 / 1000 : ℝ) hbK (by norm_num)
  let C0 : ℝ := Real.exp Real.eulerMascheroniConstant / 5 + 1 / 1000
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  have hw_top : Tendsto (fun z : ℝ => Real.log z / (Real.log (Real.log z)) ^ 2) atTop atTop :=
    H3MoveH3.tendsto_w_atTop
  have hlogw_top : Tendsto (fun z : ℝ => Real.log (Real.log z / (Real.log (Real.log z)) ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hw_top
  have hKlog2_top : Tendsto (fun z : ℝ => K * (Real.log (Real.log z / (Real.log (Real.log z)) ^ 2)) ^ 2) atTop atTop := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := by
      simpa only [Real.rpow_two] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)
    exact (hsq.comp hlogw_top).const_mul_atTop hK
  have hexp_top : Tendsto (fun z : ℝ => Real.exp (K * (Real.log (Real.log z / (Real.log (Real.log z)) ^ 2)) ^ 3)) atTop atTop := by
    have hcu : Tendsto (fun t : ℝ => t ^ 3) atTop atTop := by
      simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using
        tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)
    exact Real.tendsto_exp_atTop.comp ((hcu.comp hlogw_top).const_mul_atTop hK)
  filter_upwards [hw_top.eventually (eventually_ge_atTop (max W 2)),
    hKlog2_top.eventually (eventually_ge_atTop N),
    hexp_top.eventually (eventually_ge_atTop (1000 * C0 + 2))] with z hwz hNz hm_big
  intro L w P Q v e m hmP hm_lo hm_hi r hr_lo hr_hi U
  have hwW : W ≤ w := le_trans (le_max_left W 2) hwz
  have hw2 : (2 : ℝ) ≤ w := le_trans (le_max_right W 2) hwz
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hm_mem := Finset.mem_filter.mp hmP
  have hm_pr : m.Prime := hm_mem.2
  have hm_Icc := Finset.mem_Icc.mp hm_mem.1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pr.pos
  have hlogm_lo : K * (Real.log w) ^ 3 ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hm_lo
    rwa [Real.log_exp] at h
  have hlogm_hi : Real.log (m : ℝ) ≤ b * K * (Real.log w) ^ 3 := by
    have h := Real.log_le_log hm_pos hm_hi
    rwa [Real.log_exp] at h
  have hem_lo : K * (Real.log w) ^ 2 ≤ e m := by
    dsimp [e]
    rw [le_div_iff₀ hlogw_pos]
    calc K * (Real.log w) ^ 2 * Real.log w = K * (Real.log w) ^ 3 := by ring
      _ ≤ Real.log (m : ℝ) := hlogm_lo
  have hem_hi : e m ≤ b * K * (Real.log w) ^ 2 := by
    dsimp [e]
    rw [div_le_iff₀ hlogw_pos]
    calc Real.log (m : ℝ) ≤ b * K * (Real.log w) ^ 3 := hlogm_hi
      _ = b * K * (Real.log w) ^ 2 * Real.log w := by ring
  have hem_ge_N : N ≤ e m := le_trans hNz hem_lo
  have hPm_eq : P.filter (· < m) = (Nat.primesLE (m - 1)).filter (fun p : ℕ => w < (p : ℝ)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE, P]
    have hm1 : 1 ≤ m := hm_pr.one_le
    constructor
    · rintro ⟨⟨⟨hlo, _⟩, hpr⟩, hlt⟩
      refine ⟨⟨by omega, hpr⟩, ?_⟩
      exact (Nat.floor_lt (by linarith : 0 ≤ w)).mp (by omega)
    · rintro ⟨⟨hple, hpr⟩, hwp⟩
      have hfloor_lt : ⌊w⌋₊ < p := (Nat.floor_lt (by linarith : 0 ≤ w)).mpr hwp
      exact ⟨⟨⟨by omega, by omega⟩, hpr⟩, by omega⟩
  have hbound := hN w hwW m hm_pr hem_ge_N hem_hi r hr_lo hr_hi
  rw [← hPm_eq] at hbound
  have hvQ_nonneg : 0 ≤ v Q := H3MoveH3.prod_one_sub_inv_nonneg Q (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hmul_Q := mul_le_mul_of_nonneg_left hbound hvQ_nonneg
  have hsplit := H3MoveH3.primesLE_split (by linarith : 0 ≤ w) hm_Icc.1
  have hpred := H3MoveH3.prod_primesLE_pred hm_pr
  have hv_m_nonneg : 0 ≤ v (Nat.primesLE m) :=
    H3MoveH3.prod_one_sub_inv_nonneg _ (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  have hM_le : 2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 1000 ≤ C0 := by
    have hlog_sub : Real.log (r / e m - 1) ≤ 1 / 5 := by
      have hpos : 0 < r / e m - 1 := by linarith
      have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
    have hlog_nn : 0 ≤ Real.log (r / e m - 1) := Real.log_nonneg (by linarith)
    have hdiv_le : 2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) ≤
        Real.exp Real.eulerMascheroniConstant / 5 := by
      have hexp_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
      rw [div_le_iff₀ (by linarith : 0 < r / e m)]
      nlinarith
    dsimp [C0]
    linarith
  have hm_ge_big : 1000 * C0 + 2 ≤ (m : ℝ) := le_trans hm_big hm_lo
  have hm_sub1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hinv_id : (1 - (m : ℝ)⁻¹)⁻¹ = 1 + ((m : ℝ) - 1)⁻¹ := by
    have h1 : (1 - (m : ℝ)⁻¹) * (1 + ((m : ℝ) - 1)⁻¹) = 1 := by
      field_simp [hm_pos.ne', hm_sub1_pos.ne']; ring
    exact inv_eq_of_mul_eq_one_right h1
  have hC0_err : C0 * ((m : ℝ) - 1)⁻¹ ≤ 1 / 1000 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hm_sub1_pos]
    linarith
  have hcoeff : (2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 1000) *
      (1 - (m : ℝ)⁻¹)⁻¹ ≤
      2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 500 := by
    rw [hinv_id, mul_add, mul_one]
    have hstep : (2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 1000) *
        ((m : ℝ) - 1)⁻¹ ≤ C0 * ((m : ℝ) - 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hM_le (inv_nonneg.mpr hm_sub1_pos.le)
    linarith
  have hprod_eq : v Q * v (P.filter (· < m)) = (1 - (m : ℝ)⁻¹)⁻¹ * v (Nat.primesLE m) := by
    rw [hPm_eq]
    dsimp [v]
    rw [hsplit, hpred]
  calc
    v Q * ∑ s ∈ U, (-1 : ℝ) ^ s.card / ∏ p ∈ s, (p : ℝ)
        ≤ v Q * ((2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 1000) *
            v (P.filter (· < m))) := hmul_Q
    _ = (2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 1000) *
          (v Q * v (P.filter (· < m))) := by ring
    _ = ((2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 1000) *
          (1 - (m : ℝ)⁻¹)⁻¹) * v (Nat.primesLE m) := by rw [hprod_eq]; ring
    _ ≤ (2 * Real.exp Real.eulerMascheroniConstant * Real.log (r / e m - 1) / (r / e m) + 1 / 500) *
          v (Nat.primesLE m) := mul_le_mul_of_nonneg_right hcoeff hv_m_nonneg
