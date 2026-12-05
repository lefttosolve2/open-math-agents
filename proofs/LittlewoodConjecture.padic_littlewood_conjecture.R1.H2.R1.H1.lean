import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1
import Mathlib

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

open Filter

lemma padicNorm_nat_eq_real (p n : ℕ) (hn : n ≠ 0) :
    ((padicNorm p (n : ℚ) : ℚ) : ℝ) = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hval := padicValRat_of_nat (p := p) n
  have hqeq : padicNorm p (n : ℚ) = (p : ℚ) ^ (-(padicValNat p n : ℤ)) := by
    rw [padicNorm.eq_zpow_of_nonzero hq]
    rw [← hval]
  calc
    ((padicNorm p (n : ℚ) : ℚ) : ℝ) = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
      rw [hqeq]
      exact Rat.cast_zpow _ _
    _ = ((p : ℝ) ^ ((padicValNat p n : ℤ)))⁻¹ := by rw [zpow_neg]
    _ = ((p : ℝ) ^ padicValNat p n)⁻¹ := by rw [zpow_natCast]

lemma padic_term_eq_div (α : ℝ) (p n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) * distToNearestInt ((n : ℝ) * α) =
      ((n : ℝ) * distToNearestInt ((n : ℝ) * α)) / (p : ℝ) ^ padicValNat p n := by
  rw [padicNorm_nat_eq_real p n hn]
  rw [inv_eq_one_div]
  ring

theorem littlewood_h1_bridge : H1 := by
  intro hval α p hp hbad
  let u : ℕ → ℝ := fun n =>
    (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) * distToNearestInt ((n : ℝ) * α)
  change Filter.liminf u Filter.atTop = 0
  have hbad' : ∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α)) := by
    obtain ⟨ε, hεpos, hεev⟩ := hbad
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 : ℝ) / ε)
    have hmRpos : 0 < (m : ℝ) := by
      have hpos : 0 < (1 : ℝ) / ε := by positivity
      exact lt_trans hpos hm
    have hmpos : 0 < m := by exact_mod_cast hmRpos
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hεev
    refine ⟨m, N₀, Nat.succ_le_of_lt hmpos, fun n hn => ?_⟩
    have hx : ε ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α) := hN₀ n hn
    have hmε : 1 < (m : ℝ) * ε := by
      have hmul := mul_lt_mul_of_pos_right hm hεpos
      rwa [one_div_mul_cancel hεpos.ne'] at hmul
    have hle : (m : ℝ) * ε ≤
        (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α)) :=
      mul_le_mul_of_nonneg_left hx hmRpos.le
    exact hmε.le.trans hle
  have hfreq_small : ∀ y : ℝ, 0 < y → ∃ᶠ n : ℕ in atTop, u n ≤ y := by
    intro y hy
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / y)
    have hkRpos : 0 < (k : ℝ) := by
      have hpos : 0 < (1 : ℝ) / y := by positivity
      exact lt_trans hpos hk
    have hkpos : 0 < k := by exact_mod_cast hkRpos
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnN, hineq⟩ :=
      hval α p hp hbad' k (max N 1) (Nat.succ_le_of_lt hkpos)
    have hnN' : N ≤ n := le_trans (Nat.le_max_left N 1) hnN
    have hn1 : 1 ≤ n := le_trans (Nat.le_max_right N 1) hnN
    have hnne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    refine ⟨n, hnN', ?_⟩
    let x : ℝ := (n : ℝ) * distToNearestInt ((n : ℝ) * α)
    let P : ℝ := (p : ℝ) ^ padicValNat p n
    have hineq' : (k : ℝ) * x < P := hineq
    have hpRpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hPpos : 0 < P := pow_pos hpRpos _
    have hcross : x * (k : ℝ) < 1 * P := by nlinarith [hineq']
    have hratio : x / P < 1 / (k : ℝ) := (div_lt_div_iff₀ hPpos hkRpos).2 hcross
    have hky : 1 / (k : ℝ) < y := (one_div_lt hkRpos hy).mpr hk
    have hterm : u n = x / P := by
      dsimp [u, x, P]
      exact padic_term_eq_div α p n hnne
    exact (calc
      u n = x / P := hterm
      _ < 1 / (k : ℝ) := hratio
      _ < y := hky).le
  have hnonneg : ∀ n : ℕ, 0 ≤ u n := fun n => by
    dsimp [u]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      ((Rat.cast_nonneg).2 (padicNorm.nonneg _))) (distToNearestInt_nonneg _)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hnonneg)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u :=
    IsCoboundedUnder.of_frequently_le (hfreq_small 1 zero_lt_one)
  have hle0 : Filter.liminf u Filter.atTop ≤ 0 :=
    (Filter.liminf_le_iff' hcobdd hbdd).2 fun y hy => hfreq_small y hy
  have hge0 : 0 ≤ Filter.liminf u Filter.atTop :=
    Filter.le_liminf_of_le hcobdd (Eventually.of_forall hnonneg)
  exact le_antisymm hle0 hge0

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 :=
  OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.littlewood_h1_bridge
