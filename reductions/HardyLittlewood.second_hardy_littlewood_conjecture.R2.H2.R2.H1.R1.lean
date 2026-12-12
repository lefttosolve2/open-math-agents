import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @thehalvo

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H1_R1

open Finset
open Real (log)
open Chebyshev (theta)
open scoped Nat.Prime

/-- The lower bound of Rosser and Schoenfeld restricted to the lengths in question. -/
def H1 : Prop :=
  ∀ y : ℕ, 69 ≤ y → (y : ℝ) / log y ≤ (π y : ℝ)

/-- A fourth moment bound for positive deviations of the Chebyshev function.
At the first translate the center is close to the length.
It increases with the logarithm of the left endpoint. -/
def H2 : Prop :=
  ∀ y : ℕ, 69 ≤ y →
    20 * log y ^ 6 * (∑ t ∈ Ioc (2 * y) (y ^ 2),
      (max (theta (t + y : ℕ) - theta t - log t * ((y : ℝ) / log (2 * (y : ℝ)))) 0) ^ 4) ≤
      (y : ℝ) ^ 5

/-- Each prime in the interval contributes at least the logarithm of its left endpoint. -/
lemma theta_interval (t y : ℕ) (ht : 0 < t) :
    log t * ((π (t + y) : ℝ) - (π t : ℝ)) ≤ theta (t + y : ℕ) - theta t := by
  have hsub := Nat.primesLE_mono (show t ≤ t + y by omega)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub hsub]
  calc
    _ = ∑ _p ∈ (t + y).primesLE \ t.primesLE, log t := by
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub,
        Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
        Nat.cast_sub (Nat.monotone_primeCounting (show t ≤ t + y by omega)), mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpt, hnp⟩ := mem_sdiff.mp hp
      have hlt : t < p := lt_of_not_ge fun h =>
        hnp (Nat.mem_primesLE.mpr ⟨h, (Nat.mem_primesLE.mp hpt).2⟩)
      exact Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)

/-- A violating interval forces excess on translates in either direction.
The one extra prime pays for the incomplete pair in the parity bound. -/
lemma shift_excess {x y t n : ℕ} (hx : 2 ≤ x) (ht : 2 ≤ t)
    (hbad : π x + π y < π (x + y)) (hshift : t = x + n ∨ t + n = x) :
    (π y : ℝ) - (n : ℝ) / 2 ≤ (π (t + y) : ℝ) - (π t : ℝ) := by
  have hpair (k : ℕ) (hk : 2 ≤ k) : π (k + n) ≤ π k + (n / 2 + 1) := by
    have h := Nat.primeCounting_add_le (a := 2) (by decide) hk n
    rwa [show Nat.totient 2 = 1 by decide, one_mul] at h
  have hp : π y + π t ≤ π (t + y) + n / 2 := by
    rcases hshift with rfl | h
    · have hleft := hpair x hx
      have hright := Nat.monotone_primeCounting (show x + y ≤ x + n + y by omega)
      omega
    · have hleft := Nat.monotone_primeCounting (show t ≤ x by omega)
      have hright := hpair (t + y) (by omega)
      rw [show t + y + n = x + y by omega] at hright
      omega
  have hp' : (π y : ℝ) + (π t : ℝ) ≤ (π (t + y) : ℝ) + ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast hp
  have hn : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by
    exact_mod_cast (show n / 2 * 2 ≤ n by omega)
  linarith

/-- Select consecutive translates in the direction with room for the full sequence. -/
lemma translate_run {x y : ℕ} (hy : 69 ≤ y) (hx : 2 * y < x) (hs : x ≤ y ^ 2) :
    ∃ f : ℕ → ℕ, Set.InjOn f (range y : Set ℕ) ∧
      ∀ n ∈ range y, f n ∈ Ioc (2 * y) (y ^ 2) ∧ (f n = x + n ∨ f n + n = x) := by
  by_cases h : x + y ≤ y ^ 2
  · refine ⟨fun n => x + n, ?_, ?_⟩
    · intro i _ j _ he
      exact Nat.add_left_cancel he
    · intro n hn
      rw [mem_range] at hn
      have hlo : 2 * y < x + n := by omega
      have hhi : x + n ≤ y ^ 2 := by omega
      exact ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, Or.inl rfl⟩
  · have hroom : 4 * y ≤ y ^ 2 := by nlinarith
    refine ⟨fun n => x - n, ?_, ?_⟩
    · intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      change x - i = x - j at he
      omega
    · intro n hn
      rw [mem_range] at hn
      change x - n ∈ Ioc (2 * y) (y ^ 2) ∧ (x - n = x + n ∨ x - n + n = x)
      exact ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, Or.inr (by omega)⟩

/-- A linearly decaying lower bound yields a moment obstruction.
Summing the drops in the fifth powers gives the exact integral constant. -/
lemma moment_persistence {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {y : ℕ} (hend : a ≤ b * ((y : ℝ) / 2))
    {s : Finset ℕ} {f : ℕ → ℕ} (hinj : Set.InjOn f (range y : Set ℕ))
    (hmem : ∀ n ∈ range y, f n ∈ s)
    {E : ℕ → ℝ} (hlower : ∀ n ∈ range y, max (a - b * ((n : ℝ) / 2)) 0 ≤ E (f n)) :
    2 * a ^ 5 ≤ 5 * b * ∑ t ∈ s, E t ^ 4 := by
  let q : ℕ → ℝ := fun n => max (a - b * ((n : ℝ) / 2)) 0
  have hq (n : ℕ) : 0 ≤ q n := le_max_right _ _
  have hzero : q 0 = a := by simp [q, max_eq_left ha]
  have hlast : q y = 0 := max_eq_right (sub_nonpos.mpr hend)
  have hstep (n : ℕ) : 2 * (q n ^ 5 - q (n + 1) ^ 5) ≤ 5 * b * q n ^ 4 := by
    have hmono : q (n + 1) ≤ q n := by
      apply max_le_max _ le_rfl
      push_cast
      nlinarith
    have hdiff : q n - q (n + 1) ≤ b / 2 := by
      rw [sub_le_iff_le_add]
      have hlow : a - b * (((n + 1 : ℕ) : ℝ) / 2) ≤ q (n + 1) := le_max_left _ _
      push_cast at hlow
      exact max_le (by nlinarith) (by linarith [hq (n + 1)])
    have hpow := (le_abs_self _).trans (abs_pow_sub_pow_le (q n) (q (n + 1)) 5)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (hq n),
      abs_of_nonneg (hq (n + 1)), max_eq_left hmono] at hpow
    norm_num at hpow
    nlinarith only [hpow, mul_le_mul_of_nonneg_right hdiff (show 0 ≤ q n ^ 4 by positivity)]
  have hsubset : (range y).image f ⊆ s := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    exact hmem n hn
  calc
    2 * a ^ 5 = 2 * ∑ n ∈ range y, (q n ^ 5 - q (n + 1) ^ 5) := by
      rw [sum_range_sub' (fun n => q n ^ 5), hzero, hlast]
      ring
    _ ≤ 5 * b * ∑ n ∈ range y, q n ^ 4 := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun n _ => hstep n
    _ ≤ 5 * b * ∑ t ∈ (range y).image f, E t ^ 4 := by
      rw [sum_image hinj]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun n hn =>
        pow_le_pow_left₀ (hq n) (hlower n hn) 4) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsubset (by intros; positivity)) (by positivity)

/-- The logarithmic gap between the two densities, expressed in the units of theta. -/
lemma weighted_excess {y t : ℕ} (hy : 69 ≤ y) (ht : 2 * y < t)
    (hp : (y : ℝ) / log y ≤ (π y : ℝ)) (n : ℕ)
    (hc : (π y : ℝ) - (n : ℝ) / 2 ≤ (π (t + y) : ℝ) - (π t : ℝ)) :
    max ((y : ℝ) / log y * log 2 - log (2 * (y : ℝ)) * ((n : ℝ) / 2)) 0 ≤
      max (theta (t + y : ℕ) - theta t - log t * ((y : ℝ) / log (2 * (y : ℝ)))) 0 := by
  have hy' : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hL := Real.log_pos hy'
  have hB := Real.log_pos (show (1 : ℝ) < 2 * (y : ℝ) by linarith)
  have hbt : log (2 * (y : ℝ)) ≤ log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast ht.le)
  have hT : 0 < log t := hB.trans_le hbt
  have heq : (y : ℝ) / log y * log 2 - log (2 * (y : ℝ)) * ((n : ℝ) / 2) =
      log (2 * (y : ℝ)) * ((y : ℝ) / log y - (n : ℝ) / 2 - (y : ℝ) / log (2 * (y : ℝ))) := by
    rw [mul_sub, mul_div_cancel₀ _ hB.ne', Real.log_mul (by norm_num) (by positivity)]
    field_simp
    ring
  rw [heq]
  apply max_le _ (le_max_right _ _)
  by_cases h : 0 ≤ (y : ℝ) / log y - (n : ℝ) / 2 - (y : ℝ) / log (2 * (y : ℝ))
  · apply le_max_of_le_left
    have h1 := mul_le_mul_of_nonneg_right hbt h
    have h2 := mul_le_mul_of_nonneg_left
      (show (y : ℝ) / log y - (n : ℝ) / 2 ≤ (π (t + y) : ℝ) - (π t : ℝ) by linarith) hT.le
    linarith only [h1, h2, theta_interval t y (by omega)]
  · exact (mul_nonpos_of_nonneg_of_nonpos hB.le (le_of_not_ge h)).trans (le_max_right _ _)

lemma six_log_two_le {Y : ℝ} (hy : 64 ≤ Y) : 6 * log 2 ≤ log Y := by
  have h := Real.log_le_log (show (0 : ℝ) < 2 ^ 6 by norm_num)
    (show (2 : ℝ) ^ 6 ≤ Y by norm_num; exact hy)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

/-- The numerical constant in the fourth moment criterion is uniform for lengths at least 64. -/
lemma logarithmic_margin {Y : ℝ} (hy : 64 ≤ Y) :
    log (2 * Y) * Y ^ 5 < 8 * log Y ^ 6 * (Y / log Y * log 2) ^ 5 := by
  have hy0 : 0 < Y := by linarith
  have hL := Real.log_pos (show 1 < Y by linarith)
  have h64 := six_log_two_le hy
  have h2 : (69 / 100 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : (69 / 100 : ℝ) ^ 5 < log 2 ^ 5 :=
    pow_lt_pow_left₀ h2 (by norm_num) (by decide)
  have hgap : log (2 * Y) < 8 * log 2 ^ 5 * log Y := by
    rw [Real.log_mul (by norm_num) hy0.ne']
    linarith [mul_lt_mul_of_pos_right hpow hL]
  calc
    _ < 8 * log 2 ^ 5 * log Y * Y ^ 5 := mul_lt_mul_of_pos_right hgap (by positivity)
    _ = _ := by field_simp

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2.H1 := by
  intro hpi hm x y hy hx hs _ _ _ _
  by_contra! hbad
  have hy' : (64 : ℝ) ≤ y := by exact_mod_cast (show 64 ≤ y by omega)
  have hL := Real.log_pos (show (1 : ℝ) < y by linarith)
  have hB := Real.log_pos (show (1 : ℝ) < 2 * (y : ℝ) by linarith)
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  let a := (y : ℝ) / log y * log 2
  let b := log (2 * (y : ℝ))
  let E : ℕ → ℝ := fun t =>
    max (theta (t + y : ℕ) - theta t - log t * ((y : ℝ) / b)) 0
  have ha : 0 ≤ a := by unfold a; positivity
  have hend : a ≤ b * ((y : ℝ) / 2) := by
    have h4 : 2 ≤ log y := by linarith [six_log_two_le hy', Real.log_two_gt_d9]
    have hsmall : (y : ℝ) / log y ≤ (y : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
    have hbig : log 2 ≤ b := Real.log_le_log (by norm_num) (by linarith)
    unfold a
    rw [mul_comm b]
    exact mul_le_mul hsmall hbig h2.le (by positivity)
  obtain ⟨f, hinj, hf⟩ := translate_run hy hx hs
  have hlow : ∀ n ∈ range y, max (a - b * ((n : ℝ) / 2)) 0 ≤ E (f n) := by
    intro n hn
    obtain ⟨ht, hshift⟩ := hf n hn
    have hft := (mem_Ioc.mp ht).1
    exact weighted_excess hy hft (hpi y hy) n
      (shift_excess (by omega) (by omega) hbad hshift)
  have hmoment := moment_persistence ha hB.le hend hinj (fun n hn => (hf n hn).1) hlow
  have hub : 20 * log y ^ 6 * (∑ t ∈ Ioc (2 * y) (y ^ 2), E t ^ 4) ≤ (y : ℝ) ^ 5 := hm y hy
  have hgap : b * (y : ℝ) ^ 5 < 8 * log y ^ 6 * a ^ 5 := logarithmic_margin hy'
  have hb : 0 ≤ b := hB.le
  change 2 * a ^ 5 ≤ 5 * b * ∑ t ∈ Ioc (2 * y) (y ^ 2), E t ^ 4 at hmoment
  linarith only [hgap, mul_le_mul_of_nonneg_left hub hb,
    mul_le_mul_of_nonneg_left hmoment (show 0 ≤ 4 * log y ^ 6 by positivity)]

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H1_R1
