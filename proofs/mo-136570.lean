import OMAStatements.S_mo_136570
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic

open OMA.S_mo_136570
open Real Set

namespace OMA.P_mo_136570

lemma radius (p q : ℕ) :
    minTubeCosSq p q = (2 * (p : ℚ) + 1) / ((2 * (p : ℚ) + 1) + (2 * (q : ℚ) + 1)) := by
  unfold minTubeCosSq
  push_cast
  ring

lemma radial (p q : ℕ) (c : ℚ) (hc : 0 < c) (hc' : c < 1)
    (hne : c ≠ minTubeCosSq p q) :
    tubeAreaSqFactor p q c < tubeAreaSqFactor p q (minTubeCosSq p q) := by
  let a : ℝ := ((2 * p + 1 : ℕ) : ℝ)
  let b : ℝ := ((2 * q + 1 : ℕ) : ℝ)
  let x : ℝ := c
  let m : ℝ := minTubeCosSq p q
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hc
  have hx' : 0 < 1 - x := sub_pos.mpr (by dsimp [x]; exact_mod_cast hc')
  have hm : m = a / (a + b) := by
    dsimp [m, a, b]
    rw [radius]
    push_cast
    rfl
  have hm' : 1 - m = b / (a + b) := by rw [hm]; field_simp <;> ring
  have hy : 0 < m := hm.symm ▸ div_pos ha (add_pos ha hb)
  have hy' : 0 < 1 - m := hm'.symm ▸ div_pos hb (add_pos ha hb)
  have hxm : x ≠ m := by dsimp [x, m]; exact_mod_cast hne
  have h1 := log_lt_sub_one_of_pos (div_pos hx hy)
    (fun h => hxm (by simpa using (div_eq_iff hy.ne').mp h))
  have h2 := log_le_sub_one_of_pos (div_pos hx' hy')
  rw [log_div hx.ne' hy.ne'] at h1
  rw [log_div hx'.ne' hy'.ne'] at h2
  have cancel : a * (x / m - 1) + b * ((1 - x) / (1 - m) - 1) = 0 := by
    rw [hm', hm]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne'] <;> ring
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha)
    (mul_le_mul_of_nonneg_left h2 hb.le)
  rw [cancel] at h
  apply Rat.cast_lt (K := ℝ).mp
  simp only [tubeAreaSqFactor, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
  change x ^ (2 * p + 1) * (1 - x) ^ (2 * q + 1) < m ^ (2 * p + 1) * (1 - m) ^ (2 * q + 1)
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  change a * log x + b * log (1 - x) < a * log m + b * log (1 - m)
  linarith

lemma log_bound (y : ℝ) (hy : 1 < y) : 2 * (y - 1) / (y + 1) < log y := by
  let g (z : ℝ) := log z - 2 * (z - 1) / (z + 1)
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt g ((z - 1) ^ 2 / (z * (z + 1) ^ 2)) z := by
    have h := ((hasDerivAt_id' z).sub_const 1).const_mul 2
    have j := (hasDerivAt_id' z).add_const 1
    have H : HasDerivAt g
        (z⁻¹ - ((2 * 1) * (z + 1) - (2 * (z - 1)) * 1) / (z + 1) ^ 2) z :=
      (hasDerivAt_log hz.ne').sub (h.div j (by positivity))
    convert H using 1
    field_simp [hz.ne', (show z + 1 ≠ 0 by positivity)] <;> ring
  have hm : StrictMonoOn g (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro z hz
      exact (hd z (lt_of_lt_of_le zero_lt_one hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have h : 1 < z := hz
      rw [(hd z (zero_lt_one.trans h)).deriv]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne')) (by positivity)
  have h := hm (mem_Ici.mpr (le_rfl (a := (1 : ℝ)))) (mem_Ici.mpr hy.le) hy
  simpa [g, sub_pos] using h

noncomputable def logRatio (x : ℝ) := (x + 2) * log (x + 2) - x * log x - 2 * log ((x + 1) / 2)

lemma logRatio_mono : StrictMonoOn logRatio (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt logRatio (log ((x + 2) / x) - 2 / (x + 1)) x := by
    have h := (hasDerivAt_mul_log (x := x + 2) (by positivity)).comp x ((hasDerivAt_id' x).add_const 2)
    have j := (((hasDerivAt_id' x).add_const 1).div_const 2).log (by positivity)
    have H : HasDerivAt logRatio
        ((log (x + 2) + 1) * 1 - (log x + 1) - 2 * (1 / 2 / ((x + 1) / 2))) x :=
      (h.sub (hasDerivAt_mul_log hx.ne')).sub (j.const_mul 2)
    convert H using 1
    rw [log_div (by positivity) hx.ne']
    field_simp [show x + 1 ≠ 0 by positivity] <;> ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    change 0 < x at hx
    rw [(hd x hx).deriv]
    have hh := log_bound ((x + 2) / x) ((lt_div_iff₀ hx).mpr (by linarith))
    have eq : 2 * ((x + 2) / x - 1) / ((x + 2) / x + 1) = 2 / (x + 1) := by
      field_simp [hx.ne', show x + 1 ≠ 0 by positivity, show (x + 2) / x + 1 ≠ 0 by positivity] <;> ring
    exact sub_pos.mpr (eq ▸ hh)

lemma fact_pos (p : ℕ) : 0 < fact p := by
  induction p with
  | zero => decide
  | succ p hp => exact Nat.mul_pos (Nat.succ_pos _) hp

lemma factor_pos (p : ℕ) : 0 < tubeSingleFactor p := by
  have := fact_pos p
  unfold tubeSingleFactor
  positivity

lemma ratio_log (p : ℕ) :
    log ((tubeSingleFactor (p + 1) / tubeSingleFactor p : ℚ) : ℝ) =
      logRatio (2 * (p : ℝ) + 1) := by
  have hp := fact_pos p
  have hq := fact_pos (p + 1)
  unfold tubeSingleFactor
  push_cast
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  simp only [log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show fact (p + 1) = (p + 1) * fact p from rfl, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    log_mul (by positivity) (by positivity)]
  unfold logRatio
  rw [show (2 * ((p : ℝ) + 1) + 1) = 2 * (p : ℝ) + 1 + 2 by ring,
    show (2 * (p : ℝ) + 1 + 1) / 2 = (p : ℝ) + 1 by ring]
  ring

lemma ratios : StrictMono (fun p : ℕ => tubeSingleFactor (p + 1) / tubeSingleFactor p) := by
  apply strictMono_nat_of_lt_succ
  intro p
  apply Rat.cast_lt (K := ℝ).mp
  apply (log_lt_log_iff (by have := div_pos (factor_pos (p + 1)) (factor_pos p); positivity)
    (by have := div_pos (factor_pos (p + 1 + 1)) (factor_pos (p + 1)); positivity)).mp
  rw [ratio_log, ratio_log]
  apply logRatio_mono (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
  push_cast
  linarith

lemma symmetry (p q : ℕ) : tubeMinAreaSqNorm p q = tubeMinAreaSqNorm q p := mul_comm _ _

lemma inward (p q : ℕ) (h : p + 1 < q) :
    tubeMinAreaSqNorm (p + 1) (q - 1) < tubeMinAreaSqNorm p q := by
  have hh := ratios (show p < q - 1 by omega)
  change tubeSingleFactor (p + 1) / tubeSingleFactor p <
    tubeSingleFactor (q - 1 + 1) / tubeSingleFactor (q - 1) at hh
  rw [show q - 1 + 1 = q by omega] at hh
  unfold tubeMinAreaSqNorm
  rw [mul_comm (tubeSingleFactor p) (tubeSingleFactor q)]
  exact (div_lt_div_iff₀ (factor_pos p) (factor_pos (q - 1))).mp hh

lemma lowerHalf (n : ℕ) : StrictAntiOn (fun p : ℕ => tubeMinAreaSqNorm p (n - p)) (Iic (n / 2)) := by
  apply strictAntiOn_Iic_of_succ_lt
  intro p hp
  simpa [Nat.succ_eq_add_one, show n - (p + 1) = n - p - 1 by omega] using
    inward p (n - p) (by omega)

lemma reflect (n p : ℕ) (hp : p ≤ n) :
    tubeMinAreaSqNorm (min p (n - p)) (n - min p (n - p)) = tubeMinAreaSqNorm p (n - p) := by
  rcases le_total p (n - p) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, show n - (n - p) = p by omega, symmetry]

end OMA.P_mo_136570

open OMA.P_mo_136570

theorem OMA.solution : type_of% @OMA.S_mo_136570.main := by
  refine ⟨?_, ?_, fun p => ⟨factor_pos p, ratios (Nat.lt_succ_self p)⟩,
    symmetry, inward, ?_, ?_, ?_, ?_⟩
  · intro p q
    have hp : 0 < 2 * (p : ℚ) + 1 := by positivity
    have hq : 0 < 2 * (q : ℚ) + 1 := by positivity
    refine ⟨?_, ?_, ?_, ?_, radial p q⟩
    · rw [radius]; positivity
    · rw [radius, div_lt_one (add_pos hp hq)]; linarith
    · intro c
      rw [radius, eq_div_iff (add_pos hp hq).ne']
      unfold tubeMeanCurvNum
      constructor <;> intro h <;> linarith
    · rw [radius]
      push_cast
      field_simp <;> ring
  · intro p q
    have hp : 0 < 2 * (p : ℚ) + 1 := by positivity
    have hq : 0 < 2 * (q : ℚ) + 1 := by positivity
    have hsum := add_pos hp hq
    have hc : 1 - minTubeCosSq p q = (2 * (q : ℚ) + 1) / ((2 * (p : ℚ) + 1) + (2 * (q : ℚ) + 1)) := by
      rw [radius]
      field_simp [hsum.ne'] <;> ring
    have h : tubeShapeNormSq p q (minTubeCosSq p q) = 2 * ((p + q : ℕ) : ℚ) := by
      unfold tubeShapeNormSq
      rw [hc, radius]
      push_cast
      field_simp [hp.ne', hq.ne', hsum.ne'] <;> ring
    exact ⟨h, by rw [h]; unfold cpRicciNormal; ring,
      by rw [h]; unfold cpRicciNormal minSphereLambda1; ring⟩
  · intro n p hp
    rw [← reflect n p hp]
    apply (lowerHalf n).antitoneOn (show min p (n - p) ≤ n / 2 by omega) (show n / 2 ≤ n / 2 by rfl)
    omega
  · intro n p hp h₁ h₂
    rw [← reflect n p hp]
    apply lowerHalf n (show min p (n - p) ≤ n / 2 by omega) (show n / 2 ≤ n / 2 by rfl)
    omega
  · intro n p hn hp hp'
    rw [← reflect n p hp'.le]
    simpa using lowerHalf n (a := 0) (b := min p (n - p))
      (show 0 ≤ n / 2 by omega) (show min p (n - p) ≤ n / 2 by omega)
      (show 0 < min p (n - p) by omega)
  · norm_num [tubeMinAreaSqNorm, tubeSingleFactor, fact]
