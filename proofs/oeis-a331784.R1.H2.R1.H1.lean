import OMAReductions.R_oeis_a331784_R1_H2_R1
import Mathlib
open Real

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a331784_R1_H2_R1.H1 := by
  intro h P hP
  have hPeq : P = OMA.S_oeis_a331784.P2 := OMA.R_oeis_a331784_R1.unique_distinct P hP
  subst hPeq
  rw [IsEquivalent, isLittleO_iff]
  intro c hc
  obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / c)
  let k : ℕ := max 2 k0
  have hk2 : 2 ≤ k := le_max_left 2 k0
  have hk_gt : 1 / c < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast le_max_right 2 k0)
  obtain ⟨X, hX⟩ := h k hk2
  rw [eventually_atTop]
  refine ⟨max X 3, fun x hx => ?_⟩
  have hxX : X ≤ x := (le_max_left X 3).trans hx
  have hx3 : 3 ≤ x := (le_max_right X 3).trans hx
  have hbounds := hX x hxX
  have hxR : (3 : ℝ) ≤ (x : ℝ) := mod_cast hx3
  have hexp : exp 1 < (x : ℝ) := lt_of_lt_of_le (by linarith [exp_one_lt_d9]) hxR
  have hlogx : 1 < log (x : ℝ) := by
    rw [← log_exp 1]
    exact log_lt_log (exp_pos 1) hexp
  have hllx : 0 < log (log (x : ℝ)) := log_pos hlogx
  have hgpos : 0 < (x : ℝ) / log (log (x : ℝ)) := div_pos (by linarith) hllx
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1c : 1 < c * (k : ℝ) := (div_lt_iff₀ hc).1 hk_gt |>.trans_eq (mul_comm _ _)
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  have hkp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hlo : ((k : ℝ) - 1) * (x : ℝ) ≤
      (k : ℝ) * (Nat.count OMA.S_oeis_a331784.P2 (x + 1) : ℝ) * log (log (x : ℝ)) := by
    simpa [hkm1] using hbounds.1
  have hhi : (k : ℝ) * (Nat.count OMA.S_oeis_a331784.P2 (x + 1) : ℝ) * log (log (x : ℝ)) ≤
      ((k : ℝ) + 1) * (x : ℝ) := by
    simpa [hkp1] using hbounds.2
  have hlo_div : ((k : ℝ) - 1) / (k : ℝ) * ((x : ℝ) / log (log (x : ℝ))) ≤
      (Nat.count OMA.S_oeis_a331784.P2 (x + 1) : ℝ) := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hkpos hllx)]
    linarith
  have hhi_div : (Nat.count OMA.S_oeis_a331784.P2 (x + 1) : ℝ) ≤
      ((k : ℝ) + 1) / (k : ℝ) * ((x : ℝ) / log (log (x : ℝ))) := by
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hkpos hllx)]
    linarith
  rw [norm_eq_abs, norm_of_nonneg hgpos.le, abs_le]
  dsimp only [Pi.sub_apply]
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ c := by
    rw [div_le_iff₀ hkpos]; linarith
  have hmul_lo : (1 - 1 / (k : ℝ)) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hkpos.ne']
  have hmul_hi : (1 + 1 / (k : ℝ)) = ((k : ℝ) + 1) / (k : ℝ) := by field_simp [hkpos.ne']
  constructor <;> nlinarith
