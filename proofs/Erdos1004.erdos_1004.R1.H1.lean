import OMAReductions.R_Erdos1004_erdos_1004_R1
import Mathlib

open Filter
open scoped Classical

lemma distinct_totient_run_mono {n K L : ℕ} (hKL : K ≤ L)
    (hL : Erdos1004.IsDistinctTotientRun n L) : Erdos1004.IsDistinctTotientRun n K := by
  unfold Erdos1004.IsDistinctTotientRun at hL ⊢
  exact hL.mono (Set.Icc_subset_Icc_right (add_le_add_right hKL n))

lemma tendsto_nat_log_two_1004 : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun _ hN => Nat.le_log_of_pow_le (by norm_num) hN⟩

lemma erdos1004_length_le {c : ℝ} (hc : 0 < c) {x k : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x)
    (hkk : k = Nat.log 2 x) :
    ⌊(Real.log (x : ℝ)) ^ c⌋₊ ≤ k ^ (⌈2 * c⌉₊ + 1) := by
  let d : ℕ := ⌈2 * c⌉₊ + 1
  have hd : 1 ≤ d := by omega
  have hcd : 2 * c ≤ (d : ℝ) := by
    have hceil : 2 * c ≤ (⌈2 * c⌉₊ : ℝ) := Nat.le_ceil _
    have hs : (⌈2 * c⌉₊ : ℝ) < d := by exact_mod_cast Nat.lt_succ_self _
    linarith
  subst hkk
  have hxlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hxltR : (x : ℝ) < ((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ) := by exact_mod_cast hxlt
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hlogx_nonneg : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have hloglt1 : Real.log (x : ℝ) < ((Nat.log 2 x : ℝ) + 1) := by
    have hlt := Real.log_lt_log hx0 hxltR
    have hp : Real.log (((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ)) =
        ((Nat.log 2 x : ℝ) + 1) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    have hlt2 := hp ▸ hlt
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    have hpos : 0 < (Nat.log 2 x : ℝ) + 1 := by positivity
    nlinarith
  have hk1sq : ((Nat.log 2 x : ℝ) + 1) ≤ (Nat.log 2 x : ℝ) ^ 2 := by
    have hkR : (2 : ℝ) ≤ Nat.log 2 x := by exact_mod_cast hk
    nlinarith
  have hlog_le_sq : Real.log (x : ℝ) ≤ (Nat.log 2 x : ℝ) ^ 2 :=
    hloglt1.le.trans hk1sq
  have hpow1 : (Real.log (x : ℝ)) ^ c ≤ ((Nat.log 2 x : ℝ) ^ 2) ^ c :=
    Real.rpow_le_rpow hlogx_nonneg hlog_le_sq hc.le
  have hknonneg : 0 ≤ (Nat.log 2 x : ℝ) := by positivity
  have hsqeq : ((Nat.log 2 x : ℝ) ^ 2) ^ c = (Nat.log 2 x : ℝ) ^ (2 * c) := by
    exact (Real.rpow_natCast_mul hknonneg 2 c).symm
  have hkbase : (1 : ℝ) ≤ Nat.log 2 x := by exact_mod_cast (le_trans (by norm_num) hk)
  have hpow2 : (Nat.log 2 x : ℝ) ^ (2 * c) ≤ (Nat.log 2 x : ℝ) ^ (d : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hkbase hcd
  have hreal : (Real.log (x : ℝ)) ^ c ≤ (((Nat.log 2 x) ^ d : ℕ) : ℝ) := by
    rw [hsqeq] at hpow1
    have hpow := hpow1.trans hpow2
    have heq : (Nat.log 2 x : ℝ) ^ (d : ℝ) = (((Nat.log 2 x) ^ d : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    rwa [heq] at hpow
  have hfloorR : (⌊(Real.log (x : ℝ)) ^ c⌋₊ : ℝ) ≤ (Real.log (x : ℝ)) ^ c :=
    Nat.floor_le (Real.rpow_nonneg hlogx_nonneg _)
  have hnatR : (⌊(Real.log (x : ℝ)) ^ c⌋₊ : ℝ) ≤ (((Nat.log 2 x) ^ d : ℕ) : ℝ) :=
    hfloorR.trans hreal
  exact_mod_cast hnatR

theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1.H1 := by
  intro hcore c hc
  let d : ℕ := ⌈2 * c⌉₊ + 1
  have hd : 1 ≤ d := by omega
  have hcore_ev := tendsto_nat_log_two_1004.eventually (hcore d hd)
  have hk2_ev := tendsto_nat_log_two_1004.eventually (eventually_ge_atTop 2)
  filter_upwards [hcore_ev, hk2_ev, eventually_ge_atTop 1] with x hkcore hk2 hx1
  obtain ⟨n, hn2, hrun⟩ := hkcore
  refine ⟨n, ?_, ?_⟩
  · have hxne : x ≠ 0 := by omega
    exact hn2.trans (Nat.pow_log_le_self 2 hxne)
  · exact distinct_totient_run_mono
      (erdos1004_length_le hc (k := Nat.log 2 x) hk2 hx1 rfl) hrun
