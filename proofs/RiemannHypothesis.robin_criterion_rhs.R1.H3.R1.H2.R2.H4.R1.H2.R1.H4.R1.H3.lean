import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# Unconditional Proof of `RiemannHypothesis.robin_criterion_rhs.R1.H3.R1.H2.R2.H4.R1.H2.R1.H4.R1.H3` (`[500000, 600000)`, `0 sorryAx`)
-/

namespace AuxMertensRobinWindow3

open Real Finset Set Filter
open scoped BigOperators

def SCALE : ℕ := 1000000000000
def LOG2_LO : ℕ := 693147180559
def LOG2_HI : ℕ := 693147180563
def H2047_LO : ℕ := 8201590489649
def GAMMA_LO : ℕ := 577215644081
def P773 : ℕ := 746774268964828593379161937487578291264399479746271584034218603910133666828369500695498718331779495118418455509590351974136341922446114938262510506167002342268631595703536109127451442926407460402397724985027850558831146615511416018374372190214503867381430896948719480916952070580148611940833097956362404941084190998904644290

lemma scale_pos_real : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
lemma scale_nn_real : (0 : ℝ) ≤ SCALE := scale_pos_real.le
def natBlt (a b : ℕ) : Bool := Nat.ble (a + 1) b

section FastPrimality773

def primesLE773 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773]

def checkTrialSmall (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p - 2)).all (fun d => decide (¬ d ∣ p))

lemma prime_of_checkTrialSmall {p : ℕ} (h : checkTrialSmall p = true) : Nat.Prime p := by
  simp only [checkTrialSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'] at h
  by_contra hnp
  have hgt1 : 1 < p := by omega
  set r := p.minFac
  have hrp : r.Prime := Nat.minFac_prime hgt1.ne'
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self hgt1.le hnp
  have hr2 : 2 ≤ r := hrp.two_le
  have h2r : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr2
  exact h.2 r ⟨r - 2, by omega, by omega⟩ hr_dvd

private theorem p773_all_prime_ok : primesLE773.all checkTrialSmall = true := by decide +kernel
private theorem p773_prod_eq : primesLE773.prod = P773 := by decide +kernel
private theorem p773_dvd_ok : primesLE773.all (fun p => Nat.beq (P773 % p) 0) = true := by decide +kernel
private theorem p773_iff_787_ok :
    (List.range 787).all (fun r => decide (primesLE773.contains r = checkTrialSmall r)) = true := by decide +kernel

lemma primesLE773_complete {r : ℕ} (hr : r < 787) : primesLE773.contains r = true ↔ r.Prime := by
  have heq := of_decide_eq_true (List.all_eq_true.mp p773_iff_787_ok r (List.mem_range.mpr hr))
  rw [heq]
  constructor
  · exact prime_of_checkTrialSmall
  · intro hp
    simp only [checkTrialSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
    refine ⟨hp.two_le, fun d ⟨i, hi, hdi⟩ hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself <;> omega

lemma not_dvd_list_prod {q : ℕ} (hq : q.Prime) {l : List ℕ} (hno : ∀ p ∈ l, ¬ q ∣ p) :
    ¬ q ∣ l.prod := by
  induction l with
  | nil => simp [hq.not_dvd_one]
  | cons hd tl ih =>
    rw [List.prod_cons, hq.dvd_mul, not_or]
    exact ⟨hno hd (List.mem_cons.mpr (Or.inl rfl)), ih (fun p hp => hno p (List.mem_cons.mpr (Or.inr hp)))⟩

def isPrime773 (q : ℕ) : Bool :=
  if Nat.ble q 773 then primesLE773.contains q
  else Nat.beq (Nat.gcd q P773) 1

lemma isPrime773_iff {q : ℕ} (hq_hi : q < 619369) : isPrime773 q = true ↔ q.Prime := by
  unfold isPrime773
  split_ifs with hle
  · have hlt : q < 787 := by have := Nat.ble_eq.mp hle; omega
    exact primesLE773_complete hlt
  · have hgt : 773 < q := by
      have : ¬ q ≤ 773 := by simpa [Nat.ble_eq] using hle
      omega
    rw [Nat.beq_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hgt1 : 1 < q := by omega
      set r := q.minFac
      have hrp : r.Prime := Nat.minFac_prime hgt1.ne'
      have hr_dvd : r ∣ q := Nat.minFac_dvd q
      have hr_sq : r * r ≤ q := by simpa [sq] using Nat.minFac_sq_le_self hgt1.le hnp
      have hr_lt : r < 787 := by nlinarith
      have hr_mem : r ∈ primesLE773 := List.contains_iff_mem.mp ((primesLE773_complete hr_lt).mpr hrp)
      have hr_P : r ∣ P773 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp (List.all_eq_true.mp p773_dvd_ok r hr_mem))
      exact hrp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hr_dvd hr_P)
    · intro hqp
      rcases hqp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q P773) with h1 | hq
      · exact h1
      · exfalso
        have hqp_dvd : q ∣ primesLE773.prod := by
          rw [p773_prod_eq]; exact hq ▸ Nat.gcd_dvd_right q P773
        have hmax_le : ∀ p ∈ primesLE773, p ≤ 773 := by decide +kernel
        refine not_dvd_list_prod hqp (fun p hp hdiv => ?_) hqp_dvd
        have hp_pr : p.Prime := prime_of_checkTrialSmall (List.all_eq_true.mp p773_all_prime_ok p hp)
        have hle_pq := Nat.le_of_dvd hp_pr.pos hdiv
        have hp773 := hmax_le p hp
        omega

end FastPrimality773

section AtanhAndLogs

noncomputable def atanhRem (N : ℕ) (x : ℝ) : ℝ :=
  Real.log ((1 + x) / (1 - x)) - 2 * ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)

lemma hasDerivAt_atanhRem (N : ℕ) {x : ℝ} (hgt : -1 < x) (hlt : x < 1) :
    HasDerivAt (atanhRem N) (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have h1s : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
    simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1p.ne'
  have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    have hsub : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (0 - 1) x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    simpa [neg_div, one_div] using hsub.log h1m.ne'
  have hev : (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y)) =ᶠ[nhds x] (fun y : ℝ => Real.log ((1 + y) / (1 - y))) := by
    filter_upwards [Ioo_mem_nhds hgt hlt] with y hy
    rw [Real.log_div (by linarith [hy.1]) (by linarith [hy.2])]
  have hd_log : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (1 / (1 + x) - (-1 / (1 - x))) x :=
    (hd1.sub hd2).congr_of_eventuallyEq hev.symm
  have hd_sum : ∀ M : ℕ, HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range M, y ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      (∑ j ∈ Finset.range M, x ^ (2 * j)) x := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact hasDerivAt_const x (0 : ℝ)
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      have hp := (hasDerivAt_pow (2 * k + 1) x).div_const (2 * (k : ℝ) + 1)
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hval_k : (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k + 1 - 1)) / (2 * (k : ℝ) + 1) = x ^ (2 * k) := by
        simp only [Nat.add_sub_cancel]
        have hc : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        rw [hc]
        exact mul_div_cancel_left₀ (x ^ (2 * k)) hne
      have hp' : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (x ^ (2 * k)) x := by
        simpa only [hval_k] using! hp
      have hadd := ih.add hp'
      simpa only [Pi.add_apply] using! hadd
  have hd_tot := hd_log.sub ((hd_sum N).const_mul 2)
  have hderiv_eq : (1 / (1 + x) - (-1 / (1 - x))) - 2 * (∑ j ∈ Finset.range N, x ^ (2 * j)) =
      2 * x ^ (2 * N) / (1 - x ^ 2) := by
    have hgeom : (∑ j ∈ Finset.range N, (x ^ 2) ^ j) * (x ^ 2 - 1) = (x ^ 2) ^ N - 1 := geom_sum_mul (x ^ 2) N
    have hsum_eq : (∑ j ∈ Finset.range N, x ^ (2 * j)) = ∑ j ∈ Finset.range N, (x ^ 2) ^ j :=
      Finset.sum_congr rfl fun j _ => pow_mul x 2 j
    rw [hsum_eq]
    have hpow2 : (x ^ 2) ^ N = x ^ (2 * N) := (pow_mul x 2 N).symm
    rw [hpow2] at hgeom
    have hlog_simp : 1 / (1 + x) - (-1 / (1 - x)) = 2 / (1 - x ^ 2) := by
      field_simp [h1p.ne', h1m.ne', h1s]; ring
    rw [hlog_simp, sub_eq_iff_eq_add, div_eq_iff h1s]
    have hmul : 2 * ((∑ j ∈ Finset.range N, (x ^ 2) ^ j) * (x ^ 2 - 1)) = 2 * (x ^ (2 * N) - 1) :=
      congrArg (fun z : ℝ => 2 * z) hgeom
    have hring : 2 * ((∑ j ∈ Finset.range N, (x ^ 2) ^ j) * (x ^ 2 - 1)) =
        - (2 * (∑ j ∈ Finset.range N, (x ^ 2) ^ j) * (1 - x ^ 2)) := by ring
    have hadd_mul : (2 * x ^ (2 * N) / (1 - x ^ 2) + 2 * ∑ j ∈ Finset.range N, (x ^ 2) ^ j) * (1 - x ^ 2) =
        2 * x ^ (2 * N) + 2 * (∑ j ∈ Finset.range N, (x ^ 2) ^ j) * (1 - x ^ 2) := by
      rw [add_mul, div_mul_cancel₀ _ h1s]
    linarith [hmul, hring, hadd_mul]
  simpa only [atanhRem, Pi.sub_apply, hderiv_eq] using! hd_tot

lemma atanhRem_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) :
    0 ≤ atanhRem N u ∧ atanhRem N u ≤ (9 / 4 : ℝ) * u ^ (2 * N + 1) := by
  have h0 : atanhRem N 0 = 0 := by
    unfold atanhRem
    have hs0 : (∑ j ∈ Finset.range N, (0 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [zero_pow (by omega : 2 * j + 1 ≠ 0), zero_div]
    rw [hs0]; norm_num
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp [h0]
  · have hcont : ContinuousOn (atanhRem N) (Icc 0 u) := fun y hy =>
      (hasDerivAt_atanhRem N (by linarith [hy.1]) (by linarith [hy.2, hu3])).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc0, hcu⟩, hslope⟩ := exists_hasDerivAt_eq_slope (atanhRem N)
      (fun y : ℝ => 2 * y ^ (2 * N) / (1 - y ^ 2)) hupos hcont
      (fun y hy => hasDerivAt_atanhRem N (by linarith [hy.1]) (by linarith [hy.2, hu3]))
    rw [h0, sub_zero, sub_zero, eq_div_iff hupos.ne'] at hslope
    have hc3 : c ≤ 1 / 3 := hcu.le.trans hu3
    have hc1m : 8 / 9 ≤ 1 - c ^ 2 := by nlinarith
    have hc1m_pos : 0 < 1 - c ^ 2 := by linarith
    refine ⟨?_, ?_⟩
    · rw [← hslope]; positivity
    · have hfrac : 2 / (1 - c ^ 2) ≤ 9 / 4 := by rw [div_le_iff₀ hc1m_pos]; linarith
      have hcpow : c ^ (2 * N) ≤ u ^ (2 * N) := pow_le_pow_left₀ hc0.le hcu.le (2 * N)
      have hprod : 2 * c ^ (2 * N) / (1 - c ^ 2) ≤ (9 / 4 : ℝ) * u ^ (2 * N) := by
        calc 2 * c ^ (2 * N) / (1 - c ^ 2)
            = (2 / (1 - c ^ 2)) * c ^ (2 * N) := by ring
          _ ≤ (9 / 4 : ℝ) * u ^ (2 * N) := mul_le_mul hfrac hcpow (by positivity) (by norm_num)
      calc atanhRem N u
          = (2 * c ^ (2 * N) / (1 - c ^ 2)) * u := hslope.symm
        _ ≤ ((9 / 4 : ℝ) * u ^ (2 * N)) * u := mul_le_mul_of_nonneg_right hprod hupos.le
        _ = (9 / 4 : ℝ) * u ^ (2 * N + 1) := by rw [pow_succ]; ring

lemma log2_bounds :
    (LOG2_LO : ℝ) / SCALE ≤ Real.log 2 ∧ Real.log 2 ≤ (LOG2_HI : ℝ) / SCALE := by
  have hb := atanhRem_bounds 12 (u := (1 / 3 : ℝ)) (by norm_num) (le_rfl)
  have heq : ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) = (2 : ℝ) := by norm_num
  unfold atanhRem at hb
  rw [heq] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num [LOG2_LO, LOG2_HI, SCALE] at hb ⊢
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

def harmSumSteps : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => harmSumSteps k (acc + SCALE / (k + 1))

lemma harmSumSteps_eq (n acc : ℕ) : harmSumSteps n acc = acc + ∑ i ∈ Finset.range n, (SCALE / (i + 1)) := by
  induction n generalizing acc with
  | zero => simp [harmSumSteps]
  | succ k ih =>
    rw [harmSumSteps, ih, Finset.sum_range_succ]
    omega

noncomputable def emShiftSeq (m : ℕ) : ℝ :=
  Real.eulerMascheroniSeq m + 1 / (2 * ((m : ℝ) + 1))

lemma emShiftSeq_lt_succ {m : ℕ} (hm : 1 ≤ m) : emShiftSeq m < emShiftSeq (m + 1) := by
  unfold emShiftSeq Real.eulerMascheroniSeq
  rw [harmonic_succ]
  push_cast
  set x : ℝ := (m : ℝ) + 1
  have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_le_succ hm
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  set y : ℝ := 2 * x + 1
  have hy5 : (5 : ℝ) ≤ y := by dsimp [y]; linarith
  have hy_pos : 0 < y := by linarith
  set v : ℝ := 1 / y
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv3 : v ≤ 1 / 3 := by
    dsimp [v]; rw [div_le_iff₀ hy_pos]; linarith
  have hlog_eq : Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) = Real.log ((1 + v) / (1 - v)) := by
    have h1 : (m : ℝ) + 1 = x := rfl
    rw [h1, ← Real.log_div hx1_pos.ne' hx_pos.ne']
    congr 1
    dsimp [v, y]
    field_simp [hx_pos.ne', hy_pos.ne', (show 2 * x ≠ 0 by positivity)]
    ring
  have hat := (atanhRem_bounds 2 hv0 hv3).2
  unfold atanhRem at hat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hat
  have hlog_ub : Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) ≤
      2 * (v + v ^ 3 / 3) + (9 / 4 : ℝ) * v ^ 5 := by
    rw [hlog_eq]; norm_num at hat ⊢; linarith
  suffices hrat : 2 * (v + v ^ 3 / 3) + (9 / 4 : ℝ) * v ^ 5 <
      x⁻¹ + (1 / (2 * (x + 1)) - 1 / (2 * x)) by
    linarith
  have hpoly : 0 < 4 * y ^ 4 - (19 / 4 : ℝ) * y ^ 2 + 27 / 4 := by
    nlinarith [sq_nonneg (y ^ 2 - 25), show 25 ≤ y ^ 2 by nlinarith]
  have hden_pos : 0 < 12 * x * (x + 1) * y ^ 5 := by positivity
  have hident : (x⁻¹ + (1 / (2 * (x + 1)) - 1 / (2 * x)) - (2 * (v + v ^ 3 / 3) + (9 / 4 : ℝ) * v ^ 5)) *
      (12 * x * (x + 1) * y ^ 5) = 4 * y ^ 4 - (19 / 4 : ℝ) * y ^ 2 + 27 / 4 := by
    dsimp [v, y]
    field_simp [hx_pos.ne', hx1_pos.ne', hy_pos.ne']
    ring
  nlinarith

lemma emShiftSeq_le_add (m d : ℕ) (hm : 1 ≤ m) : emShiftSeq m ≤ emShiftSeq (m + d) := by
  induction d with
  | zero => simp
  | succ k ih => exact ih.trans (emShiftSeq_lt_succ (by omega)).le

set_option maxRecDepth 100000 in
lemma gamma_gt_lo : (GAMMA_LO : ℝ) / SCALE < eulerMascheroniConstant := by
  have hval0 : harmSumSteps 2047 0 = H2047_LO := by decide +kernel
  have hval : (∑ i ∈ Finset.range 2047, (SCALE / (i + 1))) = H2047_LO := by
    rw [harmSumSteps_eq 2047 0, zero_add] at hval0; exact hval0
  have hsum_le : (H2047_LO : ℝ) / SCALE ≤ (harmonic 2047 : ℝ) := by
    rw [← hval, harmonic, Rat.cast_sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hmul : ((SCALE / (i + 1) : ℕ) : ℝ) * ((i : ℝ) + 1) ≤ (SCALE : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self SCALE (i + 1)
    rw [div_le_iff₀ scale_pos_real]
    have hcast : ((((i + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) = ((i : ℝ) + 1)⁻¹ := by push_cast; rfl
    rw [hcast]
    calc ((SCALE / (i + 1) : ℕ) : ℝ)
        = (((SCALE / (i + 1) : ℕ) : ℝ) * ((i : ℝ) + 1)) * ((i : ℝ) + 1)⁻¹ := by field_simp [hpos.ne']
      _ ≤ (SCALE : ℝ) * ((i : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)
      _ = ((i : ℝ) + 1)⁻¹ * (SCALE : ℝ) := by ring
  have htend_inv : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * ((m : ℝ) + 1))) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h1
    have h3 : Tendsto (fun m : ℕ => (2 * ((m : ℝ) + 1))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h2
    simpa only [one_div] using h3
  have htend : Tendsto emShiftSeq atTop (nhds eulerMascheroniConstant) := by
    unfold emShiftSeq
    have h4 := Real.tendsto_eulerMascheroniSeq.add htend_inv
    simpa only [add_zero] using h4
  have htend_shift : Tendsto (fun d : ℕ => emShiftSeq (d + 2048)) atTop (nhds eulerMascheroniConstant) :=
    htend.comp (tendsto_add_atTop_nat 2048)
  have h2048_le : emShiftSeq 2048 ≤ eulerMascheroniConstant :=
    ge_of_tendsto' htend_shift (fun d => by simpa only [Nat.add_comm] using emShiftSeq_le_add 2048 d (by decide))
  have h2047_lt : emShiftSeq 2047 < eulerMascheroniConstant :=
    (emShiftSeq_lt_succ (by decide)).trans_le h2048_le
  have hpow11 : Real.log (((2047 : ℕ) : ℝ) + 1) = 11 * Real.log 2 := by
    rw [show ((2047 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hseq' : (harmonic 2047 : ℝ) - 11 * Real.log 2 + 1 / 4096 < eulerMascheroniConstant := by
    unfold emShiftSeq Real.eulerMascheroniSeq at h2047_lt
    have hden4096 : (1 : ℝ) / (2 * (((2047 : ℕ) : ℝ) + 1)) = 1 / 4096 := by norm_num
    rw [hpow11, hden4096] at h2047_lt
    linarith
  have hl2 := log2_bounds.2
  have hgam_le : (GAMMA_LO : ℝ) / SCALE ≤ (H2047_LO : ℝ) / SCALE - 11 * ((LOG2_HI : ℝ) / SCALE) + 1 / 4096 := by
    norm_num [GAMMA_LO, H2047_LO, LOG2_HI, SCALE]
  linarith

def natLog2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if Nat.ble 2 n then natLog2Fuel fuel (n / 2) + 1 else 0

def fastLog2 (qd : ℕ) : ℕ :=
  if Nat.ble qd 18446744073709551615 then natLog2Fuel 64 qd
  else Nat.log2 qd

private lemma natLog2Fuel_self_le (fuel : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ natLog2Fuel fuel n ≤ n := by
  induction fuel generalizing n with
  | zero => simp [natLog2Fuel]; exact hn
  | succ f ih =>
    rw [natLog2Fuel]
    by_cases hb : Nat.ble 2 n = true
    · rw [if_pos hb]
      have h2 : 2 ≤ n := Nat.ble_eq.mp hb
      have ih' := ih (by omega : 1 ≤ n / 2)
      calc 2 ^ (natLog2Fuel f (n / 2) + 1)
          = 2 * 2 ^ natLog2Fuel f (n / 2) := by ring
        _ ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 ih'
        _ ≤ n := Nat.mul_div_le n 2
    · rw [if_neg hb]; simp; exact hn

private lemma lt_natLog2Fuel_self (fuel : ℕ) {n : ℕ} (hn : n < 2 ^ (fuel + 1)) :
    n < 2 ^ (natLog2Fuel fuel n + 1) := by
  induction fuel generalizing n with
  | zero => simp [natLog2Fuel] at hn ⊢; omega
  | succ f ih =>
    rw [natLog2Fuel]
    by_cases hb : Nat.ble 2 n = true
    · rw [if_pos hb]
      have hn2 : n / 2 < 2 ^ (f + 1) := by rw [pow_succ'] at hn; omega
      have ih' := ih hn2
      rw [pow_succ']
      omega
    · rw [if_neg hb]
      have hlt2 : ¬ 2 ≤ n := fun hh => hb (Nat.ble_eq.mpr hh)
      simp; omega

private lemma fastLog2_self_le {qd : ℕ} (hqd : 1 ≤ qd) : 2 ^ fastLog2 qd ≤ qd := by
  unfold fastLog2
  by_cases hb : Nat.ble qd 18446744073709551615 = true
  · rw [if_pos hb]; exact natLog2Fuel_self_le 64 hqd
  · rw [if_neg hb]; exact Nat.log2_self_le (by omega)

private lemma lt_fastLog2_self (qd : ℕ) : qd < 2 ^ (fastLog2 qd + 1) := by
  unfold fastLog2
  by_cases hb : Nat.ble qd 18446744073709551615 = true
  · rw [if_pos hb]
    have hle : qd ≤ 18446744073709551615 := Nat.ble_eq.mp hb
    have h65 : (18446744073709551615 : ℕ) < 2 ^ (64 + 1) := by norm_num
    exact lt_natLog2Fuel_self 64 (lt_of_le_of_lt hle h65)
  · rw [if_neg hb]; exact Nat.lt_log2_self

def atanhLo6 (A B : ℕ) : ℕ :=
  let S2 := 2 * SCALE
  let A2 := A * A
  let B2 := B * B
  let A3 := A2 * A
  let B3 := B2 * B
  let A5 := A3 * A2
  let B5 := B3 * B2
  let A7 := A5 * A2
  let B7 := B5 * B2
  let A9 := A7 * A2
  let B9 := B7 * B2
  let A11 := A9 * A2
  let B11 := B9 * B2
  (S2 * A) / B +
  (S2 * A3) / (3 * B3) +
  (S2 * A5) / (5 * B5) +
  (S2 * A7) / (7 * B7) +
  (S2 * A9) / (9 * B9) +
  (S2 * A11) / (11 * B11)

def atanhHi6 (A B : ℕ) : ℕ :=
  let S2 := 2 * SCALE
  let A2 := A * A
  let B2 := B * B
  let A3 := A2 * A
  let B3 := B2 * B
  let A5 := A3 * A2
  let B5 := B3 * B2
  let A7 := A5 * A2
  let B7 := B5 * B2
  let A9 := A7 * A2
  let B9 := B7 * B2
  let A11 := A9 * A2
  let B11 := B9 * B2
  let A13 := A11 * A2
  let B13 := B11 * B2
  ((S2 * A) / B + 1) +
  ((S2 * A3) / (3 * B3) + 1) +
  ((S2 * A5) / (5 * B5) + 1) +
  ((S2 * A7) / (7 * B7) + 1) +
  ((S2 * A9) / (9 * B9) + 1) +
  ((S2 * A11) / (11 * B11) + 1) +
  ((9 * SCALE * A13) / (4 * B13) + 1)

private lemma atanhLo6_eq_pow (A B : ℕ) : atanhLo6 A B =
    (2 * SCALE * A ^ 1) / (1 * B ^ 1) +
    (2 * SCALE * A ^ 3) / (3 * B ^ 3) +
    (2 * SCALE * A ^ 5) / (5 * B ^ 5) +
    (2 * SCALE * A ^ 7) / (7 * B ^ 7) +
    (2 * SCALE * A ^ 9) / (9 * B ^ 9) +
    (2 * SCALE * A ^ 11) / (11 * B ^ 11) := by
  unfold atanhLo6; dsimp only
  have q1 : (2 * SCALE * A) / B = (2 * SCALE * A ^ 1) / (1 * B ^ 1) := by congr 1 <;> ring
  have q3 : (2 * SCALE * (A * A * A)) / (3 * (B * B * B)) = (2 * SCALE * A ^ 3) / (3 * B ^ 3) := by congr 1 <;> ring
  have q5 : (2 * SCALE * (A * A * A * (A * A))) / (5 * (B * B * B * (B * B))) = (2 * SCALE * A ^ 5) / (5 * B ^ 5) := by congr 1 <;> ring
  have q7 : (2 * SCALE * (A * A * A * (A * A) * (A * A))) / (7 * (B * B * B * (B * B) * (B * B))) = (2 * SCALE * A ^ 7) / (7 * B ^ 7) := by congr 1 <;> ring
  have q9 : (2 * SCALE * (A * A * A * (A * A) * (A * A) * (A * A))) / (9 * (B * B * B * (B * B) * (B * B) * (B * B))) = (2 * SCALE * A ^ 9) / (9 * B ^ 9) := by congr 1 <;> ring
  have q11 : (2 * SCALE * (A * A * A * (A * A) * (A * A) * (A * A) * (A * A))) / (11 * (B * B * B * (B * B) * (B * B) * (B * B) * (B * B))) = (2 * SCALE * A ^ 11) / (11 * B ^ 11) := by congr 1 <;> ring
  rw [q11, q9, q7, q5, q3, q1]

private lemma atanhHi6_eq_pow (A B : ℕ) : atanhHi6 A B =
    ((2 * SCALE * A ^ 1) / (1 * B ^ 1) + 1) +
    ((2 * SCALE * A ^ 3) / (3 * B ^ 3) + 1) +
    ((2 * SCALE * A ^ 5) / (5 * B ^ 5) + 1) +
    ((2 * SCALE * A ^ 7) / (7 * B ^ 7) + 1) +
    ((2 * SCALE * A ^ 9) / (9 * B ^ 9) + 1) +
    ((2 * SCALE * A ^ 11) / (11 * B ^ 11) + 1) +
    ((9 * SCALE * A ^ 13) / (4 * B ^ 13) + 1) := by
  unfold atanhHi6; dsimp only
  have q1 : (2 * SCALE * A) / B = (2 * SCALE * A ^ 1) / (1 * B ^ 1) := by congr 1 <;> ring
  have q3 : (2 * SCALE * (A * A * A)) / (3 * (B * B * B)) = (2 * SCALE * A ^ 3) / (3 * B ^ 3) := by congr 1 <;> ring
  have q5 : (2 * SCALE * (A * A * A * (A * A))) / (5 * (B * B * B * (B * B))) = (2 * SCALE * A ^ 5) / (5 * B ^ 5) := by congr 1 <;> ring
  have q7 : (2 * SCALE * (A * A * A * (A * A) * (A * A))) / (7 * (B * B * B * (B * B) * (B * B))) = (2 * SCALE * A ^ 7) / (7 * B ^ 7) := by congr 1 <;> ring
  have q9 : (2 * SCALE * (A * A * A * (A * A) * (A * A) * (A * A))) / (9 * (B * B * B * (B * B) * (B * B) * (B * B))) = (2 * SCALE * A ^ 9) / (9 * B ^ 9) := by congr 1 <;> ring
  have q11 : (2 * SCALE * (A * A * A * (A * A) * (A * A) * (A * A) * (A * A))) / (11 * (B * B * B * (B * B) * (B * B) * (B * B) * (B * B))) = (2 * SCALE * A ^ 11) / (11 * B ^ 11) := by congr 1 <;> ring
  have q13 : (9 * SCALE * (A * A * A * (A * A) * (A * A) * (A * A) * (A * A) * (A * A))) / (4 * (B * B * B * (B * B) * (B * B) * (B * B) * (B * B) * (B * B))) = (9 * SCALE * A ^ 13) / (4 * B ^ 13) := by congr 1 <;> ring
  rw [q13, q11, q9, q7, q5, q3, q1]

def logLo (num den : ℕ) : ℕ :=
  let k := fastLog2 (num / den)
  let Q := den * (1 <<< k)
  k * LOG2_LO + atanhLo6 (num - Q) (num + Q)

def logHi (num den : ℕ) : ℕ :=
  let k := fastLog2 (num / den)
  let Q := den * (1 <<< k)
  k * LOG2_HI + atanhHi6 (num - Q) (num + Q)

private lemma nat_div_cast_le (X Y : ℕ) : ((X / Y : ℕ) : ℝ) ≤ (X : ℝ) / (Y : ℝ) := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  · have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
    rw [le_div_iff₀ hYR]
    exact_mod_cast Nat.div_mul_le_self X Y

private lemma nat_cast_div_le_succ (X : ℕ) {Y : ℕ} (hY : 0 < Y) :
    (X : ℝ) / (Y : ℝ) ≤ ((X / Y + 1 : ℕ) : ℝ) := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [div_le_iff₀ hYR]
  have hlt : X < (X / Y + 1) * Y := by
    have h1 := Nat.div_add_mod X Y
    have h2 := Nat.mod_lt X hY
    nlinarith
  exact_mod_cast hlt.le

private lemma term_eq_u (A B m : ℕ) (hB : 0 < B) (hm : 0 < m) :
    ((2 * SCALE * A ^ m : ℕ) : ℝ) / ((m * B ^ m : ℕ) : ℝ) =
      (SCALE : ℝ) * (2 * ((A : ℝ) / B) ^ m / m) := by
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  rw [div_pow]
  field_simp [hBR, hmR]

lemma logLo_sound {num den : ℕ} (hden : 0 < den) (hle : den ≤ num) :
    (logLo num den : ℝ) / SCALE ≤ Real.log ((num : ℝ) / den) := by
  set qd := num / den
  have hqd : 1 ≤ qd := Nat.div_pos hle hden
  set k := fastLog2 qd
  set Q := den * (1 <<< k)
  have hsh : (1 <<< k) = 2 ^ k := Nat.one_shiftLeft k
  have hQ_pow : Q = den * 2 ^ k := by dsimp [Q]; rw [hsh]
  have hk_le : 2 ^ k ≤ qd := fastLog2_self_le hqd
  have hk_lt : qd < 2 ^ (k + 1) := lt_fastLog2_self qd
  have hQ_pos : 0 < Q := by rw [hQ_pow]; exact mul_pos hden (pow_pos (by decide) k)
  have hQ_le : Q ≤ num := by rw [hQ_pow]; exact (Nat.mul_le_mul_left den hk_le).trans (Nat.mul_div_le num den)
  have hnum_lt : num < 2 * Q := by
    have hlt2 : num < 2 ^ (k + 1) * den := (Nat.div_lt_iff_lt_mul hden).mp hk_lt
    calc num < (2 ^ k * 2) * den := by simpa [pow_succ] using hlt2
      _ = 2 * Q := by rw [hQ_pow]; ring
  set A := num - Q
  set B := num + Q
  have hB_pos : 0 < B := by omega
  have h3A : 3 * A < B := by omega
  set u : ℝ := (A : ℝ) / B
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hu0 : 0 ≤ u := by positivity
  have hu3 : u ≤ 1 / 3 := by
    dsimp [u]; rw [div_le_iff₀ hBR]
    have : (3 * A : ℝ) ≤ B := by exact_mod_cast h3A.le
    linarith
  have hrat : (1 + u) / (1 - u) = (num : ℝ) / Q := by
    have h1 : 1 + u = ((B : ℝ) + A) / B := by dsimp [u]; field_simp [hBR.ne']
    have h2 : 1 - u = ((B : ℝ) - A) / B := by dsimp [u]; field_simp [hBR.ne']
    have hBA1 : (B : ℝ) + A = 2 * (num : ℝ) := by exact_mod_cast (show B + A = 2 * num by omega)
    have hBA2 : (B : ℝ) - A = 2 * (Q : ℝ) := by
      have hR : (A : ℝ) + 2 * Q = B := by exact_mod_cast (show A + 2 * Q = B by omega)
      linarith
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    rw [h1, h2, hBA1, hBA2]; field_simp [hBR.ne', hQR]
  have hsplit_log : Real.log ((num : ℝ) / den) = (k : ℝ) * Real.log 2 + Real.log ((1 + u) / (1 - u)) := by
    have hnumR : (0 : ℝ) < num := by exact_mod_cast (lt_of_lt_of_le hden hle)
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    have hmul : (num : ℝ) / den = (2 : ℝ) ^ k * ((num : ℝ) / Q) := by
      have hQd : (Q : ℝ) = (den : ℝ) * (2 : ℝ) ^ k := by rw [hQ_pow]; push_cast; rfl
      rw [hQd]; field_simp [hdenR.ne']
    rw [hrat, hmul, Real.log_mul (by positivity) (div_pos hnumR hQR).ne', Real.log_pow]
  have hat := (atanhRem_bounds 6 hu0 hu3).1
  unfold atanhRem at hat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hat
  have ht1 := (nat_div_cast_le (2 * SCALE * A ^ 1) (1 * B ^ 1)).trans_eq (term_eq_u A B 1 hB_pos (by decide))
  have ht3 := (nat_div_cast_le (2 * SCALE * A ^ 3) (3 * B ^ 3)).trans_eq (term_eq_u A B 3 hB_pos (by decide))
  have ht5 := (nat_div_cast_le (2 * SCALE * A ^ 5) (5 * B ^ 5)).trans_eq (term_eq_u A B 5 hB_pos (by decide))
  have ht7 := (nat_div_cast_le (2 * SCALE * A ^ 7) (7 * B ^ 7)).trans_eq (term_eq_u A B 7 hB_pos (by decide))
  have ht9 := (nat_div_cast_le (2 * SCALE * A ^ 9) (9 * B ^ 9)).trans_eq (term_eq_u A B 9 hB_pos (by decide))
  have ht11 := (nat_div_cast_le (2 * SCALE * A ^ 11) (11 * B ^ 11)).trans_eq (term_eq_u A B 11 hB_pos (by decide))
  have hat_lo : (atanhLo6 A B : ℝ) ≤ (SCALE : ℝ) * Real.log ((1 + u) / (1 - u)) := by
    rw [atanhLo6_eq_pow]
    have hu_def : ((A : ℝ) / B) = u := rfl
    rw [hu_def] at ht1 ht3 ht5 ht7 ht9 ht11
    have hhat' : 2 * (u ^ 1 / 1 + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11) ≤
        Real.log ((1 + u) / (1 - u)) := by
      norm_num at hat ⊢; linarith
    have hmul_hat := mul_le_mul_of_nonneg_left hhat' scale_nn_real
    push_cast at ht1 ht3 ht5 ht7 ht9 ht11 ⊢
    linarith
  have hk_lo : ((k * LOG2_LO : ℕ) : ℝ) ≤ (SCALE : ℝ) * ((k : ℝ) * Real.log 2) := by
    have hl2 : (LOG2_LO : ℝ) ≤ Real.log 2 * SCALE := (div_le_iff₀ scale_pos_real).mp log2_bounds.1
    calc ((k * LOG2_LO : ℕ) : ℝ)
        = (k : ℝ) * LOG2_LO := by push_cast; ring
      _ ≤ (k : ℝ) * (Real.log 2 * SCALE) := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg k)
      _ = (SCALE : ℝ) * ((k : ℝ) * Real.log 2) := by ring
  rw [hsplit_log, div_le_iff₀ scale_pos_real]
  have hdef : logLo num den = k * LOG2_LO + atanhLo6 A B := rfl
  rw [hdef]
  push_cast at hk_lo ⊢
  linarith

lemma logHi_sound {num den : ℕ} (hden : 0 < den) (hle : den ≤ num) :
    Real.log ((num : ℝ) / den) ≤ (logHi num den : ℝ) / SCALE := by
  set qd := num / den
  have hqd : 1 ≤ qd := Nat.div_pos hle hden
  set k := fastLog2 qd
  set Q := den * (1 <<< k)
  have hsh : (1 <<< k) = 2 ^ k := Nat.one_shiftLeft k
  have hQ_pow : Q = den * 2 ^ k := by dsimp [Q]; rw [hsh]
  have hk_le : 2 ^ k ≤ qd := fastLog2_self_le hqd
  have hk_lt : qd < 2 ^ (k + 1) := lt_fastLog2_self qd
  have hQ_pos : 0 < Q := by rw [hQ_pow]; exact mul_pos hden (pow_pos (by decide) k)
  have hQ_le : Q ≤ num := by rw [hQ_pow]; exact (Nat.mul_le_mul_left den hk_le).trans (Nat.mul_div_le num den)
  have hnum_lt : num < 2 * Q := by
    have hlt2 : num < 2 ^ (k + 1) * den := (Nat.div_lt_iff_lt_mul hden).mp hk_lt
    calc num < (2 ^ k * 2) * den := by simpa [pow_succ] using hlt2
      _ = 2 * Q := by rw [hQ_pow]; ring
  set A := num - Q
  set B := num + Q
  have hB_pos : 0 < B := by omega
  have h3A : 3 * A < B := by omega
  set u : ℝ := (A : ℝ) / B
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hu0 : 0 ≤ u := by positivity
  have hu3 : u ≤ 1 / 3 := by
    dsimp [u]; rw [div_le_iff₀ hBR]
    have : (3 * A : ℝ) ≤ B := by exact_mod_cast h3A.le
    linarith
  have hrat : (1 + u) / (1 - u) = (num : ℝ) / Q := by
    have h1 : 1 + u = ((B : ℝ) + A) / B := by dsimp [u]; field_simp [hBR.ne']
    have h2 : 1 - u = ((B : ℝ) - A) / B := by dsimp [u]; field_simp [hBR.ne']
    have hBA1 : (B : ℝ) + A = 2 * (num : ℝ) := by exact_mod_cast (show B + A = 2 * num by omega)
    have hBA2 : (B : ℝ) - A = 2 * (Q : ℝ) := by
      have hR : (A : ℝ) + 2 * Q = B := by exact_mod_cast (show A + 2 * Q = B by omega)
      linarith
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    rw [h1, h2, hBA1, hBA2]; field_simp [hBR.ne', hQR]
  have hsplit_log : Real.log ((num : ℝ) / den) = (k : ℝ) * Real.log 2 + Real.log ((1 + u) / (1 - u)) := by
    have hnumR : (0 : ℝ) < num := by exact_mod_cast (lt_of_lt_of_le hden hle)
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    have hmul : (num : ℝ) / den = (2 : ℝ) ^ k * ((num : ℝ) / Q) := by
      have hQd : (Q : ℝ) = (den : ℝ) * (2 : ℝ) ^ k := by rw [hQ_pow]; push_cast; rfl
      rw [hQd]; field_simp [hdenR.ne']
    rw [hrat, hmul, Real.log_mul (by positivity) (div_pos hnumR hQR).ne', Real.log_pow]
  have hat := (atanhRem_bounds 6 hu0 hu3).2
  unfold atanhRem at hat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hat
  have ht1 := (term_eq_u A B 1 hB_pos (by decide)).symm.trans_le (nat_cast_div_le_succ _ (mul_pos (by decide) (pow_pos hB_pos 1)))
  have ht3 := (term_eq_u A B 3 hB_pos (by decide)).symm.trans_le (nat_cast_div_le_succ _ (mul_pos (by decide) (pow_pos hB_pos 3)))
  have ht5 := (term_eq_u A B 5 hB_pos (by decide)).symm.trans_le (nat_cast_div_le_succ _ (mul_pos (by decide) (pow_pos hB_pos 5)))
  have ht7 := (term_eq_u A B 7 hB_pos (by decide)).symm.trans_le (nat_cast_div_le_succ _ (mul_pos (by decide) (pow_pos hB_pos 7)))
  have ht9 := (term_eq_u A B 9 hB_pos (by decide)).symm.trans_le (nat_cast_div_le_succ _ (mul_pos (by decide) (pow_pos hB_pos 9)))
  have ht11 := (term_eq_u A B 11 hB_pos (by decide)).symm.trans_le (nat_cast_div_le_succ _ (mul_pos (by decide) (pow_pos hB_pos 11)))
  have hrem_eq : ((9 * SCALE * A ^ 13 : ℕ) : ℝ) / ((4 * B ^ 13 : ℕ) : ℝ) = (SCALE : ℝ) * ((9 / 4 : ℝ) * u ^ 13) := by
    dsimp [u]; push_cast; rw [div_pow]; field_simp [hBR.ne']
  have ht13 := hrem_eq.symm.trans_le (nat_cast_div_le_succ _ (mul_pos (by decide) (pow_pos hB_pos 13)))
  have hat_hi : (SCALE : ℝ) * Real.log ((1 + u) / (1 - u)) ≤ (atanhHi6 A B : ℝ) := by
    rw [atanhHi6_eq_pow]
    have hu_def : ((A : ℝ) / B) = u := rfl
    rw [hu_def] at ht1 ht3 ht5 ht7 ht9 ht11
    have hhat' : Real.log ((1 + u) / (1 - u)) ≤
        2 * (u ^ 1 / 1 + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11) + (9 / 4 : ℝ) * u ^ 13 := by
      norm_num at hat ⊢; linarith
    have hmul_hat := mul_le_mul_of_nonneg_left hhat' scale_nn_real
    push_cast at ht1 ht3 ht5 ht7 ht9 ht11 ht13 ⊢
    linarith
  have hk_hi : (SCALE : ℝ) * ((k : ℝ) * Real.log 2) ≤ ((k * LOG2_HI : ℕ) : ℝ) := by
    have hl2 : Real.log 2 * SCALE ≤ (LOG2_HI : ℝ) := (le_div_iff₀ scale_pos_real).mp log2_bounds.2
    calc (SCALE : ℝ) * ((k : ℝ) * Real.log 2)
        = (k : ℝ) * (Real.log 2 * SCALE) := by ring
      _ ≤ (k : ℝ) * LOG2_HI := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg k)
      _ = ((k * LOG2_HI : ℕ) : ℝ) := by push_cast; ring
  rw [hsplit_log, le_div_iff₀ scale_pos_real]
  have hdef : logHi num den = k * LOG2_HI + atanhHi6 A B := rfl
  rw [hdef]
  push_cast at hk_hi ⊢
  linarith

end AtanhAndLogs

section StreamingMertensVerifier

private lemma primesLE_succ (m : ℕ) :
    Nat.primesLE (m + 1) = if (m + 1).Prime then insert (m + 1) (Nat.primesLE m) else Nat.primesLE m := by
  split_ifs with hp
  · ext p
    simp only [Finset.mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpp⟩
      by_cases heq : p = m + 1
      · exact Or.inl heq
      · exact Or.inr ⟨by omega, hpp⟩
    · rintro (rfl | ⟨hle, hpp⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨by omega, hpp⟩
  · ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpp⟩
      by_cases heq : p = m + 1
      · subst heq; exact absurd hpp hp
      · exact ⟨by omega, hpp⟩
    · rintro ⟨hle, hpp⟩
      exact ⟨by omega, hpp⟩

def mtExact (n : ℕ) : ℕ × ℕ :=
  (∑ p ∈ Nat.primesLE n, logHi p (p - 1), ∑ p ∈ Nat.primesLE n, logLo p 1)

def runMTSteps : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, 0, m, t => (m, t)
  | cur, k + 1, m, t =>
    if isPrime773 cur then runMTSteps (cur + 1) k (m + logHi cur (cur - 1)) (t + logLo cur 1)
    else runMTSteps (cur + 1) k m t

lemma mtExact_succ {n : ℕ} (hn : n + 1 < 619369) :
    mtExact (n + 1) =
      if isPrime773 (n + 1) then ((mtExact n).1 + logHi (n + 1) n, (mtExact n).2 + logLo (n + 1) 1)
      else mtExact n := by
  have hiff := isPrime773_iff hn
  by_cases hp : (n + 1).Prime
  · have hb : isPrime773 (n + 1) = true := hiff.mpr hp
    have hnot : n + 1 ∉ Nat.primesLE n := by rw [Nat.mem_primesLE]; omega
    simp only [mtExact, primesLE_succ, if_pos hp, hb, ↓reduceIte, Finset.sum_insert hnot, Nat.add_sub_cancel, Prod.mk.injEq]
    omega
  · have hb : isPrime773 (n + 1) = false := Bool.eq_false_iff.mpr (mt hiff.mp hp)
    simp [mtExact, primesLE_succ, hp, hb]

lemma runMTSteps_eq_mtExact (n cnt : ℕ) (hhi : n + cnt < 619369) :
    runMTSteps (n + 1) cnt (mtExact n).1 (mtExact n).2 = mtExact (n + cnt) := by
  induction cnt generalizing n with
  | zero => simp [runMTSteps]
  | succ k ih =>
    rw [runMTSteps]
    have hs := mtExact_succ (n := n) (by omega)
    have hadd : n + 1 + k = n + (k + 1) := by omega
    by_cases hb : isPrime773 (n + 1) = true
    · rw [if_pos hb]
      rw [if_pos hb] at hs
      have h1 : (mtExact n).1 + logHi (n + 1) (n + 1 - 1) = (mtExact (n + 1)).1 := by rw [hs]; simp
      have h2 : (mtExact n).2 + logLo (n + 1) 1 = (mtExact (n + 1)).2 := by rw [hs]
      rw [h1, h2, ih (n + 1) (by omega), hadd]
    · rw [if_neg hb]
      rw [if_neg hb] at hs
      have h1 : (mtExact n).1 = (mtExact (n + 1)).1 := by rw [hs]
      have h2 : (mtExact n).2 = (mtExact (n + 1)).2 := by rw [hs]
      rw [h1, h2, ih (n + 1) (by omega), hadd]

def checkBox4Core (Ha mHb tHa lHa lLogHa lHb : ℕ) : Bool :=
  let Hb := Ha + 8
  let diff := Hb * SCALE - tHa
  let lhsHi := mHb + (SCALE / Ha + 1) + ((diff * SCALE) / (Ha * lHa) + 1)
  let s1 := (670000 + (Hb * 1000000) / 670000) / 2
  let sqNum := s1 * s1 + Hb * 1000000
  let sqDen := 2000 * s1
  let rhsLo := GAMMA_LO + lLogHa + (113 * sqDen * SCALE * SCALE) / (50 * sqNum * lHb)
  Nat.ble SCALE lHa && natBlt lhsHi rhsLo

def checkBox4 (Ha mHb tHa : ℕ) : Bool :=
  let lHa := logLo Ha 1
  checkBox4Core Ha mHb tHa lHa (logLo lHa SCALE) (logHi (Ha + 8) 1)

def verifyWinSteps : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | _, 0, m, t => some (m, t)
  | Ha, k + 1, m, t =>
    let nt := runMTSteps (Ha + 1) 8 m t
    if checkBox4 Ha nt.1 t then verifyWinSteps (Ha + 8) k nt.1 nt.2
    else none

lemma verifyWinSteps_end_eq {Ha cnt mAcc tAcc mEnd tEnd : ℕ}
    (hhi : Ha + 8 * cnt < 619369)
    (hmt : mtExact Ha = (mAcc, tAcc))
    (hver : verifyWinSteps Ha cnt mAcc tAcc = some (mEnd, tEnd)) :
    mtExact (Ha + 8 * cnt) = (mEnd, tEnd) := by
  induction cnt generalizing Ha mAcc tAcc with
  | zero =>
    simp only [verifyWinSteps, Option.some.injEq] at hver
    simpa using hmt.trans hver
  | succ k ih =>
    unfold verifyWinSteps at hver
    dsimp only at hver
    split_ifs at hver with hok
    have hm1 : mAcc = (mtExact Ha).1 := by rw [hmt]
    have ht1 : tAcc = (mtExact Ha).2 := by rw [hmt]
    have hstep : runMTSteps (Ha + 1) 8 mAcc tAcc = mtExact (Ha + 8) := by
      rw [hm1, ht1]; exact runMTSteps_eq_mtExact Ha 8 (by omega)
    have hmt4 : mtExact (Ha + 8) = ((runMTSteps (Ha + 1) 8 mAcc tAcc).1, (runMTSteps (Ha + 1) 8 mAcc tAcc).2) := by
      rw [hstep]
    have hres := ih (Ha := Ha + 8) (by omega) hmt4 hver
    rwa [show Ha + 8 + 8 * k = Ha + 8 * (k + 1) by omega] at hres

lemma verifyWinSteps_step_ok {Ha cnt mAcc tAcc mEnd tEnd : ℕ}
    (hhi : Ha + 8 * cnt < 619369)
    (hmt : mtExact Ha = (mAcc, tAcc))
    (hver : verifyWinSteps Ha cnt mAcc tAcc = some (mEnd, tEnd))
    (j : ℕ) (hj : j < cnt) :
    checkBox4 (Ha + 8 * j) (mtExact (Ha + 8 * j + 8)).1 (mtExact (Ha + 8 * j)).2 = true := by
  induction cnt generalizing Ha mAcc tAcc j with
  | zero => omega
  | succ k ih =>
    unfold verifyWinSteps at hver
    dsimp only at hver
    split_ifs at hver with hok
    have hm1 : mAcc = (mtExact Ha).1 := by rw [hmt]
    have ht1 : tAcc = (mtExact Ha).2 := by rw [hmt]
    have hstep : runMTSteps (Ha + 1) 8 mAcc tAcc = mtExact (Ha + 8) := by
      rw [hm1, ht1]; exact runMTSteps_eq_mtExact Ha 8 (by omega)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [Nat.mul_zero, Nat.add_zero]
      rwa [hstep, ht1] at hok
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      have hmt4 : mtExact (Ha + 8) = ((runMTSteps (Ha + 1) 8 mAcc tAcc).1, (runMTSteps (Ha + 1) 8 mAcc tAcc).2) := by
        rw [hstep]
      have hrec := ih (Ha := Ha + 8) (by omega) hmt4 hver j' (by omega)
      simpa [show Ha + 8 + 8 * j' = Ha + 8 * (j' + 1) by omega] using hrec

lemma neg_log_one_sub_inv_eq {p : ℕ} (hp : p.Prime) :
    -Real.log (1 - 1 / (p : ℝ)) = Real.log ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub hp.one_le)
  have hsub : 1 - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    rw [hcast]; field_simp [hp_pos.ne']
  rw [hsub, ← Real.log_inv]
  congr 1
  field_simp [hp_pos.ne', hp1_pos.ne']

private lemma rad_rew_ident (sqNum sqDen lHb sc : ℕ)
    (hN : (sqNum : ℝ) ≠ 0) (hD : (sqDen : ℝ) ≠ 0) (hL : (lHb : ℝ) ≠ 0) (hS : (sc : ℝ) ≠ 0) :
    (113 / 50 : ℝ) * (((sqNum : ℝ) / sqDen) * ((lHb : ℝ) / sc))⁻¹ =
      (((113 * sqDen * sc * sc : ℕ) : ℝ) / ((50 * sqNum * lHb : ℕ) : ℝ)) / sc := by
  push_cast
  field_simp [hN, hD, hL, hS]

private lemma add3_div_ident (a b c sc : ℕ) :
    ((a + b + c : ℕ) : ℝ) / sc = (a : ℝ) / sc + (b : ℝ) / sc + (c : ℝ) / sc := by
  push_cast; ring

lemma box4Core_real_sound {K mHb tK lK lLogK lHb : ℕ} {H : ℝ}
    (hK_lo : 300000 ≤ K)
    (hbox : checkBox4Core K mHb tK lK lLogK lHb = true)
    (hmHb_eq : (mtExact (K + 8)).1 = mHb)
    (htK_eq : (mtExact K).2 = tK)
    (hlK_sound0 : (lK : ℝ) / SCALE ≤ Real.log (K : ℝ))
    (hlLogK_sound0 : SCALE ≤ lK → (lLogK : ℝ) / SCALE ≤ Real.log ((lK : ℝ) / SCALE))
    (hlHb_sound0 : Real.log ((K + 8 : ℕ) : ℝ) ≤ (lHb : ℝ) / SCALE)
    (hfl_lo : K ≤ ⌊H⌋₊)
    (hfl_hi : ⌊H⌋₊ < K + 8)
    (hHR_lo : (K : ℝ) ≤ H)
    (hHR_hi : H < ((K + 8 : ℕ) : ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
  unfold checkBox4Core natBlt at hbox
  dsimp only at hbox
  simp only [Bool.and_eq_true, Nat.ble_eq] at hbox
  rcases hbox with ⟨hlK_ge_sc, hlhs_lt_rhs⟩
  set Hb := K + 8
  have hK_gt1_nat : 1 < K := lt_of_lt_of_le (by norm_num : 1 < 300000) hK_lo
  have hK_pos_nat : 0 < K := Nat.zero_lt_of_lt hK_gt1_nat
  have hHb_pos_nat : 0 < Hb := Nat.add_pos_right K (by decide)
  set diff := Hb * SCALE - tK
  set lhsHi := mHb + (SCALE / K + 1) + ((diff * SCALE) / (K * lK) + 1)
  set s1 := (670000 + (Hb * 1000000) / 670000) / 2
  set sqNum := s1 * s1 + Hb * 1000000
  set sqDen := 2000 * s1
  set rhsLo := GAMMA_LO + lLogK + (113 * sqDen * SCALE * SCALE) / (50 * sqNum * lHb)
  have hKR_pos : (0 : ℝ) < K := by exact_mod_cast hK_pos_nat
  have hKR_gt1 : (1 : ℝ) < K := by exact_mod_cast hK_gt1_nat
  have hH_pos : 0 < H := lt_of_lt_of_le hKR_pos hHR_lo
  have hH_gt1 : 1 < H := lt_of_lt_of_le hKR_gt1 hHR_lo
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hKR_gt1
  have hlogH_pos : 0 < Real.log H := Real.log_pos hH_gt1
  have hHb_pos : (0 : ℝ) < Hb := by exact_mod_cast hHb_pos_nat
  have hsc_pos_nat : 0 < SCALE := by unfold SCALE; norm_num
  have hlK_pos : 0 < lK := lt_of_lt_of_le hsc_pos_nat hlK_ge_sc
  have hlK_sound : (lK : ℝ) / SCALE ≤ Real.log (K : ℝ) := hlK_sound0
  have hlK_le_logH : (lK : ℝ) / SCALE ≤ Real.log H :=
    hlK_sound.trans (Real.log_le_log hKR_pos hHR_lo)
  have hlHb_sound : Real.log (Hb : ℝ) ≤ (lHb : ℝ) / SCALE := hlHb_sound0
  have hlogH_le_lHb : Real.log H ≤ (lHb : ℝ) / SCALE :=
    (Real.log_le_log hH_pos hHR_hi.le).trans hlHb_sound
  have hlHb_pos_R : (0 : ℝ) < lHb := by
    have : 0 < (lHb : ℝ) / SCALE := lt_of_lt_of_le hlogH_pos hlogH_le_lHb
    exact (div_pos_iff_of_pos_right scale_pos_real).mp this
  -- 1. Mertens upper bound on primesLE ⌊H⌋₊
  have hmert_le : (∑ p ∈ Nat.primesLE ⌊H⌋₊, -Real.log (1 - 1 / (p : ℝ))) ≤ (mHb : ℝ) / SCALE := by
    have hsub : Nat.primesLE ⌊H⌋₊ ⊆ Nat.primesLE Hb := Nat.primesLE_mono (by omega)
    have h1 : (∑ p ∈ Nat.primesLE ⌊H⌋₊, -Real.log (1 - 1 / (p : ℝ))) ≤
        ∑ p ∈ Nat.primesLE Hb, -Real.log (1 - 1 / (p : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      have hpp := (Nat.mem_primesLE.mp hp).2
      rw [neg_log_one_sub_inv_eq hpp]
      refine Real.log_nonneg ?_
      have hp2 := hpp.two_le
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
      rw [one_le_div hp1_pos]
      exact_mod_cast (show p - 1 ≤ p by omega)
    have h2 : (∑ p ∈ Nat.primesLE Hb, -Real.log (1 - 1 / (p : ℝ))) ≤
        (∑ p ∈ Nat.primesLE Hb, (logHi p (p - 1) : ℝ) / SCALE) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := (Nat.mem_primesLE.mp hp).2
      have hp2 := hpp.two_le
      rw [neg_log_one_sub_inv_eq hpp]
      exact logHi_sound (by omega) (by omega)
    rw [← Finset.sum_div] at h2
    have hcast : (∑ p ∈ Nat.primesLE Hb, (logHi p (p - 1) : ℝ)) = (mHb : ℝ) := by
      rw [← hmHb_eq]; dsimp [mtExact]; push_cast; rfl
    rw [hcast] at h2
    exact h1.trans h2
  -- 2. Theta lower bound on primesLE ⌊H⌋₊
  have hthet_ge : (tK : ℝ) / SCALE ≤ ∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ) := by
    have hsub : Nat.primesLE K ⊆ Nat.primesLE ⌊H⌋₊ := Nat.primesLE_mono hfl_lo
    have h1 : (∑ p ∈ Nat.primesLE K, (logLo p 1 : ℝ) / SCALE) ≤ ∑ p ∈ Nat.primesLE K, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := (Nat.mem_primesLE.mp hp).2
      simpa using logLo_sound (num := p) (den := 1) (by decide) hpp.one_le
    have h2 : (∑ p ∈ Nat.primesLE K, Real.log (p : ℝ)) ≤ ∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    rw [← Finset.sum_div] at h1
    have hcast : (∑ p ∈ Nat.primesLE K, (logLo p 1 : ℝ)) = (tK : ℝ) := by
      rw [← htK_eq]; dsimp [mtExact]; push_cast; rfl
    rw [hcast] at h1
    exact h1.trans h2
  -- 3. Combine -theta / (H log H) + H / (H log H)
  have hlKR_pos : (0 : ℝ) < lK := by exact_mod_cast hlK_pos
  have hdiffR_nn : 0 ≤ (diff : ℝ) / SCALE := div_nonneg (Nat.cast_nonneg diff) scale_nn_real
  have hHL_pos : 0 < H * Real.log H := mul_pos hH_pos hlogH_pos
  have htail_le :
      -((∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ)) / (H * Real.log H)) + H / (H * Real.log H) ≤
        (((diff * SCALE) / (K * lK) + 1 : ℕ) : ℝ) / SCALE := by
    have hcomb : -((∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ)) / (H * Real.log H)) + H / (H * Real.log H) =
        (H - ∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ)) / (H * Real.log H) := by ring
    rw [hcomb]
    have hnum_le : H - ∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ) ≤ (diff : ℝ) / SCALE := by
      have hnat : Hb * SCALE ≤ diff + tK := le_tsub_add
      have hR : (Hb : ℝ) * SCALE ≤ (diff : ℝ) + (tK : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hdiv : (Hb : ℝ) - (tK : ℝ) / SCALE ≤ (diff : ℝ) / SCALE := by
        rw [le_div_iff₀ scale_pos_real, sub_mul, div_mul_cancel₀ _ scale_pos_real.ne']
        linarith only [hR]
      linarith only [hHR_hi, hthet_ge, hdiv]
    have hden_ge : (K : ℝ) * ((lK : ℝ) / SCALE) ≤ H * Real.log H :=
      mul_le_mul hHR_lo hlK_le_logH (div_nonneg hlKR_pos.le scale_nn_real) hH_pos.le
    have hden_lo_pos : 0 < (K : ℝ) * ((lK : ℝ) / SCALE) :=
      mul_pos hKR_pos (div_pos hlKR_pos scale_pos_real)
    have hfrac1 : (H - ∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ)) / (H * Real.log H) ≤
        ((diff : ℝ) / SCALE) / ((K : ℝ) * ((lK : ℝ) / SCALE)) := by
      have hstep1 : (H - ∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ)) / (H * Real.log H) ≤
          ((diff : ℝ) / SCALE) / (H * Real.log H) :=
        div_le_div_of_nonneg_right hnum_le hHL_pos.le
      have hstep2 : ((diff : ℝ) / SCALE) / (H * Real.log H) ≤
          ((diff : ℝ) / SCALE) / ((K : ℝ) * ((lK : ℝ) / SCALE)) :=
        div_le_div_of_nonneg_left hdiffR_nn hden_lo_pos hden_ge
      exact hstep1.trans hstep2
    have hsimp_d : ((diff : ℝ) / SCALE) / ((K : ℝ) * ((lK : ℝ) / SCALE)) =
        (((diff * SCALE : ℕ) : ℝ) / ((K * lK : ℕ) : ℝ)) / SCALE := by
      push_cast
      have hKlK_ne : (K : ℝ) * (lK : ℝ) ≠ 0 := mul_ne_zero hKR_pos.ne' hlKR_pos.ne'
      field_simp [scale_pos_real.ne', hKlK_ne]
    have hsucc := div_le_div_of_nonneg_right
      (nat_cast_div_le_succ (diff * SCALE) (mul_pos hK_pos_nat hlK_pos)) scale_nn_real
    exact hfrac1.trans (hsimp_d.trans_le hsucc)
  -- 4. 1 / ⌊H⌋₊ upper bound
  have hinv_fl : 1 / (⌊H⌋₊ : ℝ) ≤ ((SCALE / K + 1 : ℕ) : ℝ) / SCALE := by
    have h1 : 1 / (⌊H⌋₊ : ℝ) ≤ 1 / (K : ℝ) :=
      one_div_le_one_div_of_le hKR_pos (by exact_mod_cast hfl_lo)
    have h2 : 1 / (K : ℝ) = ((SCALE : ℝ) / (K : ℝ)) / SCALE := by
      field_simp [scale_pos_real.ne', hKR_pos.ne']
    have h3 := div_le_div_of_nonneg_right (nat_cast_div_le_succ SCALE hK_pos_nat) scale_nn_real
    exact h1.trans (h2.trans_le h3)
  -- 5. log(log H) lower bound
  have hloglog_ge : (lLogK : ℝ) / SCALE ≤ Real.log (Real.log H) := by
    have h1 := hlLogK_sound0 hlK_ge_sc
    exact h1.trans (Real.log_le_log (div_pos hlKR_pos scale_pos_real) hlK_le_logH)
  -- 6. Radical (113/50) * H^(-1/2) * (log H)⁻¹ lower bound
  have hs1_ge : 335000 ≤ s1 :=
    (by norm_num : 335000 = 670000 / 2).trans_le (Nat.div_le_div_right (Nat.le_add_right 670000 _))
  have hs1_pos : 0 < s1 := lt_of_lt_of_le (by norm_num : 0 < 335000) hs1_ge
  have hsqDen_pos : 0 < sqDen := mul_pos (by norm_num : 0 < 2000) hs1_pos
  have hsqNum_pos : 0 < sqNum := Nat.add_pos_left (mul_pos hs1_pos hs1_pos) _
  have hsqrt_le : Real.sqrt H ≤ (sqNum : ℝ) / sqDen := by
    have hsH : Real.sqrt H ≤ Real.sqrt (Hb : ℝ) := Real.sqrt_le_sqrt hHR_hi.le
    have hsq_hb : (Real.sqrt (Hb : ℝ)) ^ 2 = (Hb : ℝ) := Real.sq_sqrt hHb_pos.le
    have hamgm : 2000 * (s1 : ℝ) * Real.sqrt (Hb : ℝ) ≤ (s1 : ℝ) ^ 2 + (Hb : ℝ) * 1000000 := by
      nlinarith [sq_nonneg ((s1 : ℝ) - 1000 * Real.sqrt (Hb : ℝ)), hsq_hb]
    have hdenR : (0 : ℝ) < sqDen := by exact_mod_cast hsqDen_pos
    have h2 : Real.sqrt (Hb : ℝ) ≤ (sqNum : ℝ) / sqDen := by
      rw [le_div_iff₀ hdenR]
      have hN : (sqNum : ℝ) = (s1 : ℝ) ^ 2 + (Hb : ℝ) * 1000000 := by dsimp [sqNum]; push_cast; ring
      have hD : (sqDen : ℝ) = 2000 * (s1 : ℝ) := by dsimp [sqDen]; push_cast; ring
      rw [hN, hD]; linarith
    exact hsH.trans h2
  have hrad_ge : (((113 * sqDen * SCALE * SCALE) / (50 * sqNum * lHb) : ℕ) : ℝ) / SCALE ≤
      (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
    have hrpow : H ^ (-(1 / 2 : ℝ)) = (Real.sqrt H)⁻¹ := by
      rw [Real.rpow_neg hH_pos.le, Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have hprod_pos : 0 < Real.sqrt H * Real.log H := mul_pos hsqH_pos hlogH_pos
    have hprod_le : Real.sqrt H * Real.log H ≤ ((sqNum : ℝ) / sqDen) * ((lHb : ℝ) / SCALE) :=
      mul_le_mul hsqrt_le hlogH_le_lHb hlogH_pos.le
        (div_nonneg (Nat.cast_nonneg sqNum) (Nat.cast_nonneg sqDen))
    have hinv_ge : (((sqNum : ℝ) / sqDen) * ((lHb : ℝ) / SCALE))⁻¹ ≤ (Real.sqrt H * Real.log H)⁻¹ :=
      inv_anti₀ hprod_pos hprod_le
    have hmul_inv : (113 / 50 : ℝ) * (((sqNum : ℝ) / sqDen) * ((lHb : ℝ) / SCALE))⁻¹ ≤
        (113 / 50 : ℝ) * (Real.sqrt H * Real.log H)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_ge (by norm_num)
    have hrew_rhs : (113 / 50 : ℝ) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) =
        (113 / 50 : ℝ) * (Real.sqrt H * Real.log H)⁻¹ := by rw [mul_inv_rev, mul_comm (Real.log H)⁻¹]
    have hrew_lhs : (113 / 50 : ℝ) * (((sqNum : ℝ) / sqDen) * ((lHb : ℝ) / SCALE))⁻¹ =
        (((113 * sqDen * SCALE * SCALE : ℕ) : ℝ) / ((50 * sqNum * lHb : ℕ) : ℝ)) / SCALE :=
      rad_rew_ident sqNum sqDen lHb SCALE
        (Nat.cast_ne_zero.mpr hsqNum_pos.ne') (Nat.cast_ne_zero.mpr hsqDen_pos.ne')
        hlHb_pos_R.ne' scale_pos_real.ne'
    have hdiv_le := div_le_div_of_nonneg_right
      (nat_div_cast_le (113 * sqDen * SCALE * SCALE) (50 * sqNum * lHb)) scale_nn_real
    rw [hrew_rhs]
    exact hdiv_le.trans (hrew_lhs.symm.trans_le hmul_inv)
  -- 7. Final assembly
  have hsum_split : (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) =
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, -Real.log (1 - 1 / (p : ℝ))) -
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ)) / (H * Real.log H) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hsum_split]
  have hlhs_tot :
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, -Real.log (1 - 1 / (p : ℝ))) -
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, Real.log (p : ℝ)) / (H * Real.log H) +
        1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) ≤ (lhsHi : ℝ) / SCALE := by
    have hcast_lhs : (lhsHi : ℝ) / SCALE =
        (mHb : ℝ) / SCALE + ((SCALE / K + 1 : ℕ) : ℝ) / SCALE +
          (((diff * SCALE) / (K * lK) + 1 : ℕ) : ℝ) / SCALE :=
      add3_div_ident mHb (SCALE / K + 1) ((diff * SCALE) / (K * lK) + 1) SCALE
    rw [hcast_lhs]
    linarith only [hmert_le, htail_le, hinv_fl]
  have hrhs_tot : (rhsLo : ℝ) / SCALE <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
    have hcast_rhs : (rhsLo : ℝ) / SCALE =
        (GAMMA_LO : ℝ) / SCALE + (lLogK : ℝ) / SCALE +
          (((113 * sqDen * SCALE * SCALE) / (50 * sqNum * lHb) : ℕ) : ℝ) / SCALE :=
      add3_div_ident GAMMA_LO lLogK ((113 * sqDen * SCALE * SCALE) / (50 * sqNum * lHb)) SCALE
    rw [hcast_rhs]
    linarith only [gamma_gt_lo, hloglog_ge, hrad_ge]
  have hlt_sc : (lhsHi : ℝ) / SCALE ≤ (rhsLo : ℝ) / SCALE := by
    refine div_le_div_of_nonneg_right ?_ scale_nn_real
    exact (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_succ_le hlhs_lt_rhs)
  exact (hlhs_tot.trans hlt_sc).trans_lt hrhs_tot

lemma box4_real_sound {K : ℕ} {H : ℝ}
    (hK_lo : 300000 ≤ K)
    (_hK_hi : K + 8 < 619369)
    (hbox : checkBox4 K (mtExact (K + 8)).1 (mtExact K).2 = true)
    (hfl_lo : K ≤ ⌊H⌋₊)
    (hfl_hi : ⌊H⌋₊ < K + 8)
    (hHR_lo : (K : ℝ) ≤ H)
    (hHR_hi : H < ((K + 8 : ℕ) : ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  have hK_ge1 : 1 ≤ K := (lt_of_lt_of_le (by norm_num : 1 < 300000) hK_lo).le
  box4Core_real_sound hK_lo hbox rfl rfl
    (by simpa using logLo_sound (num := K) (den := 1) (by decide) hK_ge1)
    (fun hge => logLo_sound (by unfold SCALE; norm_num : 0 < SCALE) hge)
    (by simpa using logHi_sound (num := K + 8) (den := 1) (by decide) (Nat.succ_le_of_lt (Nat.add_pos_right K (by decide : 0 < 8))))
    hfl_lo hfl_hi hHR_lo hHR_hi

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_0 : runMTSteps 1 10000 0 0 = (2798773500475, 9895991368591493) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_1 : runMTSteps 10001 10000 2798773500475 9895991368591493 = (2870650392662, 19805309604731159) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_2 : runMTSteps 20001 10000 2870650392662 19805309604731159 = (2910621930817, 29750341721918776) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_3 : runMTSteps 30001 10000 2910621930817 29750341721918776 = (2938210900235, 39769713387580600) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_4 : runMTSteps 40001 10000 2938210900235 39769713387580600 = (2958967953155, 49732018366557534) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_5 : runMTSteps 50001 10000 2958967953155 49732018366557534 = (2975809143523, 59816575250378340) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_6 : runMTSteps 60001 10000 2975809143523 59816575250378340 = (2989349814895, 69545412257629773) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_7 : runMTSteps 70001 10000 2989349814895 69545412257629773 = (3001404118289, 79669201851665317) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_8 : runMTSteps 80001 10000 3001404118289 79669201851665317 = (3011725056877, 89611398559668193) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_9 : runMTSteps 90001 10000 3011725056877 89611398559668193 = (3020990293546, 99685389201476151) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_10 : runMTSteps 100001 10000 3020990293546 99685389201476151 = (3029195358833, 109639827312354746) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_11 : runMTSteps 110001 10000 3029195358833 109639827312354746 = (3036571947711, 119521268238154819) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_12 : runMTSteps 120001 10000 3036571947711 119521268238154819 = (3043441260400, 129590385793728329) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_13 : runMTSteps 130001 10000 3043441260400 129590385793728329 = (3049747272900, 139643160829007677) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_14 : runMTSteps 140001 10000 3049747272900 139643160829007677 = (3055527746060, 149602367539973376) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_15 : runMTSteps 150001 10000 3055527746060 149602367539973376 = (3060918868515, 159581129214096916) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_16 : runMTSteps 160001 10000 3060918868515 159581129214096916 = (3065854675013, 169360003015024892) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_17 : runMTSteps 170001 10000 3065854675013 169360003015024892 = (3070683157054, 179561438594345821) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_18 : runMTSteps 180001 10000 3070683157054 179561438594345821 = (3075157843799, 189603799949538456) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_19 : runMTSteps 190001 10000 3075157843799 189603799949538456 = (3079332512457, 199518965057845818) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_20 : runMTSteps 200001 10000 3079332512457 199518965057845818 = (3083346142363, 209585176062093383) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_21 : runMTSteps 210001 10000 3083346142363 209585176062093383 = (3087118040249, 219543074487892903) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_22 : runMTSteps 220001 10000 3087118040249 219543074487892903 = (3090757313025, 229636547103333573) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_23 : runMTSteps 230001 10000 3090757313025 229636547103333573 = (3094093971855, 239332490931997652) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_24 : runMTSteps 240001 10000 3094093971855 239332490931997652 = (3097453455296, 249545095978092758) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_25 : runMTSteps 250001 10000 3097453455296 249545095978092758 = (3100563443663, 259417173834555190) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_26 : runMTSteps 260001 10000 3100563443663 259417173834555190 = (3103600739054, 269469765617969422) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_27 : runMTSteps 270001 10000 3103600739054 269469765617969422 = (3106474377971, 279363937133998061) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_28 : runMTSteps 280001 10000 3106474377971 279363937133998061 = (3109254353266, 289311402247562944) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_29 : runMTSteps 290001 10000 3109254353266 289311402247562944 = (3111875376224, 299046967536021661) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_30 : runMTSteps 300001 10000 3111875376224 299046967536021661 = (3114508945628, 309187104979080225) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_31 : runMTSteps 310001 10000 3114508945628 309187104979080225 = (3117073570545, 319416829896112162) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_32 : runMTSteps 320001 10000 3117073570545 319416829896112162 = (3119523031367, 329519287535748088) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_33 : runMTSteps 330001 10000 3119523031367 329519287535748088 = (3121846047527, 339416735536550522) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_34 : runMTSteps 340001 10000 3121846047527 339416735536550522 = (3124150543640, 349553998757900939) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_35 : runMTSteps 350001 10000 3124150543640 349553998757900939 = (3126348105120, 359522193664551172) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_36 : runMTSteps 360001 10000 3126348105120 359522193664551172 = (3128444279186, 369319969830075470) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_37 : runMTSteps 370001 10000 3128444279186 369319969830075470 = (3130518745707, 379305452655114797) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_38 : runMTSteps 380001 10000 3130518745707 379305452655114797 = (3132510864517, 389169897180622582) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_39 : runMTSteps 390001 10000 3132510864517 389169897180622582 = (3134518865611, 399388867641293305) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_40 : runMTSteps 400001 10000 3134518865611 399388867641293305 = (3136380150986, 409124447720738782) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_41 : runMTSteps 410001 10000 3136380150986 409124447720738782 = (3138249961894, 419162860268759226) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_42 : runMTSteps 420001 10000 3138249961894 419162860268759226 = (3140066334078, 429167923188896894) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_43 : runMTSteps 430001 10000 3140066334078 429167923188896894 = (3141857519913, 439281613239418547) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_44 : runMTSteps 440001 10000 3141857519913 439281613239418547 = (3143577077221, 449230889079912073) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_45 : runMTSteps 450001 10000 3143577077221 449230889079912073 = (3145230234101, 459027816728219116) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_46 : runMTSteps 460001 10000 3145230234101 459027816728219116 = (3146875278763, 469010980070176209) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_47 : runMTSteps 470001 10000 3146875278763 469010980070176209 = (3148521884858, 479232436732146775) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_48 : runMTSteps 480001 10000 3148521884858 479232436732146775 = (3150090965738, 489195388761451016) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem mt_init_49 : runMTSteps 490001 10000 3150090965738 489195388761451016 = (3151650544122, 499318119469360285) := by decide +kernel

lemma mt_at_wlo : mtExact 500000 = (3151650544122, 499318119469360285) := by
  have hmt_0 : mtExact 0 = (0, 0) := by
    have hem : Nat.primesLE 0 = ∅ := by ext p; simp
    simp [mtExact, hem]
  have hmt_1 : mtExact 10000 = (2798773500475, 9895991368591493) := by
    have hc := mt_init_0
    have heq := runMTSteps_eq_mtExact 0 10000 (by norm_num)
    rw [show (0 : ℕ) + 1 = 1 by norm_num, show (0 : ℕ) + 10000 = 10000 by norm_num, hmt_0] at heq
    exact heq.symm.trans hc
  have hmt_2 : mtExact 20000 = (2870650392662, 19805309604731159) := by
    have hc := mt_init_1
    have heq := runMTSteps_eq_mtExact 10000 10000 (by norm_num)
    rw [show (10000 : ℕ) + 1 = 10001 by norm_num, show (10000 : ℕ) + 10000 = 20000 by norm_num, hmt_1] at heq
    exact heq.symm.trans hc
  have hmt_3 : mtExact 30000 = (2910621930817, 29750341721918776) := by
    have hc := mt_init_2
    have heq := runMTSteps_eq_mtExact 20000 10000 (by norm_num)
    rw [show (20000 : ℕ) + 1 = 20001 by norm_num, show (20000 : ℕ) + 10000 = 30000 by norm_num, hmt_2] at heq
    exact heq.symm.trans hc
  have hmt_4 : mtExact 40000 = (2938210900235, 39769713387580600) := by
    have hc := mt_init_3
    have heq := runMTSteps_eq_mtExact 30000 10000 (by norm_num)
    rw [show (30000 : ℕ) + 1 = 30001 by norm_num, show (30000 : ℕ) + 10000 = 40000 by norm_num, hmt_3] at heq
    exact heq.symm.trans hc
  have hmt_5 : mtExact 50000 = (2958967953155, 49732018366557534) := by
    have hc := mt_init_4
    have heq := runMTSteps_eq_mtExact 40000 10000 (by norm_num)
    rw [show (40000 : ℕ) + 1 = 40001 by norm_num, show (40000 : ℕ) + 10000 = 50000 by norm_num, hmt_4] at heq
    exact heq.symm.trans hc
  have hmt_6 : mtExact 60000 = (2975809143523, 59816575250378340) := by
    have hc := mt_init_5
    have heq := runMTSteps_eq_mtExact 50000 10000 (by norm_num)
    rw [show (50000 : ℕ) + 1 = 50001 by norm_num, show (50000 : ℕ) + 10000 = 60000 by norm_num, hmt_5] at heq
    exact heq.symm.trans hc
  have hmt_7 : mtExact 70000 = (2989349814895, 69545412257629773) := by
    have hc := mt_init_6
    have heq := runMTSteps_eq_mtExact 60000 10000 (by norm_num)
    rw [show (60000 : ℕ) + 1 = 60001 by norm_num, show (60000 : ℕ) + 10000 = 70000 by norm_num, hmt_6] at heq
    exact heq.symm.trans hc
  have hmt_8 : mtExact 80000 = (3001404118289, 79669201851665317) := by
    have hc := mt_init_7
    have heq := runMTSteps_eq_mtExact 70000 10000 (by norm_num)
    rw [show (70000 : ℕ) + 1 = 70001 by norm_num, show (70000 : ℕ) + 10000 = 80000 by norm_num, hmt_7] at heq
    exact heq.symm.trans hc
  have hmt_9 : mtExact 90000 = (3011725056877, 89611398559668193) := by
    have hc := mt_init_8
    have heq := runMTSteps_eq_mtExact 80000 10000 (by norm_num)
    rw [show (80000 : ℕ) + 1 = 80001 by norm_num, show (80000 : ℕ) + 10000 = 90000 by norm_num, hmt_8] at heq
    exact heq.symm.trans hc
  have hmt_10 : mtExact 100000 = (3020990293546, 99685389201476151) := by
    have hc := mt_init_9
    have heq := runMTSteps_eq_mtExact 90000 10000 (by norm_num)
    rw [show (90000 : ℕ) + 1 = 90001 by norm_num, show (90000 : ℕ) + 10000 = 100000 by norm_num, hmt_9] at heq
    exact heq.symm.trans hc
  have hmt_11 : mtExact 110000 = (3029195358833, 109639827312354746) := by
    have hc := mt_init_10
    have heq := runMTSteps_eq_mtExact 100000 10000 (by norm_num)
    rw [show (100000 : ℕ) + 1 = 100001 by norm_num, show (100000 : ℕ) + 10000 = 110000 by norm_num, hmt_10] at heq
    exact heq.symm.trans hc
  have hmt_12 : mtExact 120000 = (3036571947711, 119521268238154819) := by
    have hc := mt_init_11
    have heq := runMTSteps_eq_mtExact 110000 10000 (by norm_num)
    rw [show (110000 : ℕ) + 1 = 110001 by norm_num, show (110000 : ℕ) + 10000 = 120000 by norm_num, hmt_11] at heq
    exact heq.symm.trans hc
  have hmt_13 : mtExact 130000 = (3043441260400, 129590385793728329) := by
    have hc := mt_init_12
    have heq := runMTSteps_eq_mtExact 120000 10000 (by norm_num)
    rw [show (120000 : ℕ) + 1 = 120001 by norm_num, show (120000 : ℕ) + 10000 = 130000 by norm_num, hmt_12] at heq
    exact heq.symm.trans hc
  have hmt_14 : mtExact 140000 = (3049747272900, 139643160829007677) := by
    have hc := mt_init_13
    have heq := runMTSteps_eq_mtExact 130000 10000 (by norm_num)
    rw [show (130000 : ℕ) + 1 = 130001 by norm_num, show (130000 : ℕ) + 10000 = 140000 by norm_num, hmt_13] at heq
    exact heq.symm.trans hc
  have hmt_15 : mtExact 150000 = (3055527746060, 149602367539973376) := by
    have hc := mt_init_14
    have heq := runMTSteps_eq_mtExact 140000 10000 (by norm_num)
    rw [show (140000 : ℕ) + 1 = 140001 by norm_num, show (140000 : ℕ) + 10000 = 150000 by norm_num, hmt_14] at heq
    exact heq.symm.trans hc
  have hmt_16 : mtExact 160000 = (3060918868515, 159581129214096916) := by
    have hc := mt_init_15
    have heq := runMTSteps_eq_mtExact 150000 10000 (by norm_num)
    rw [show (150000 : ℕ) + 1 = 150001 by norm_num, show (150000 : ℕ) + 10000 = 160000 by norm_num, hmt_15] at heq
    exact heq.symm.trans hc
  have hmt_17 : mtExact 170000 = (3065854675013, 169360003015024892) := by
    have hc := mt_init_16
    have heq := runMTSteps_eq_mtExact 160000 10000 (by norm_num)
    rw [show (160000 : ℕ) + 1 = 160001 by norm_num, show (160000 : ℕ) + 10000 = 170000 by norm_num, hmt_16] at heq
    exact heq.symm.trans hc
  have hmt_18 : mtExact 180000 = (3070683157054, 179561438594345821) := by
    have hc := mt_init_17
    have heq := runMTSteps_eq_mtExact 170000 10000 (by norm_num)
    rw [show (170000 : ℕ) + 1 = 170001 by norm_num, show (170000 : ℕ) + 10000 = 180000 by norm_num, hmt_17] at heq
    exact heq.symm.trans hc
  have hmt_19 : mtExact 190000 = (3075157843799, 189603799949538456) := by
    have hc := mt_init_18
    have heq := runMTSteps_eq_mtExact 180000 10000 (by norm_num)
    rw [show (180000 : ℕ) + 1 = 180001 by norm_num, show (180000 : ℕ) + 10000 = 190000 by norm_num, hmt_18] at heq
    exact heq.symm.trans hc
  have hmt_20 : mtExact 200000 = (3079332512457, 199518965057845818) := by
    have hc := mt_init_19
    have heq := runMTSteps_eq_mtExact 190000 10000 (by norm_num)
    rw [show (190000 : ℕ) + 1 = 190001 by norm_num, show (190000 : ℕ) + 10000 = 200000 by norm_num, hmt_19] at heq
    exact heq.symm.trans hc
  have hmt_21 : mtExact 210000 = (3083346142363, 209585176062093383) := by
    have hc := mt_init_20
    have heq := runMTSteps_eq_mtExact 200000 10000 (by norm_num)
    rw [show (200000 : ℕ) + 1 = 200001 by norm_num, show (200000 : ℕ) + 10000 = 210000 by norm_num, hmt_20] at heq
    exact heq.symm.trans hc
  have hmt_22 : mtExact 220000 = (3087118040249, 219543074487892903) := by
    have hc := mt_init_21
    have heq := runMTSteps_eq_mtExact 210000 10000 (by norm_num)
    rw [show (210000 : ℕ) + 1 = 210001 by norm_num, show (210000 : ℕ) + 10000 = 220000 by norm_num, hmt_21] at heq
    exact heq.symm.trans hc
  have hmt_23 : mtExact 230000 = (3090757313025, 229636547103333573) := by
    have hc := mt_init_22
    have heq := runMTSteps_eq_mtExact 220000 10000 (by norm_num)
    rw [show (220000 : ℕ) + 1 = 220001 by norm_num, show (220000 : ℕ) + 10000 = 230000 by norm_num, hmt_22] at heq
    exact heq.symm.trans hc
  have hmt_24 : mtExact 240000 = (3094093971855, 239332490931997652) := by
    have hc := mt_init_23
    have heq := runMTSteps_eq_mtExact 230000 10000 (by norm_num)
    rw [show (230000 : ℕ) + 1 = 230001 by norm_num, show (230000 : ℕ) + 10000 = 240000 by norm_num, hmt_23] at heq
    exact heq.symm.trans hc
  have hmt_25 : mtExact 250000 = (3097453455296, 249545095978092758) := by
    have hc := mt_init_24
    have heq := runMTSteps_eq_mtExact 240000 10000 (by norm_num)
    rw [show (240000 : ℕ) + 1 = 240001 by norm_num, show (240000 : ℕ) + 10000 = 250000 by norm_num, hmt_24] at heq
    exact heq.symm.trans hc
  have hmt_26 : mtExact 260000 = (3100563443663, 259417173834555190) := by
    have hc := mt_init_25
    have heq := runMTSteps_eq_mtExact 250000 10000 (by norm_num)
    rw [show (250000 : ℕ) + 1 = 250001 by norm_num, show (250000 : ℕ) + 10000 = 260000 by norm_num, hmt_25] at heq
    exact heq.symm.trans hc
  have hmt_27 : mtExact 270000 = (3103600739054, 269469765617969422) := by
    have hc := mt_init_26
    have heq := runMTSteps_eq_mtExact 260000 10000 (by norm_num)
    rw [show (260000 : ℕ) + 1 = 260001 by norm_num, show (260000 : ℕ) + 10000 = 270000 by norm_num, hmt_26] at heq
    exact heq.symm.trans hc
  have hmt_28 : mtExact 280000 = (3106474377971, 279363937133998061) := by
    have hc := mt_init_27
    have heq := runMTSteps_eq_mtExact 270000 10000 (by norm_num)
    rw [show (270000 : ℕ) + 1 = 270001 by norm_num, show (270000 : ℕ) + 10000 = 280000 by norm_num, hmt_27] at heq
    exact heq.symm.trans hc
  have hmt_29 : mtExact 290000 = (3109254353266, 289311402247562944) := by
    have hc := mt_init_28
    have heq := runMTSteps_eq_mtExact 280000 10000 (by norm_num)
    rw [show (280000 : ℕ) + 1 = 280001 by norm_num, show (280000 : ℕ) + 10000 = 290000 by norm_num, hmt_28] at heq
    exact heq.symm.trans hc
  have hmt_30 : mtExact 300000 = (3111875376224, 299046967536021661) := by
    have hc := mt_init_29
    have heq := runMTSteps_eq_mtExact 290000 10000 (by norm_num)
    rw [show (290000 : ℕ) + 1 = 290001 by norm_num, show (290000 : ℕ) + 10000 = 300000 by norm_num, hmt_29] at heq
    exact heq.symm.trans hc
  have hmt_31 : mtExact 310000 = (3114508945628, 309187104979080225) := by
    have hc := mt_init_30
    have heq := runMTSteps_eq_mtExact 300000 10000 (by norm_num)
    rw [show (300000 : ℕ) + 1 = 300001 by norm_num, show (300000 : ℕ) + 10000 = 310000 by norm_num, hmt_30] at heq
    exact heq.symm.trans hc
  have hmt_32 : mtExact 320000 = (3117073570545, 319416829896112162) := by
    have hc := mt_init_31
    have heq := runMTSteps_eq_mtExact 310000 10000 (by norm_num)
    rw [show (310000 : ℕ) + 1 = 310001 by norm_num, show (310000 : ℕ) + 10000 = 320000 by norm_num, hmt_31] at heq
    exact heq.symm.trans hc
  have hmt_33 : mtExact 330000 = (3119523031367, 329519287535748088) := by
    have hc := mt_init_32
    have heq := runMTSteps_eq_mtExact 320000 10000 (by norm_num)
    rw [show (320000 : ℕ) + 1 = 320001 by norm_num, show (320000 : ℕ) + 10000 = 330000 by norm_num, hmt_32] at heq
    exact heq.symm.trans hc
  have hmt_34 : mtExact 340000 = (3121846047527, 339416735536550522) := by
    have hc := mt_init_33
    have heq := runMTSteps_eq_mtExact 330000 10000 (by norm_num)
    rw [show (330000 : ℕ) + 1 = 330001 by norm_num, show (330000 : ℕ) + 10000 = 340000 by norm_num, hmt_33] at heq
    exact heq.symm.trans hc
  have hmt_35 : mtExact 350000 = (3124150543640, 349553998757900939) := by
    have hc := mt_init_34
    have heq := runMTSteps_eq_mtExact 340000 10000 (by norm_num)
    rw [show (340000 : ℕ) + 1 = 340001 by norm_num, show (340000 : ℕ) + 10000 = 350000 by norm_num, hmt_34] at heq
    exact heq.symm.trans hc
  have hmt_36 : mtExact 360000 = (3126348105120, 359522193664551172) := by
    have hc := mt_init_35
    have heq := runMTSteps_eq_mtExact 350000 10000 (by norm_num)
    rw [show (350000 : ℕ) + 1 = 350001 by norm_num, show (350000 : ℕ) + 10000 = 360000 by norm_num, hmt_35] at heq
    exact heq.symm.trans hc
  have hmt_37 : mtExact 370000 = (3128444279186, 369319969830075470) := by
    have hc := mt_init_36
    have heq := runMTSteps_eq_mtExact 360000 10000 (by norm_num)
    rw [show (360000 : ℕ) + 1 = 360001 by norm_num, show (360000 : ℕ) + 10000 = 370000 by norm_num, hmt_36] at heq
    exact heq.symm.trans hc
  have hmt_38 : mtExact 380000 = (3130518745707, 379305452655114797) := by
    have hc := mt_init_37
    have heq := runMTSteps_eq_mtExact 370000 10000 (by norm_num)
    rw [show (370000 : ℕ) + 1 = 370001 by norm_num, show (370000 : ℕ) + 10000 = 380000 by norm_num, hmt_37] at heq
    exact heq.symm.trans hc
  have hmt_39 : mtExact 390000 = (3132510864517, 389169897180622582) := by
    have hc := mt_init_38
    have heq := runMTSteps_eq_mtExact 380000 10000 (by norm_num)
    rw [show (380000 : ℕ) + 1 = 380001 by norm_num, show (380000 : ℕ) + 10000 = 390000 by norm_num, hmt_38] at heq
    exact heq.symm.trans hc
  have hmt_40 : mtExact 400000 = (3134518865611, 399388867641293305) := by
    have hc := mt_init_39
    have heq := runMTSteps_eq_mtExact 390000 10000 (by norm_num)
    rw [show (390000 : ℕ) + 1 = 390001 by norm_num, show (390000 : ℕ) + 10000 = 400000 by norm_num, hmt_39] at heq
    exact heq.symm.trans hc
  have hmt_41 : mtExact 410000 = (3136380150986, 409124447720738782) := by
    have hc := mt_init_40
    have heq := runMTSteps_eq_mtExact 400000 10000 (by norm_num)
    rw [show (400000 : ℕ) + 1 = 400001 by norm_num, show (400000 : ℕ) + 10000 = 410000 by norm_num, hmt_40] at heq
    exact heq.symm.trans hc
  have hmt_42 : mtExact 420000 = (3138249961894, 419162860268759226) := by
    have hc := mt_init_41
    have heq := runMTSteps_eq_mtExact 410000 10000 (by norm_num)
    rw [show (410000 : ℕ) + 1 = 410001 by norm_num, show (410000 : ℕ) + 10000 = 420000 by norm_num, hmt_41] at heq
    exact heq.symm.trans hc
  have hmt_43 : mtExact 430000 = (3140066334078, 429167923188896894) := by
    have hc := mt_init_42
    have heq := runMTSteps_eq_mtExact 420000 10000 (by norm_num)
    rw [show (420000 : ℕ) + 1 = 420001 by norm_num, show (420000 : ℕ) + 10000 = 430000 by norm_num, hmt_42] at heq
    exact heq.symm.trans hc
  have hmt_44 : mtExact 440000 = (3141857519913, 439281613239418547) := by
    have hc := mt_init_43
    have heq := runMTSteps_eq_mtExact 430000 10000 (by norm_num)
    rw [show (430000 : ℕ) + 1 = 430001 by norm_num, show (430000 : ℕ) + 10000 = 440000 by norm_num, hmt_43] at heq
    exact heq.symm.trans hc
  have hmt_45 : mtExact 450000 = (3143577077221, 449230889079912073) := by
    have hc := mt_init_44
    have heq := runMTSteps_eq_mtExact 440000 10000 (by norm_num)
    rw [show (440000 : ℕ) + 1 = 440001 by norm_num, show (440000 : ℕ) + 10000 = 450000 by norm_num, hmt_44] at heq
    exact heq.symm.trans hc
  have hmt_46 : mtExact 460000 = (3145230234101, 459027816728219116) := by
    have hc := mt_init_45
    have heq := runMTSteps_eq_mtExact 450000 10000 (by norm_num)
    rw [show (450000 : ℕ) + 1 = 450001 by norm_num, show (450000 : ℕ) + 10000 = 460000 by norm_num, hmt_45] at heq
    exact heq.symm.trans hc
  have hmt_47 : mtExact 470000 = (3146875278763, 469010980070176209) := by
    have hc := mt_init_46
    have heq := runMTSteps_eq_mtExact 460000 10000 (by norm_num)
    rw [show (460000 : ℕ) + 1 = 460001 by norm_num, show (460000 : ℕ) + 10000 = 470000 by norm_num, hmt_46] at heq
    exact heq.symm.trans hc
  have hmt_48 : mtExact 480000 = (3148521884858, 479232436732146775) := by
    have hc := mt_init_47
    have heq := runMTSteps_eq_mtExact 470000 10000 (by norm_num)
    rw [show (470000 : ℕ) + 1 = 470001 by norm_num, show (470000 : ℕ) + 10000 = 480000 by norm_num, hmt_47] at heq
    exact heq.symm.trans hc
  have hmt_49 : mtExact 490000 = (3150090965738, 489195388761451016) := by
    have hc := mt_init_48
    have heq := runMTSteps_eq_mtExact 480000 10000 (by norm_num)
    rw [show (480000 : ℕ) + 1 = 480001 by norm_num, show (480000 : ℕ) + 10000 = 490000 by norm_num, hmt_48] at heq
    exact heq.symm.trans hc
  have hmt_50 : mtExact 500000 = (3151650544122, 499318119469360285) := by
    have hc := mt_init_49
    have heq := runMTSteps_eq_mtExact 490000 10000 (by norm_num)
    rw [show (490000 : ℕ) + 1 = 490001 by norm_num, show (490000 : ℕ) + 10000 = 500000 by norm_num, hmt_49] at heq
    exact heq.symm.trans hc
  exact hmt_50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_0 : verifyWinSteps 500000 1000 3151650544122 499318119469360285 = some (3152845013087, 507222575595986583) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_1 : verifyWinSteps 508000 1000 3152845013087 507222575595986583 = some (3154015030245, 515097037217777525) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_2 : verifyWinSteps 516000 1000 3154015030245 515097037217777525 = some (3155219113343, 523336074526406987) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_3 : verifyWinSteps 524000 1000 3155219113343 523336074526406987 = some (3156370781353, 531347527977122505) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_4 : verifyWinSteps 532000 1000 3156370781353 531347527977122505 = some (3157488427178, 539249419744137058) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_5 : verifyWinSteps 540000 1000 3157488427178 539249419744137058 = some (3158582272446, 547107365132011751) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_6 : verifyWinSteps 548000 1000 3158582272446 547107365132011751 = some (3159665822908, 555013592433576355) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_7 : verifyWinSteps 556000 1000 3159665822908 555013592433576355 = some (3160744577653, 563007855653125720) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_8 : verifyWinSteps 564000 1000 3160744577653 563007855653125720 = some (3161813226726, 571050545988862261) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_9 : verifyWinSteps 572000 1000 3161813226726 571050545988862261 = some (3162875758740, 579168019497171183) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_10 : verifyWinSteps 580000 1000 3162875758740 579168019497171183 = some (3163940651874, 587426831965034640) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_11 : verifyWinSteps 588000 1000 3163940651874 587426831965034640 = some (3164938851337, 595282040941348688) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win_chk_12 : verifyWinSteps 596000 500 3164938851337 595282040941348688 = some (3165435522353, 599232533416432287) := by decide +kernel

end StreamingMertensVerifier

end AuxMertensRobinWindow3

open Real Finset AuxMertensRobinWindow3 in
open scoped BigOperators in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1.H3 := by
  intro H hlo hhi
  have hmt_ws_0 : mtExact 500000 = (3151650544122, 499318119469360285) := mt_at_wlo
  have hmt_ws_1 : mtExact 508000 = (3152845013087, 507222575595986583) := by
    have hst := verifyWinSteps_end_eq (Ha := 500000) (cnt := 1000) (by norm_num) hmt_ws_0 win_chk_0
    rwa [show (500000 : ℕ) + 8 * 1000 = 508000 by norm_num] at hst
  have hmt_ws_2 : mtExact 516000 = (3154015030245, 515097037217777525) := by
    have hst := verifyWinSteps_end_eq (Ha := 508000) (cnt := 1000) (by norm_num) hmt_ws_1 win_chk_1
    rwa [show (508000 : ℕ) + 8 * 1000 = 516000 by norm_num] at hst
  have hmt_ws_3 : mtExact 524000 = (3155219113343, 523336074526406987) := by
    have hst := verifyWinSteps_end_eq (Ha := 516000) (cnt := 1000) (by norm_num) hmt_ws_2 win_chk_2
    rwa [show (516000 : ℕ) + 8 * 1000 = 524000 by norm_num] at hst
  have hmt_ws_4 : mtExact 532000 = (3156370781353, 531347527977122505) := by
    have hst := verifyWinSteps_end_eq (Ha := 524000) (cnt := 1000) (by norm_num) hmt_ws_3 win_chk_3
    rwa [show (524000 : ℕ) + 8 * 1000 = 532000 by norm_num] at hst
  have hmt_ws_5 : mtExact 540000 = (3157488427178, 539249419744137058) := by
    have hst := verifyWinSteps_end_eq (Ha := 532000) (cnt := 1000) (by norm_num) hmt_ws_4 win_chk_4
    rwa [show (532000 : ℕ) + 8 * 1000 = 540000 by norm_num] at hst
  have hmt_ws_6 : mtExact 548000 = (3158582272446, 547107365132011751) := by
    have hst := verifyWinSteps_end_eq (Ha := 540000) (cnt := 1000) (by norm_num) hmt_ws_5 win_chk_5
    rwa [show (540000 : ℕ) + 8 * 1000 = 548000 by norm_num] at hst
  have hmt_ws_7 : mtExact 556000 = (3159665822908, 555013592433576355) := by
    have hst := verifyWinSteps_end_eq (Ha := 548000) (cnt := 1000) (by norm_num) hmt_ws_6 win_chk_6
    rwa [show (548000 : ℕ) + 8 * 1000 = 556000 by norm_num] at hst
  have hmt_ws_8 : mtExact 564000 = (3160744577653, 563007855653125720) := by
    have hst := verifyWinSteps_end_eq (Ha := 556000) (cnt := 1000) (by norm_num) hmt_ws_7 win_chk_7
    rwa [show (556000 : ℕ) + 8 * 1000 = 564000 by norm_num] at hst
  have hmt_ws_9 : mtExact 572000 = (3161813226726, 571050545988862261) := by
    have hst := verifyWinSteps_end_eq (Ha := 564000) (cnt := 1000) (by norm_num) hmt_ws_8 win_chk_8
    rwa [show (564000 : ℕ) + 8 * 1000 = 572000 by norm_num] at hst
  have hmt_ws_10 : mtExact 580000 = (3162875758740, 579168019497171183) := by
    have hst := verifyWinSteps_end_eq (Ha := 572000) (cnt := 1000) (by norm_num) hmt_ws_9 win_chk_9
    rwa [show (572000 : ℕ) + 8 * 1000 = 580000 by norm_num] at hst
  have hmt_ws_11 : mtExact 588000 = (3163940651874, 587426831965034640) := by
    have hst := verifyWinSteps_end_eq (Ha := 580000) (cnt := 1000) (by norm_num) hmt_ws_10 win_chk_10
    rwa [show (580000 : ℕ) + 8 * 1000 = 588000 by norm_num] at hst
  have hmt_ws_12 : mtExact 596000 = (3164938851337, 595282040941348688) := by
    have hst := verifyWinSteps_end_eq (Ha := 588000) (cnt := 1000) (by norm_num) hmt_ws_11 win_chk_11
    rwa [show (588000 : ℕ) + 8 * 1000 = 596000 by norm_num] at hst
  have hH_nn : 0 ≤ H := by linarith
  have hfl_lo : 500000 ≤ ⌊H⌋₊ := Nat.le_floor hlo
  have hfl_hi : ⌊H⌋₊ < 600000 := (Nat.floor_lt hH_nn).mpr hhi
  set k := (⌊H⌋₊ - 500000) / 8
  set Ha := 500000 + 8 * k
  have hHa_le_fl : Ha ≤ ⌊H⌋₊ := by omega
  have hfl_lt_Hb : ⌊H⌋₊ < Ha + 8 := by omega
  have hHaR_le : (Ha : ℝ) ≤ H := (by exact_mod_cast hHa_le_fl : (Ha : ℝ) ≤ (⌊H⌋₊ : ℝ)).trans (Nat.floor_le hH_nn)
  have hH_lt_HbR : H < ((Ha + 8 : ℕ) : ℝ) :=
    (Nat.lt_floor_add_one H).trans_le (by exact_mod_cast (show ⌊H⌋₊ + 1 ≤ Ha + 8 by omega))
  by_cases hch_0 : Ha < 508000
  ·
    have hk_lo : 500000 ≤ Ha := by omega
    have hk_hi : Ha < 508000 := by omega
    set j := (Ha - 500000) / 8
    have hj_lt : j < 1000 := by omega
    have hHa_eq : Ha = 500000 + 8 * j := by omega
    have hbox := verifyWinSteps_step_ok (Ha := 500000) (cnt := 1000) (mAcc := 3151650544122) (tAcc := 499318119469360285)
      (by norm_num) hmt_ws_0 win_chk_0 j hj_lt
    rw [← hHa_eq] at hbox
    exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
  ·
    by_cases hch_1 : Ha < 516000
    ·
      have hk_lo : 508000 ≤ Ha := by omega
      have hk_hi : Ha < 516000 := by omega
      set j := (Ha - 508000) / 8
      have hj_lt : j < 1000 := by omega
      have hHa_eq : Ha = 508000 + 8 * j := by omega
      have hbox := verifyWinSteps_step_ok (Ha := 508000) (cnt := 1000) (mAcc := 3152845013087) (tAcc := 507222575595986583)
        (by norm_num) hmt_ws_1 win_chk_1 j hj_lt
      rw [← hHa_eq] at hbox
      exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
    ·
      by_cases hch_2 : Ha < 524000
      ·
        have hk_lo : 516000 ≤ Ha := by omega
        have hk_hi : Ha < 524000 := by omega
        set j := (Ha - 516000) / 8
        have hj_lt : j < 1000 := by omega
        have hHa_eq : Ha = 516000 + 8 * j := by omega
        have hbox := verifyWinSteps_step_ok (Ha := 516000) (cnt := 1000) (mAcc := 3154015030245) (tAcc := 515097037217777525)
          (by norm_num) hmt_ws_2 win_chk_2 j hj_lt
        rw [← hHa_eq] at hbox
        exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
      ·
        by_cases hch_3 : Ha < 532000
        ·
          have hk_lo : 524000 ≤ Ha := by omega
          have hk_hi : Ha < 532000 := by omega
          set j := (Ha - 524000) / 8
          have hj_lt : j < 1000 := by omega
          have hHa_eq : Ha = 524000 + 8 * j := by omega
          have hbox := verifyWinSteps_step_ok (Ha := 524000) (cnt := 1000) (mAcc := 3155219113343) (tAcc := 523336074526406987)
            (by norm_num) hmt_ws_3 win_chk_3 j hj_lt
          rw [← hHa_eq] at hbox
          exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
        ·
          by_cases hch_4 : Ha < 540000
          ·
            have hk_lo : 532000 ≤ Ha := by omega
            have hk_hi : Ha < 540000 := by omega
            set j := (Ha - 532000) / 8
            have hj_lt : j < 1000 := by omega
            have hHa_eq : Ha = 532000 + 8 * j := by omega
            have hbox := verifyWinSteps_step_ok (Ha := 532000) (cnt := 1000) (mAcc := 3156370781353) (tAcc := 531347527977122505)
              (by norm_num) hmt_ws_4 win_chk_4 j hj_lt
            rw [← hHa_eq] at hbox
            exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
          ·
            by_cases hch_5 : Ha < 548000
            ·
              have hk_lo : 540000 ≤ Ha := by omega
              have hk_hi : Ha < 548000 := by omega
              set j := (Ha - 540000) / 8
              have hj_lt : j < 1000 := by omega
              have hHa_eq : Ha = 540000 + 8 * j := by omega
              have hbox := verifyWinSteps_step_ok (Ha := 540000) (cnt := 1000) (mAcc := 3157488427178) (tAcc := 539249419744137058)
                (by norm_num) hmt_ws_5 win_chk_5 j hj_lt
              rw [← hHa_eq] at hbox
              exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
            ·
              by_cases hch_6 : Ha < 556000
              ·
                have hk_lo : 548000 ≤ Ha := by omega
                have hk_hi : Ha < 556000 := by omega
                set j := (Ha - 548000) / 8
                have hj_lt : j < 1000 := by omega
                have hHa_eq : Ha = 548000 + 8 * j := by omega
                have hbox := verifyWinSteps_step_ok (Ha := 548000) (cnt := 1000) (mAcc := 3158582272446) (tAcc := 547107365132011751)
                  (by norm_num) hmt_ws_6 win_chk_6 j hj_lt
                rw [← hHa_eq] at hbox
                exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
              ·
                by_cases hch_7 : Ha < 564000
                ·
                  have hk_lo : 556000 ≤ Ha := by omega
                  have hk_hi : Ha < 564000 := by omega
                  set j := (Ha - 556000) / 8
                  have hj_lt : j < 1000 := by omega
                  have hHa_eq : Ha = 556000 + 8 * j := by omega
                  have hbox := verifyWinSteps_step_ok (Ha := 556000) (cnt := 1000) (mAcc := 3159665822908) (tAcc := 555013592433576355)
                    (by norm_num) hmt_ws_7 win_chk_7 j hj_lt
                  rw [← hHa_eq] at hbox
                  exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
                ·
                  by_cases hch_8 : Ha < 572000
                  ·
                    have hk_lo : 564000 ≤ Ha := by omega
                    have hk_hi : Ha < 572000 := by omega
                    set j := (Ha - 564000) / 8
                    have hj_lt : j < 1000 := by omega
                    have hHa_eq : Ha = 564000 + 8 * j := by omega
                    have hbox := verifyWinSteps_step_ok (Ha := 564000) (cnt := 1000) (mAcc := 3160744577653) (tAcc := 563007855653125720)
                      (by norm_num) hmt_ws_8 win_chk_8 j hj_lt
                    rw [← hHa_eq] at hbox
                    exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
                  ·
                    by_cases hch_9 : Ha < 580000
                    ·
                      have hk_lo : 572000 ≤ Ha := by omega
                      have hk_hi : Ha < 580000 := by omega
                      set j := (Ha - 572000) / 8
                      have hj_lt : j < 1000 := by omega
                      have hHa_eq : Ha = 572000 + 8 * j := by omega
                      have hbox := verifyWinSteps_step_ok (Ha := 572000) (cnt := 1000) (mAcc := 3161813226726) (tAcc := 571050545988862261)
                        (by norm_num) hmt_ws_9 win_chk_9 j hj_lt
                      rw [← hHa_eq] at hbox
                      exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
                    ·
                      by_cases hch_10 : Ha < 588000
                      ·
                        have hk_lo : 580000 ≤ Ha := by omega
                        have hk_hi : Ha < 588000 := by omega
                        set j := (Ha - 580000) / 8
                        have hj_lt : j < 1000 := by omega
                        have hHa_eq : Ha = 580000 + 8 * j := by omega
                        have hbox := verifyWinSteps_step_ok (Ha := 580000) (cnt := 1000) (mAcc := 3162875758740) (tAcc := 579168019497171183)
                          (by norm_num) hmt_ws_10 win_chk_10 j hj_lt
                        rw [← hHa_eq] at hbox
                        exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
                      ·
                        by_cases hch_11 : Ha < 596000
                        ·
                          have hk_lo : 588000 ≤ Ha := by omega
                          have hk_hi : Ha < 596000 := by omega
                          set j := (Ha - 588000) / 8
                          have hj_lt : j < 1000 := by omega
                          have hHa_eq : Ha = 588000 + 8 * j := by omega
                          have hbox := verifyWinSteps_step_ok (Ha := 588000) (cnt := 1000) (mAcc := 3163940651874) (tAcc := 587426831965034640)
                            (by norm_num) hmt_ws_11 win_chk_11 j hj_lt
                          rw [← hHa_eq] at hbox
                          exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
                        ·
                          have hk_lo : 596000 ≤ Ha := by omega
                          have hk_hi : Ha < 600000 := by omega
                          set j := (Ha - 596000) / 8
                          have hj_lt : j < 500 := by omega
                          have hHa_eq : Ha = 596000 + 8 * j := by omega
                          have hbox := verifyWinSteps_step_ok (Ha := 596000) (cnt := 500) (mAcc := 3164938851337) (tAcc := 595282040941348688)
                            (by norm_num) hmt_ws_12 win_chk_12 j hj_lt
                          rw [← hHa_eq] at hbox
                          exact box4_real_sound (K := Ha) (by omega) (by omega) hbox hHa_le_fl hfl_lt_Hb hHaR_le hH_lt_HbR
