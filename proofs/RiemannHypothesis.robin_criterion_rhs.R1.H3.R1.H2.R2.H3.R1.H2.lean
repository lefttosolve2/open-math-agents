import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1
import Mathlib

/-!
# Complete `0 sorryAx` Closure of the Finite Colossally Abundant Box (`0 < e ≤ 1/156, log m < 74,500`)
-/

namespace AuxCABoxUnified_R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1

open Real Finset Set

def SCALE : ℕ := 1000000000000
def LOG2_LO : ℕ := 693147180559
def LOG2_HI : ℕ := 693147180563
def H8191_LO : ℕ := 9588067971874
def GAMMA_LO : ℕ := 577154624555
def B_DEN : ℕ := 1000000000000
def A_END : ℕ := 1189060
def P271 : ℕ := 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438531070

lemma scale_pos_real : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
lemma scale_nn_real : (0 : ℝ) ≤ SCALE := scale_pos_real.le

section FastPrimality271

def primesLE271 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271]
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373]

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

def checkStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => Nat.ble (a + 1) b && checkStrictInc (b :: tl)

lemma pairwise_lt_of_checkStrictInc {l : List ℕ} (h : checkStrictInc l = true) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.pairwise_singleton _ _
    | cons b rest =>
      simp only [checkStrictInc, Bool.and_eq_true, Nat.ble_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have hbx := hpw.1 x hmem
        omega

private theorem p271_all_prime_ok : primesLE271.all checkTrialSmall = true := by decide +kernel
private theorem sp_all_prime_ok : smallPrimes.all checkTrialSmall = true := by decide +kernel
private theorem sp_le_378_ok : smallPrimes.all (fun p => Nat.ble p 378) = true := by decide +kernel
private theorem sp_iff_379_ok :
    (List.range 379).all (fun q => decide (smallPrimes.contains q = checkTrialSmall q)) = true := by decide +kernel
private theorem sp_inc_ok : checkStrictInc smallPrimes = true := by decide +kernel
private lemma sp_nodup_ok : smallPrimes.Nodup := (pairwise_lt_of_checkStrictInc sp_inc_ok).imp (fun h => h.ne)
private theorem p271_prod_eq : primesLE271.prod = P271 := by decide +kernel
private theorem p271_dvd_ok : primesLE271.all (fun p => Nat.beq (P271 % p) 0) = true := by decide +kernel
private theorem fin277_in_p271 :
    (List.range 277).all (fun r => !checkTrialSmall r || primesLE271.contains r) = true := by decide +kernel

lemma smallPrimes_all_prime : ∀ p ∈ smallPrimes, p.Prime := fun p hp =>
  prime_of_checkTrialSmall (List.all_eq_true.mp sp_all_prime_ok p hp)

lemma smallPrimes_toFinset_eq : smallPrimes.toFinset = (Finset.Ico 2 379).filter Nat.Prime := by
  ext q
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · intro hmem
    have hp := smallPrimes_all_prime q hmem
    have hle := Nat.ble_eq.mp (List.all_eq_true.mp sp_le_378_ok q hmem)
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩
  · rintro ⟨⟨h2, hlt⟩, hp⟩
    have htr : checkTrialSmall q = true := by
      simp only [checkTrialSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
      refine ⟨hp.two_le, fun d ⟨i, hi, hdi⟩ hd => ?_⟩
      rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself <;> omega
    have heq := of_decide_eq_true (List.all_eq_true.mp sp_iff_379_ok q (List.mem_range.mpr hlt))
    exact List.contains_iff_mem.mp (heq.trans htr)

lemma primesLE271_complete {r : ℕ} (hr : r < 277) (hp : r.Prime) : r ∣ P271 := by
  have htr : checkTrialSmall r = true := by
    simp only [checkTrialSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
    refine ⟨hp.two_le, fun d ⟨i, hi, hdi⟩ hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself <;> omega
  have h1 := List.all_eq_true.mp fin277_in_p271 r (List.mem_range.mpr hr)
  simp only [htr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at h1
  have h2 := List.all_eq_true.mp p271_dvd_ok r h1
  exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)

lemma not_dvd_list_prod {q : ℕ} (hq : q.Prime) {l : List ℕ} (hno : ∀ p ∈ l, ¬ q ∣ p) :
    ¬ q ∣ l.prod := by
  induction l with
  | nil => simp [hq.not_dvd_one]
  | cons hd tl ih =>
    rw [List.prod_cons, hq.dvd_mul, not_or]
    exact ⟨hno hd (List.mem_cons.mpr (Or.inl rfl)), ih (fun p hp => hno p (List.mem_cons.mpr (Or.inr hp)))⟩

lemma isPrimeFast_sound {q : ℕ} (hlo : 277 ≤ q) (hhi : q < 76729) :
    Nat.beq (Nat.gcd q P271) 1 = true ↔ q.Prime := by
  rw [Nat.beq_eq]
  constructor
  · intro hgcd
    by_contra hnp
    have hgt1 : 1 < q := by omega
    set r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime hgt1.ne'
    have hr_dvd : r ∣ q := Nat.minFac_dvd q
    have hr_sq : r * r ≤ q := by simpa [sq] using Nat.minFac_sq_le_self hgt1.le hnp
    have hr_lt : r < 277 := by nlinarith
    have hr_P : r ∣ P271 := primesLE271_complete hr_lt hrp
    have hr_1 : r ∣ 1 := hgcd ▸ Nat.dvd_gcd hr_dvd hr_P
    exact hrp.not_dvd_one hr_1
  · intro hqp
    rcases hqp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q P271) with h1 | hq
    · exact h1
    · exfalso
      have hqp_dvd : q ∣ primesLE271.prod := by
        rw [p271_prod_eq]; exact hq ▸ Nat.gcd_dvd_right q P271
      have hmax_le : ∀ p ∈ primesLE271, p ≤ 271 := by decide +kernel
      refine not_dvd_list_prod hqp (fun p hp hdiv => ?_) hqp_dvd
      have hp_pr : p.Prime := prime_of_checkTrialSmall (List.all_eq_true.mp p271_all_prime_ok p hp)
      have hle := Nat.le_of_dvd hp_pr.pos hdiv
      have hp271 := hmax_le p hp
      omega

def isPrimeAny (q : ℕ) : Bool :=
  if Nat.ble q 373 then smallPrimes.contains q
  else Nat.ble q 76728 && Nat.beq (Nat.gcd q P271) 1

lemma isPrimeAny_prime {q : ℕ} (h : isPrimeAny q = true) : q.Prime := by
  unfold isPrimeAny at h
  split_ifs at h with hle
  · exact smallPrimes_all_prime q (List.contains_iff_mem.mp h)
  · simp only [Bool.and_eq_true, Nat.ble_eq] at h
    have hlo : 277 ≤ q := by
      have : ¬ q ≤ 373 := by simpa [Nat.ble_eq] using hle
      omega
    exact (isPrimeFast_sound hlo (by omega)).mp h.2

end FastPrimality271

section AtanhCalculus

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

set_option maxRecDepth 200000 in
lemma gamma_gt_lo : (GAMMA_LO : ℝ) / SCALE < eulerMascheroniConstant := by
  have hval0 : harmSumSteps 8191 0 = H8191_LO := by decide +kernel
  have hval : (∑ i ∈ Finset.range 8191, (SCALE / (i + 1))) = H8191_LO := by
    rw [harmSumSteps_eq 8191 0, zero_add] at hval0; exact hval0
  have hsum_le : (H8191_LO : ℝ) / SCALE ≤ (harmonic 8191 : ℝ) := by
    rw [← hval, harmonic, Rat.cast_sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hmul : ((SCALE / (i + 1) : ℕ) : ℝ) * ((i : ℝ) + 1) ≤ (SCALE : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self SCALE (i + 1)
    have hsc : (0 : ℝ) < (SCALE : ℝ) := scale_pos_real
    rw [div_le_iff₀ hsc]
    have hcast : ((((i + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) = ((i : ℝ) + 1)⁻¹ := by push_cast; rfl
    rw [hcast]
    calc ((SCALE / (i + 1) : ℕ) : ℝ)
        = (((SCALE / (i + 1) : ℕ) : ℝ) * ((i : ℝ) + 1)) * ((i : ℝ) + 1)⁻¹ := by field_simp [hpos.ne']
      _ ≤ (SCALE : ℝ) * ((i : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)
      _ = ((i : ℝ) + 1)⁻¹ * (SCALE : ℝ) := by ring
  have hseq := eulerMascheroniSeq_lt_eulerMascheroniConstant 8191
  have h8192 : Real.log ((8191 : ℝ) + 1) = 13 * Real.log 2 := by
    rw [show (8191 : ℝ) + 1 = (2 : ℝ) ^ (13 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hseq' : (harmonic 8191 : ℝ) - 13 * Real.log 2 < eulerMascheroniConstant := by
    simpa only [eulerMascheroniSeq, Nat.cast_ofNat, h8192] using hseq
  have hl2 := log2_bounds.2
  have hgam_eq : (GAMMA_LO : ℝ) / SCALE = (H8191_LO : ℝ) / SCALE - 13 * ((LOG2_HI : ℝ) / SCALE) := by
    norm_num [GAMMA_LO, H8191_LO, LOG2_HI, SCALE]
  linarith

end AtanhCalculus

section BranchlessDyadicLog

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

end BranchlessDyadicLog

section ExtremalStepLemmas

open scoped ArithmeticFunction.sigma

lemma sig1_pp {p c : ℕ} (hp : p.Prime) :
    σ 1 (p ^ c) = ∑ i ∈ Finset.range (c + 1), p ^ i := by
  simp [ArithmeticFunction.sigma_apply_prime_pow hp]

def sig1Pow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | c + 1 => sig1Pow p c + p ^ (c + 1)

lemma sig1Pow_eq {p c : ℕ} (hp : p.Prime) : sig1Pow p c = σ 1 (p ^ c) := by
  induction c with
  | zero => rw [sig1Pow, sig1_pp hp]; simp
  | succ k ih =>
    rw [sig1Pow, ih, sig1_pp hp (c := k + 1), Finset.sum_range_succ, ← sig1_pp hp]

lemma pow_le_sig1Pow (p c : ℕ) : p ^ c ≤ sig1Pow p c := by
  cases c <;> simp [sig1Pow]

lemma sigma_pp_succ_eq {p d : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (d + 1)) = p * σ 1 (p ^ d) + 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  rw [Finset.sum_range_succ' (fun i => p ^ i) (d + 1), pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

lemma mul_sig1Pow_lt {p d : ℕ} (hp : p.Prime) :
    p * sig1Pow p d < sig1Pow p (d + 1) := by
  rw [sig1Pow_eq hp, sig1Pow_eq hp, sigma_pp_succ_eq hp]; omega

lemma sigma_pp_ratio_anti {p d₀ d : ℕ} (hp : p.Prime) (hd : d₀ ≤ d) :
    σ 1 (p ^ (d + 1)) * σ 1 (p ^ d₀) ≤ σ 1 (p ^ (d₀ + 1)) * σ 1 (p ^ d) := by
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hp1 : 1 ≤ p := hp.one_le
    have hk_pos : 0 < σ 1 (p ^ k) :=
      ArithmeticFunction.sigma_pos 1 (p ^ k) (pow_ne_zero k hp.ne_zero)
    have hstep : σ 1 (p ^ (k + 2)) * σ 1 (p ^ k) ≤ σ 1 (p ^ (k + 1)) * σ 1 (p ^ (k + 1)) := by
      rw [sigma_pp_succ_eq hp (d := k + 1), sigma_pp_succ_eq hp (d := k)]
      have h1s : σ 1 (p ^ k) ≤ p * σ 1 (p ^ k) := by
        simpa using Nat.mul_le_mul_right (σ 1 (p ^ k)) hp1
      nlinarith
    have hmul : σ 1 (p ^ (k + 2)) * (σ 1 (p ^ k) * σ 1 (p ^ d₀)) ≤
        σ 1 (p ^ (k + 1)) * (σ 1 (p ^ (d₀ + 1)) * σ 1 (p ^ k)) := by
      calc σ 1 (p ^ (k + 2)) * (σ 1 (p ^ k) * σ 1 (p ^ d₀))
          = (σ 1 (p ^ (k + 2)) * σ 1 (p ^ k)) * σ 1 (p ^ d₀) := by ring
        _ ≤ (σ 1 (p ^ (k + 1)) * σ 1 (p ^ (k + 1))) * σ 1 (p ^ d₀) := Nat.mul_le_mul_right _ hstep
        _ = σ 1 (p ^ (k + 1)) * (σ 1 (p ^ (k + 1)) * σ 1 (p ^ d₀)) := by ring
        _ ≤ σ 1 (p ^ (k + 1)) * (σ 1 (p ^ (d₀ + 1)) * σ 1 (p ^ k)) := Nat.mul_le_mul_left _ ih
    nlinarith

lemma sigma_abundancy_mono {p c d : ℕ} (hp : p.Prime) (hcd : c ≤ d) :
    (σ 1 (p ^ c) : ℝ) / (p : ℝ) ^ c ≤ (σ 1 (p ^ d) : ℝ) / (p : ℝ) ^ d := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  induction d, hcd using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rw [div_le_div_iff₀ (pow_pos hp_pos k) (pow_pos hp_pos (k + 1))]
    have hnat : σ 1 (p ^ k) * p ^ (k + 1) ≤ σ 1 (p ^ (k + 1)) * p ^ k := by
      rw [sigma_pp_succ_eq hp, pow_succ]
      nlinarith [pow_pos hp.pos k]
    exact_mod_cast hnat

lemma factor_step_up {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 (p ^ (m.factorization p + 1)) : ℝ) ≤
      (σ 1 (p ^ m.factorization p) : ℝ) * (p : ℝ) * (p : ℝ) ^ e := by
  set c := m.factorization p
  set q := m / p ^ c
  have hdvd : p ^ c ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ c * q = m := Nat.mul_div_cancel' hdvd
  have hcop_p : p.Coprime q := Nat.coprime_ordCompl hp hm.ne'
  have hcop : (p ^ c).Coprime q := hcop_p.pow_left c
  have hcop_succ : (p ^ (c + 1)).Coprime q := hcop_p.pow_left (c + 1)
  have hq_pos : 0 < q := by
    refine Nat.pos_of_ne_zero fun hqz => ?_
    have : p ^ c * q = 0 := by rw [hqz, mul_zero]
    omega
  have hmp_eq : p ^ (c + 1) * q = m * p := by rw [pow_succ, mul_right_comm, hm_eq]
  have hsig_m : σ 1 m = σ 1 (p ^ c) * σ 1 q := by
    rw [← hm_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop]
  have hsig_mp : σ 1 (m * p) = σ 1 (p ^ (c + 1)) * σ 1 q := by
    rw [← hmp_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_succ]
  have hstep := hmax (m * p) (mul_pos hm hp.pos)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsq_pos : (0 : ℝ) < σ 1 q := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 q hq_pos.ne')
  have hme_pos : (0 : ℝ) < (m : ℝ) ^ e := rpow_pos_of_pos hm_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := rpow_pos_of_pos hp_pos e
  rw [hsig_mp, hsig_m, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_rpow hm_pos.le hp_pos.le] at hstep
  have hrew1 : ((σ 1 (p ^ (c + 1)) : ℝ) * σ 1 q) / ((m : ℝ) * p) / ((m : ℝ) ^ e * (p : ℝ) ^ e) =
      ((σ 1 q : ℝ) / m / (m : ℝ) ^ e) * ((σ 1 (p ^ (c + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e)) := by field_simp
  have hrew2 : ((σ 1 (p ^ c) : ℝ) * σ 1 q) / (m : ℝ) / (m : ℝ) ^ e =
      ((σ 1 q : ℝ) / m / (m : ℝ) ^ e) * (σ 1 (p ^ c) : ℝ) := by field_simp
  rw [hrew1, hrew2] at hstep
  have hfac_pos : 0 < (σ 1 q : ℝ) / m / (m : ℝ) ^ e := by positivity
  have hdiv : (σ 1 (p ^ (c + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e) ≤ (σ 1 (p ^ c) : ℝ) := by nlinarith
  have hmul := (div_le_iff₀ (mul_pos hp_pos hpe_pos)).mp hdiv
  linarith

lemma factor_step_down {m p d : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.factorization p = d + 1)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 (p ^ d) : ℝ) * (p : ℝ) * (p : ℝ) ^ e ≤ (σ 1 (p ^ (d + 1)) : ℝ) := by
  set r := m / p ^ (d + 1)
  have hdvd : p ^ (d + 1) ∣ m := by simpa [hc] using Nat.ordProj_dvd m p
  have hm_eq : p ^ (d + 1) * r = m := Nat.mul_div_cancel' hdvd
  have hcop_p : p.Coprime r := by simpa [r, hc] using Nat.coprime_ordCompl hp hm.ne'
  have hcop_succ : (p ^ (d + 1)).Coprime r := hcop_p.pow_left (d + 1)
  have hcop_d : (p ^ d).Coprime r := hcop_p.pow_left d
  have hr_pos : 0 < r := by
    refine Nat.pos_of_ne_zero fun hrz => ?_
    have : p ^ (d + 1) * r = 0 := by rw [hrz, mul_zero]
    omega
  set sub := p ^ d * r
  have hsig_m : σ 1 m = σ 1 (p ^ (d + 1)) * σ 1 r := by
    rw [← hm_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_succ]
  have hsig_sub : σ 1 sub = σ 1 (p ^ d) * σ 1 r := by
    dsimp [sub]; rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_d]
  have hsub_pos : 0 < sub := mul_pos (pow_pos hp.pos d) hr_pos
  have hmq_eq : sub * p = m := by
    calc sub * p = (p ^ d * p) * r := by dsimp [sub]; ring
      _ = p ^ (d + 1) * r := by rw [← pow_succ]
      _ = m := hm_eq
  have hstep := hmax sub hsub_pos
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsubR_pos : (0 : ℝ) < sub := by exact_mod_cast hsub_pos
  have hsr_pos : (0 : ℝ) < σ 1 r := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 r hr_pos.ne')
  have hsub_e_pos : (0 : ℝ) < (sub : ℝ) ^ e := rpow_pos_of_pos hsubR_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := rpow_pos_of_pos hp_pos e
  rw [← hmq_eq, hsig_sub] at hstep
  have hsig_m' : σ 1 (sub * p) = σ 1 (p ^ (d + 1)) * σ 1 r := by rw [hmq_eq, hsig_m]
  rw [hsig_m', Nat.cast_mul (σ 1 (p ^ d)) (σ 1 r), Nat.cast_mul (σ 1 (p ^ (d + 1))) (σ 1 r),
      Nat.cast_mul sub p, mul_rpow hsubR_pos.le hp_pos.le] at hstep
  have hrew1 : ((σ 1 (p ^ d) : ℝ) * σ 1 r) / (sub : ℝ) / ((sub : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) * (σ 1 (p ^ d) : ℝ) := by field_simp
  have hrew2 : ((σ 1 (p ^ (d + 1)) : ℝ) * σ 1 r) / ((sub : ℝ) * p) / (((sub : ℝ) ^ e) * (p : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) *
        ((σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e)) := by field_simp
  rw [hrew1, hrew2] at hstep
  have hfac_pos : 0 < (σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e) := by positivity
  have hdiv : (σ 1 (p ^ d) : ℝ) ≤ (σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e) := by nlinarith
  have hmul := (le_div_iff₀ (mul_pos hp_pos hpe_pos)).mp hdiv
  linarith

lemma val_ge_of_log {m p d a_hi b_hi : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hb : 0 < b_hi) (_he_pos : 0 < e) (he_hi : e ≤ (a_hi : ℝ) / b_hi)
    (hchk : a_hi * logHi p 1 < b_hi * logLo (sig1Pow p (d + 1)) (p * sig1Pow p d))
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    d + 1 ≤ m.factorization p := by
  by_contra! hlt
  set c := m.factorization p
  have hcd : c ≤ d := Nat.lt_succ_iff.mp hlt
  have hup := factor_step_up hm hp hmax
  have hanti : σ 1 (p ^ (d + 1)) * σ 1 (p ^ c) ≤ σ 1 (p ^ (c + 1)) * σ 1 (p ^ d) :=
    sigma_pp_ratio_anti hp hcd
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsc_pos : (0 : ℝ) < σ 1 (p ^ c) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ c) (pow_ne_zero c hp.ne_zero))
  have hsd_pos : (0 : ℝ) < σ 1 (p ^ d) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero))
  have hrat_le : ((σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * σ 1 (p ^ d))) ≤ (p : ℝ) ^ e := by
    rw [div_le_iff₀ (mul_pos hp_pos hsd_pos)]
    have hantiR : (σ 1 (p ^ (d + 1)) : ℝ) * σ 1 (p ^ c) ≤ (σ 1 (p ^ (c + 1)) : ℝ) * σ 1 (p ^ d) := by exact_mod_cast hanti
    nlinarith
  have hnum_gt : p * sig1Pow p d ≤ sig1Pow p (d + 1) := (mul_sig1Pow_lt hp).le
  have hden_pos : 0 < p * sig1Pow p d := by
    rw [sig1Pow_eq hp]; exact mul_pos hp.pos (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero))
  have hlog_step : Real.log ((σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * σ 1 (p ^ d))) ≤ e * Real.log (p : ℝ) := by
    have hpos_lhs : 0 < (σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * σ 1 (p ^ d)) := by
      have : (0 : ℝ) < σ 1 (p ^ (d + 1)) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ (d + 1)) (pow_ne_zero (d + 1) hp.ne_zero))
      positivity
    have hl := Real.log_le_log hpos_lhs hrat_le
    rwa [Real.log_rpow hp_pos] at hl
  have hlo := logLo_sound hden_pos hnum_gt
  rw [sig1Pow_eq hp, sig1Pow_eq hp, Nat.cast_mul] at hlo
  have hhi := logHi_sound (by decide : 0 < 1) hp.one_le
  simp only [Nat.cast_one, div_one] at hhi
  have hel : e * Real.log (p : ℝ) ≤ ((a_hi : ℝ) / b_hi) * ((logHi p 1 : ℝ) / SCALE) := by
    have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    exact (mul_le_mul_of_nonneg_right he_hi hlp_nn).trans (mul_le_mul_of_nonneg_left hhi (by positivity))
  have hbR : (0 : ℝ) < b_hi := by exact_mod_cast hb
  have hchkR : (a_hi : ℝ) * logHi p 1 < (b_hi : ℝ) * logLo (sig1Pow p (d + 1)) (p * sig1Pow p d) := by exact_mod_cast hchk
  rw [sig1Pow_eq hp, sig1Pow_eq hp] at hchkR
  have hstrict : ((a_hi : ℝ) / b_hi) * ((logHi p 1 : ℝ) / SCALE) <
      (logLo (σ 1 (p ^ (d + 1))) (p * σ 1 (p ^ d)) : ℝ) / SCALE := by
    rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hbR scale_pos_real) scale_pos_real]
    have hm := mul_lt_mul_of_pos_right hchkR scale_pos_real
    linarith
  linarith

lemma val_le_of_log {m p d a_lo b_lo : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hb : 0 < b_lo) (he_lo : (a_lo : ℝ) / b_lo ≤ e)
    (hchk : b_lo * logHi (sig1Pow p (d + 1)) (p * sig1Pow p d) < a_lo * logLo p 1)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    m.factorization p ≤ d := by
  by_contra! hgt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.factorization p ≠ 0)
  have hdk : d ≤ k := by omega
  have hdown := factor_step_down hm hp hk hmax
  have hanti : σ 1 (p ^ (k + 1)) * σ 1 (p ^ d) ≤ σ 1 (p ^ (d + 1)) * σ 1 (p ^ k) :=
    sigma_pp_ratio_anti hp hdk
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsk_pos : (0 : ℝ) < σ 1 (p ^ k) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ k) (pow_ne_zero k hp.ne_zero))
  have hsd_pos : (0 : ℝ) < σ 1 (p ^ d) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero))
  have hrat_ge : (p : ℝ) ^ e ≤ (σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * σ 1 (p ^ d)) := by
    rw [le_div_iff₀ (mul_pos hp_pos hsd_pos)]
    have hantiR : (σ 1 (p ^ (k + 1)) : ℝ) * σ 1 (p ^ d) ≤ (σ 1 (p ^ (d + 1)) : ℝ) * σ 1 (p ^ k) := by exact_mod_cast hanti
    nlinarith
  have hlog_step : e * Real.log (p : ℝ) ≤ Real.log ((σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * σ 1 (p ^ d))) := by
    have hl := Real.log_le_log (rpow_pos_of_pos hp_pos e) hrat_ge
    rwa [Real.log_rpow hp_pos] at hl
  have hnum_gt : p * sig1Pow p d ≤ sig1Pow p (d + 1) := (mul_sig1Pow_lt hp).le
  have hden_pos : 0 < p * sig1Pow p d := by
    rw [sig1Pow_eq hp]; exact mul_pos hp.pos (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero))
  have hhi := logHi_sound hden_pos hnum_gt
  rw [sig1Pow_eq hp, sig1Pow_eq hp, Nat.cast_mul] at hhi
  have hlo := logLo_sound (by decide : 0 < 1) hp.one_le
  simp only [Nat.cast_one, div_one] at hlo
  have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have he_ge : ((a_lo : ℝ) / b_lo) * ((logLo p 1 : ℝ) / SCALE) ≤ e * Real.log (p : ℝ) := by
    have hlo_nn : 0 ≤ (logLo p 1 : ℝ) / SCALE := div_nonneg (Nat.cast_nonneg _) scale_nn_real
    exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans (mul_le_mul_of_nonneg_right he_lo hlp_nn)
  have hbR : (0 : ℝ) < b_lo := by exact_mod_cast hb
  have hchkR : (b_lo : ℝ) * logHi (sig1Pow p (d + 1)) (p * sig1Pow p d) < (a_lo : ℝ) * logLo p 1 := by exact_mod_cast hchk
  rw [sig1Pow_eq hp, sig1Pow_eq hp] at hchkR
  have hstrict : (logHi (σ 1 (p ^ (d + 1))) (p * σ 1 (p ^ d)) : ℝ) / SCALE <
      ((a_lo : ℝ) / b_lo) * ((logLo p 1 : ℝ) / SCALE) := by
    rw [div_mul_div_comm, div_lt_div_iff₀ scale_pos_real (mul_pos hbR scale_pos_real)]
    have hm := mul_lt_mul_of_pos_right hchkR scale_pos_real
    linarith
  linarith

lemma factorization_le_one_of_ge_379 {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hp379 : 379 ≤ p) (he_lo : (A_END : ℝ) / B_DEN ≤ e)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    m.factorization p ≤ 1 := by
  by_contra! hgt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.factorization p ≠ 0)
  have h1k : 1 ≤ k := by omega
  have hdown := factor_step_down hm hp hk hmax
  have hanti := sigma_pp_ratio_anti hp h1k
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsk_pos : (0 : ℝ) < σ 1 (p ^ k) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ k) (pow_ne_zero k hp.ne_zero))
  have hs1_eq : σ 1 (p ^ 1) = p + 1 := by rw [sig1_pp hp]; simp [Finset.sum_range_succ]; omega
  have hs2_eq : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by rw [sig1_pp hp]; simp [Finset.sum_range_succ]; ring
  have hrat_ge : (p : ℝ) ^ e ≤ ((p : ℝ) ^ 2 + p + 1) / ((p : ℝ) * (p + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hantiR : (σ 1 (p ^ (k + 1)) : ℝ) * (p + 1) ≤ ((p : ℝ) ^ 2 + p + 1) * σ 1 (p ^ k) := by
      rw [hs1_eq, hs2_eq] at hanti; exact_mod_cast hanti
    nlinarith
  have hlog_le : e * Real.log (p : ℝ) ≤ 1 / ((p : ℝ) * (p + 1)) := by
    have hl := Real.log_le_log (rpow_pos_of_pos hp_pos e) hrat_ge
    rw [Real.log_rpow hp_pos] at hl
    have hsub := Real.log_le_sub_one_of_pos (x := ((p : ℝ) ^ 2 + p + 1) / ((p : ℝ) * (p + 1))) (by positivity)
    have hid : ((p : ℝ) ^ 2 + p + 1) / ((p : ℝ) * (p + 1)) - 1 = 1 / ((p : ℝ) * (p + 1)) := by field_simp; ring
    linarith
  have hp379R : (379 : ℝ) ≤ p := by exact_mod_cast hp379
  have hden_ge : (144020 : ℝ) ≤ (p : ℝ) * (p + 1) := by nlinarith
  have hinv_le : 1 / ((p : ℝ) * (p + 1)) ≤ (1 / 144020 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hden_ge
  have hl379 : (logLo 379 1 : ℝ) / SCALE ≤ Real.log (p : ℝ) := by
    have h1 := logLo_sound (by decide : 0 < 1) (by decide : 1 ≤ 379)
    simp only [Nat.cast_one, div_one] at h1
    exact h1.trans (Real.log_le_log (by norm_num) hp379R)
  have hval379 : logLo 379 1 = 5937536204986 := by decide +kernel
  rw [hval379] at hl379
  have he_mul : ((A_END : ℝ) / B_DEN) * ((5937536204986 : ℝ) / SCALE) ≤ e * Real.log (p : ℝ) := by
    refine mul_le_mul he_lo hl379 (by unfold SCALE; positivity) (le_trans (by unfold A_END B_DEN; norm_num) he_lo)
  have hgt_num : (1 / 144020 : ℝ) < ((A_END : ℝ) / B_DEN) * ((5937536204986 : ℝ) / SCALE) := by
    unfold A_END B_DEN SCALE; norm_num
  linarith

lemma log_m_eq_sum {m : ℕ} (hm : 0 < m) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [hm_eq, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (m.factorization p)
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

lemma log_abundancy_eq_sum {m : ℕ} (hm : 0 < m) :
    Real.log ((σ 1 m : ℝ) / m) =
      ∑ p ∈ m.primeFactors, Real.log ((σ 1 (p ^ m.factorization p) : ℝ) / (p : ℝ) ^ m.factorization p) := by
  have hsig : σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm.ne']
    refine Finset.prod_congr rfl fun p hp => (sig1_pp (Nat.prime_of_mem_primeFactors hp)).symm
  have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  have hdiv : (σ 1 m : ℝ) / m = ∏ p ∈ m.primeFactors, ((σ 1 (p ^ m.factorization p) : ℝ) / (p : ℝ) ^ m.factorization p) := by
    rw [hsig, hm_eq]; push_cast; rw [Finset.prod_div_distrib]
  rw [hdiv, Real.log_prod]
  intro p hp
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hs_pos : (0 : ℝ) < σ 1 (p ^ m.factorization p) := by
    exact_mod_cast (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp_pr.ne_zero))
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ m.factorization p := pow_pos (by exact_mod_cast hp_pr.pos) _
  exact (div_pos hs_pos hp_pos).ne'

end ExtremalStepLemmas

section UnboxedStreamingVerifier

open scoped ArithmeticFunction.sigma

def natBlt (a b : ℕ) : Bool := Nat.ble (a + 1) b

def B48 : ℕ := 281474976710656

lemma pack_div {hi lo B : ℕ} (hlo : lo < B) : (hi * B + lo) / B = hi := by
  have hB : 0 < B := by omega
  rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hlo, add_zero]

lemma pack_mod {hi lo B : ℕ} (hlo : lo < B) : (hi * B + lo) % B = lo := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]

structure SmallEntry where
  p : ℕ
  logPLo : ℕ
  logPHi : ℕ
  candsMin : List ℕ
  candsMax : List ℕ

def eqNatList : List ℕ → List ℕ → Bool
  | [], [] => true
  | a1 :: t1, a2 :: t2 => Nat.beq a1 a2 && eqNatList t1 t2
  | _, _ => false

lemma eqNatList_eq {l1 l2 : List ℕ} (h : eqNatList l1 l2 = true) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [eqNatList] at h ⊢
  | cons a1 t1 ih =>
    cases l2 with
    | nil => simp [eqNatList] at h
    | cons a2 t2 =>
      simp only [eqNatList, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨rfl, ht⟩
      rw [ih ht]

def eqSmallEntry (e1 e2 : SmallEntry) : Bool :=
  Nat.beq e1.p e2.p && Nat.beq e1.logPLo e2.logPLo && Nat.beq e1.logPHi e2.logPHi &&
    eqNatList e1.candsMin e2.candsMin && eqNatList e1.candsMax e2.candsMax

def eqSmallTable : List SmallEntry → List SmallEntry → Bool
  | [], [] => true
  | e1 :: t1, e2 :: t2 => eqSmallEntry e1 e2 && eqSmallTable t1 t2
  | _, _ => false

lemma eqSmallTable_eq {t1 t2 : List SmallEntry} (h : eqSmallTable t1 t2 = true) : t1 = t2 := by
  induction t1 generalizing t2 with
  | nil => cases t2 <;> simp [eqSmallTable] at h ⊢
  | cons e1 r1 ih =>
    cases t2 with
    | nil => simp [eqSmallTable] at h
    | cons e2 r2 =>
      simp only [eqSmallTable, eqSmallEntry, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨⟨⟨⟨⟨hp, hlo⟩, hhi⟩, hcm⟩, hcx⟩, hr⟩
      cases e1; cases e2
      dsimp only at hp hlo hhi hcm hcx
      subst hp; subst hlo; subst hhi
      rw [eqNatList_eq hcm, eqNatList_eq hcx, ih hr]

def maxExpFor (p : ℕ) : ℕ :=
  if Nat.beq p 2 then 25
  else if Nat.beq p 3 then 16
  else if Nat.ble p 7 then 10
  else if Nat.ble p 23 then 6
  else 4

lemma maxExpFor_le_25 (p : ℕ) : maxExpFor p ≤ 25 := by
  unfold maxExpFor; split_ifs <;> omega

def mkSmallEntry (p : ℕ) : SmallEntry :=
  let mx := maxExpFor p
  { p := p
    logPLo := logLo p 1
    logPHi := logHi p 1
    candsMin := ((List.range mx).reverse).map (fun d =>
      logLo (sig1Pow p (d + 1)) (p * sig1Pow p d) * 64 + (d + 1))
    candsMax := (List.range mx).map (fun d =>
      logHi (sig1Pow p (d + 1)) (p * sig1Pow p d) * B48 +
      (if Nat.beq d 0 then 0 else logHi (sig1Pow p d) (p ^ d))) }

def smallTableLit : List SmallEntry := [
  SmallEntry.mk 2 693147180559 693147180570 [953689, 1907352, 3814679, 7629398, 15258773, 30517588, 61035219, 122070674, 244142033, 488286800, 976584847, 1953214414, 3906607629, 7813930764, 15630724171, 31272905482, 62591691977, 125367326984, 251473800903, 505931488326, 1024021846149, 2098548660548, 4415543775043, 9865643508802, 25949766910401] [114128282344975452287795200, 43389559015644395023799617, 19419766896412541890903005, 9229514616858465068714943, 4503695709698882511781528, 2225110219034432363093065, 1105993474635724891264712, 551371336984245254216075, 275281174454974689993973, 137539694774231798759159, 68744653828934498120768, 34366032852859596353886, 17181443966818978347158, 8590329748376017118815, 4295067484192640915407, 2147509957807362649900, 1073749912700674775681, 536874393746958209047, 268437619432518413019, 134219654487763580988, 67110672015386164972, 33556321516685812294, 16779005529847280624, 8390488273916370118, 4196229645950914865],
  SmallEntry.mk 3 1098612288534 1098612290388 [991184, 2973519, 8920526, 26761613, 80284940, 240855499, 722571914, 2167764617, 6503734536, 19515170119, 58581239686, 176066135749, 531123380036, 1620339710915, 5122733291010, 18411652636609] [80975304650536826450214912, 22530019279804658854399901, 7126329414350478119722065, 2335905330486219379439189, 774347056003188645668401, 257643018761500134807251, 85828627795412501656099, 28603728920747169855913, 9533931541839381485091, 3177906812139259571200, 1059295609408947778123, 353098818214936043251, 117700732241862263591, 39234797409163240589, 13079579623255803140, 4361173694619990658],
  SmallEntry.mk 5 1609437912429 1609437912444 [5242890, 26214409, 131072200, 655364999, 3276925830, 16387146373, 81998729924, 411576981059, 2098548660546, 11668579634625] [51318955953567595115839488, 9229514616858018781211966, 1810134707554597850000036, 360634230010161556276224, 72071433881280645744971, 14412074157937716873559, 2882327687113268596996, 576463567276331585875, 115294121008664711510, 23060400640117363030],
  SmallEntry.mk 7 1945910141455 1945910245379 [194186, 1359369, 9515848, 66611143, 466280262, 3264057093, 22853062148, 160200333891, 1132772934274, 8546009127809] [37585745630389237264154624, 4981988053418468678523509, 704568521504290367436672, 100508832200940669121515, 14355476858401610058787, 2050724223576459117151, 292960844764460494301, 41853077391211368318, 5980498984321963082, 855965558327781187],
  SmallEntry.mk 11 2397895272786 2397895272890 [32842118, 361264517, 3974044484, 43730784003, 483021160578, 5568728127233] [24491525313229734249758720, 2124349532031093599387491, 192330023969462021093223, 17478034430656188756642, 1588860097007430086416, 144443106519033401574],
  SmallEntry.mk 13 2564949356177 2564949373976 [12239302, 159111557, 2068486276, 26896407171, 350685808834, 4742910217729] [20859539737528468246626304, 1542332499997660854217279, 118291651676859441605987, 9097300802240964233166, 699781976554819662384, 53830963476048617878],
  SmallEntry.mk 17 2833213344050 2833213344073 [2495494, 42423493, 721203908, 12261710851, 208809320578, 3658138485569] [16088663205557937492721664, 918353105815655475064340, 53927576585597727290263, 3171890284167233773321, 186582443772723302869, 10977242677363453735],
  SmallEntry.mk 19 2944438979159 2944438979182 [1288774, 24486725, 465249796, 8840389507, 168199833922, 3282770840769] [14437778844963971964862464, 739750694710504366116666, 38880446185246379443807, 2046192194876358212846, 107695703843284330887, 5670031984926654484],
  SmallEntry.mk 23 3135494215891 3135494216365 [413510, 9511173, 218758148, 5031644291, 115837135682, 2723815322689] [11979466478809899172102144, 509457112404072071179736, 22129407576323976718212, 962110462364071594679, 41832529608212591272, 1820580193816278828],
  SmallEntry.mk 29 3367295813790 3367296033438 [87367172, 2533700163, 73520972994, 2169699307137] [9542438469864575767412736, 323348660730795750629441, 11143333119231533868116, 384246838767363914015],
  SmallEntry.mk 31 3433987144333 3433987946212 [67064516, 2079035843, 64483632642, 2031916692097] [8936464120497118250008576, 283602017526020602507473, 9143698292929767197032, 294954813378118055855],
  SmallEntry.mk 37 3610917912636 3610917912663 [33225668, 1229362499, 45503023490, 1706767813121] [7506444227727344713859072, 200124415666433270032431, 5406795406767121362007, 146129985986549188269],
  SmallEntry.mk 41 3713572066696 3713572066726 [22096324, 905957379, 37155298498, 1542243300993] [6782857771171706579189760, 163410732889709433025761, 3984444647075249780821, 97182613433766770581],
  SmallEntry.mk 43 3761200115683 3761200115742 [18284612, 786245571, 33817702210, 1471329166337] [6470974108659926523969536, 148731829179796263810455, 3457946547561737681491, 80418526769671466739],
  SmallEntry.mk 47 3850147601636 3850147602601 [12836548, 603321091, 28362508738, 1347418188545] [5926007865094335698567168, 124739634562867411388339, 2653436176500202909147, 56457687900175959463],
  SmallEntry.mk 53 3970291911468 3970291940241 [7957956, 421775427, 22358078786, 1196296512705] [5261367705914034050039808, 98331872361303091925146, 1854989902336488760687, 35001413373018141842],
  SmallEntry.mk 59 4077537420895 4077537731644 [5192132, 306338051, 18076542914, 1075655572161] [4730783238258189750239232, 79501478457284984587762, 1347290953566736223890, 22837190777536714743],
  SmallEntry.mk 61 4110873819877 4110874412936 [4546500, 277340163, 16920026498, 1040673335681] [4576929735156710676365312, 74415065468861135707053, 1219756893418387007524, 19997671211914495909],
  SmallEntry.mk 67 4204692619383 4204692619414 [3128580, 209616451, 14045868482, 948165490113] [4170075927706620647178240, 61774384834229295662302, 921904858136284565672, 13761593101398510241],
  SmallEntry.mk 71 4262679877032 4262679877063 [2483012, 176297091, 12518337410, 895119486337] [3936777135871574237249536, 55056232132415913795005, 775364763135213680748, 10922355010464891070],
  SmallEntry.mk 73 4290459441140 4290459441171 [2222788, 162263747, 11846367362, 870761731457] [3829650597003263807062016, 52100876607242745792093, 713645463516500339521, 9777877754768055053],
  SmallEntry.mk 79 4369447852459 4369447852490 [1622276, 128164163, 10125781186, 805042061121] [3540612430171113963651072, 44533658578831146023940, 563673907074148804776, 7136798047237682990],
  SmallEntry.mk 83 4418840607788 4418840607825 [1332292, 110581315, 9178917122, 766476226945] [3370998097725541756960768, 40369306385665588866125, 486343723771859474673, 5861434927144040011],
  SmallEntry.mk 89 4488636369715 4488636369879 [1008580, 89764099, 7989513730, 715091238209] [3145004527292058618036224, 35138254947183922710908, 394788639571339633333, 4437734494119741817],
  SmallEntry.mk 97 4574710978314 4574710980880 [715460, 69400771, 6732235778, 656416010625] [2886948147328014234943488, 29608688036901423531469, 305229775905536793822, 3148579099848173762],
  SmallEntry.mk 101 4615120516250 4615120524437 [608900, 61502723, 6212084418, 630546972289] [2773174913528753809260544, 27321038162807018626305, 270493793454192537740, 2679923263212477025],
  SmallEntry.mk 103 4634728987229 4634729001086 [563076, 58000451, 5974329026, 618362298241] [2719586150343007956631552, 26275378890525064368005, 255090638303461208993, 2478387179693492147],
  SmallEntry.mk 107 4672828831837 4672828868035 [483652, 51754819, 5538008898, 595353130305] [2618390759578677131870208, 24356422673849854148444, 227622058275855375513, 2129076733229134710],
  SmallEntry.mk 109 4691347878141 4691347934321 [449220, 48966339, 5337558850, 584478947969] [2570565599894723587211264, 23474834039592654906353, 215358193540399052462, 1977643195585717082],
  SmallEntry.mk 113 4727387809460 4727387935696 [388996, 43962691, 4967979778, 563880299585] [2479971786236014339555328, 21849408091405679036984, 193351916910878916516, 1712775242173283049],
  SmallEntry.mk 127 4844186993516 4844188224314 [244036, 30998147, 3936886722, 501963357377] [2207658194579891941277696, 17314612873840350290938, 136333249402641056891, 1075234418939881588],
  SmallEntry.mk 131 4875197323194 4875197323229 [215620, 28251267, 3701026434, 486694360577] [2140504436475593800810496, 16277288357093727074911, 124252343401977437977, 950259529038044012],
  SmallEntry.mk 137 4919980925819 4919980925854 [180292, 24707907, 3385079170, 465456596993] [2047099764441331017973760, 14887737594965340815399, 108668481316055191805, 794885341556929803],
  SmallEntry.mk 139 4934473933122 4934473933157 [170180, 23659139, 3288713026, 458783326593] [2017750410840957423452160, 14463914811557490882573, 104055950872591896361, 750412295130854196],
  SmallEntry.mk 149 5003946305937 5003946305972 [128964, 19217475, 2863470594, 428095241537] [1882782785427953822990336, 12593678817126031416316, 84521306013409513565, 569142409642976591],
  SmallEntry.mk 151 5017279836806 5017279836841 [122244, 18465603, 2788367234, 422443777985] [1857927385870448803708928, 12263370746705755402758, 81214537986923249268, 539587536998868353],
  SmallEntry.mk 157 5056245805338 5056245805373 [104644, 16432579, 2579968898, 406350571393] [1787148714766027309711360, 11346825172140824823461, 72273203876477838196, 462181918148693610],
  SmallEntry.mk 163 5093750200796 5093750200833 [90052, 14687363, 2394089538, 391438529089] [1721564859137484855967744, 10529319101406347409360, 64597662736319054705, 398005623222731748],
  SmallEntry.mk 167 5117993812407 5117993812450 [81732, 13659075, 2281111298, 382090687041] [1680452615031927185866752, 10032435547143530972368, 60075204285361119437, 361413876102505085],
  SmallEntry.mk 173 5153291594485 5153291594561 [70980, 12289155, 2126069250, 368877101761] [1622338652392048014917632, 9350553408862505609106, 54050232408660642955, 314126079806208669],
  SmallEntry.mk 179 5187385805820 5187385806020 [61956, 11096515, 1986313026, 356546883073] [1568109777110140274606080, 8735899035494043838143, 48804946217462725037, 274438107895144181],
  SmallEntry.mk 181 5198497031239 5198497031524 [59268, 10733379, 1942779074, 352617971841] [1550830242773805356285952, 8544434689785813445897, 47207857199544393436, 262616158811221498],
  SmallEntry.mk 191 5252273427926 5252273429525 [47812, 9136899, 1745176898, 334204414721] [1469846562125175138025472, 7675371129042167171763, 40186463905206280153, 212232137689189765],
  SmallEntry.mk 193 5262690188742 5262690190942 [45828, 8856259, 1709287554, 330750090113] [1454654281834740045578240, 7517528124877101922165, 38952196132275518999, 203506413356620451],
  SmallEntry.mk 197 5283203728443 5283203732484 [42244, 8328579, 1640752130, 324051325185] [1425192802114443807817728, 7216106142466763905867, 36631434949190421211, 187743814555076402],
  SmallEntry.mk 199 5293304824331 5293304829729 [40580, 8080387, 1608019970, 320802676673] [1410905094860439006740480, 7072148580377815241094, 35539874989455225670, 180425465109323894],
  SmallEntry.mk 211 5351858131622 5351858157219 [32132, 6780611, 1430727042, 302601036481] [1330853434717643066048512, 6292406036943718167954, 29823399687151342137, 143270767896326164],
  SmallEntry.mk 223 5407171764580 5407171858716 [25732, 5745283, 1281217154, 286353945217] [1259397971668419588653056, 5634854595649514510801, 25269978988646863131, 115123269969047494],
  SmallEntry.mk 227 5424950007292 5424950146153 [23940, 5447299, 1236559618, 281319134209] [1237254638680617175220224, 5438448675250134562135, 23959431497002682100, 107241970541777774],
  SmallEntry.mk 229 5433721991247 5433722158650 [23172, 5306051, 1215101378, 278867543489] [1226472428667866231865344, 5344074337683663959070, 23338216223363622919, 103864270782606306],
  SmallEntry.mk 233 5451038435852 5451038675797 [21572, 5037827, 1173827266, 274090354625] [1205462129851666150719488, 5162548873403073575846, 22158554595893975138, 96827396289547230],
  SmallEntry.mk 239 5476463522304 5476463921108 [19524, 4668355, 1115750338, 267223770177] [1175262572076938765008896, 4907123842836928076952, 20533599555235160216, 87820196926602631],
  SmallEntry.mk 241 5484796898596 5484797367292 [18884, 4553219, 1097346626, 265010730561] [1165529520914855029112832, 4826183461483930680160, 20027226072097823770, 85005447124627970],
  SmallEntry.mk 251 5525452864101 5525453861007 [16004, 4031107, 1011817666, 254473496257] [1119186274347462443401216, 4450023117357412464034, 17730953211926311446, 72339073006659616],
  SmallEntry.mk 257 5549076084887 5549076084926 [14596, 3755651, 965214530, 248544001601] [1093108081063031830740992, 4245060357666014593536, 16519484912070271494, 66146623425644353],
  SmallEntry.mk 263 5572154032169 5572154032208 [13316, 3504707, 921758530, 242884541889] [1068217514021936582098944, 4053938848479390740478, 15415821528298681259, 60517123802319254],
  SmallEntry.mk 269 5594711379592 5594711379631 [12164, 3275651, 881172482, 237477081345] [1044435251042464844218368, 3875439521673406771915, 14408422586566117707, 55450574136398138],
  SmallEntry.mk 271 5602118820870 5602118820909 [11780, 3203779, 868238082, 235727706561] [1036741419377080330616832, 3818553428880155860334, 14092326187692514939, 53761724248596998],
  SmallEntry.mk 277 5624017506177 5624017506216 [10820, 3000323, 831098626, 230630880129] [1014325339670120081915904, 3655212373994975702997, 13197517236649121298, 49539599517715763],
  SmallEntry.mk 281 5638354669324 5638354669363 [10180, 2874115, 807647362, 227353702593] [999912160441646878556160, 3552072624178745661642, 12642448582524135341, 46724849699034906],
  SmallEntry.mk 283 5645446897633 5645446897672 [9924, 2813699, 796292226, 225749793089] [992858091843453131423744, 3502132207910809170412, 12376736204484037567, 45598949766952827],
  SmallEntry.mk 293 5680172609008 5680172609047 [8644, 2535619, 742954946, 218058132545] [959029811023317636743168, 3267552369694911831096, 11153727430555221655, 39969450111719771],
  SmallEntry.mk 307 5726847747576 5726847747615 [7172, 2204675, 676843970, 208130264705] [915366586506904032247808, 2976793222352276430657, 9698220325828263560, 33495525491213593],
  SmallEntry.mk 311 5739792912168 5739792912207 [6788, 2120771, 659572802, 205457640321] [903612260159361355087872, 2900833822187143621429, 9329206631318563925, 31806675588918727],
  SmallEntry.mk 313 5746203190529 5746203190568 [6596, 2080451, 651184066, 204146903489] [897847578608408245305344, 2863939771089750616622, 9151877395970239309, 30962250638174792],
  SmallEntry.mk 317 5758901773866 5758901773905 [6276, 2002755, 634879682, 201574969729] [886536094308449652834304, 2792232331922810550221, 8810166774203061704, 29554875714179077],
  SmallEntry.mk 331 5802118375366 5802118375410 [5316, 1759427, 582387330, 193061986433] [849095597824390222315520, 2561368526349434458249, 7739998912615312036, 25332750929679879],
  SmallEntry.mk 337 5820082930342 5820082930393 [4932, 1667203, 561864322, 189629768257] [834000542650085687689216, 2471107382617621349008, 7334393471121307659, 23643901015465422],
  SmallEntry.mk 347 5849324779934 5849324780020 [4356, 1527299, 529992130, 184172788865] [810000493473933660520448, 2330931999790699263737, 6719089171946050338, 21110626139304027],
  SmallEntry.mk 349 5855071922187 5855071922286 [4292, 1501251, 523943810, 183118865921] [805365291347102004150272, 2304331207116642250911, 6604528856408251293, 20829151146030910],
  SmallEntry.mk 353 5866468056917 5866468057051 [4100, 1450819, 512153602, 181046796801] [796252234983119668641792, 2252477323957019405199, 6382726574727694063, 19984726183337853],
  SmallEntry.mk 359 5883322388465 5883322388687 [3844, 1379331, 495200770, 178025149505] [782962889635160033067008, 2177917980326039945432, 6068319025694413184, 18858826229015985],
  SmallEntry.mk 367 5905361848016 5905361848465 [3460, 1291203, 473875714, 174149767233] [765918778154596140318720, 2084129392186081970760, 5680727982702953821, 17169976307864620],
  SmallEntry.mk 373 5921578419582 5921578420339 [3268, 1229891, 458773122, 171352177281] [753614847426702933491712, 2017707490131811076849, 5411074954970197051, 16325551333783373]
]

set_option maxHeartbeats 0 in
private theorem sp_ab_lt_b48_ok :
    smallPrimes.all (fun p => (List.range (maxExpFor p)).all (fun d =>
      natBlt (if Nat.beq d 0 then 0 else logHi (sig1Pow p d) (p ^ d)) B48)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem smallTableLit_eq_ok : eqSmallTable smallTableLit (smallPrimes.map mkSmallEntry) = true := by
  decide +kernel

private lemma smallTableLit_eq_map : smallTableLit = smallPrimes.map mkSmallEntry :=
  eqSmallTable_eq smallTableLit_eq_ok

def evalSmallList (a_lo b_lo a_hi b_hi p_min p_out : ℕ) : List SmallEntry → Option (ℕ × ℕ)
  | [] => some (0, 0)
  | e :: es =>
    let cm0 := match e.candsMin.find? (fun x => natBlt (a_hi * e.logPHi) (b_hi * (x / 64))) with
      | some x => x % 64
      | none => 0
    let cm := if Nat.ble e.p p_min && natBlt cm0 1 then 1 else cm0
    let abOpt : Option ℕ :=
      if Nat.ble p_out e.p then some 0
      else match e.candsMax.find? (fun x => natBlt (b_lo * (x / B48)) (a_lo * e.logPLo)) with
        | some x => some (x % B48)
        | none => none
    match abOpt, evalSmallList a_lo b_lo a_hi b_hi p_min p_out es with
    | some ab, some (restLm, restAb) => some (cm * e.logPLo + restLm, ab + restAb)
    | _, _ => none

-- Pure structural recursion over `cnt` (NO `WellFounded.fix`, NO `decide`!)
def sumTailSteps (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | cur, k + 1, acc =>
    sumTailSteps f (cur + 1) k (if Nat.beq (Nat.gcd cur P271) 1 then acc + f cur else acc)

lemma sumTailSteps_eq (f : ℕ → ℕ) (cur k acc : ℕ) (hlo : 277 ≤ cur) (hhi : cur + k ≤ 76729) :
    sumTailSteps f cur k acc = acc + ∑ q ∈ (Finset.Ico cur (cur + k)).filter Nat.Prime, f q := by
  induction k generalizing cur acc with
  | zero => simp [sumTailSteps]
  | succ m ih =>
    rw [sumTailSteps, ih (cur + 1) _ (by omega) (by omega)]
    have hcur_add : cur + 1 + m = cur + (m + 1) := by omega
    rw [hcur_add]
    have hlt : cur < cur + (m + 1) := by omega
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hiff := isPrimeFast_sound hlo (by omega : cur < 76729)
    by_cases hp : cur.Prime
    · have hb : Nat.beq (Nat.gcd cur P271) 1 = true := hiff.mpr hp
      simp [hb, hp]; omega
    · have hb : Nat.beq (Nat.gcd cur P271) 1 = false := Bool.eq_false_iff.mpr (mt hiff.mp hp)
      simp [hb, hp]

-- Pure structural single-pass tail prime sum (NO `WellFounded.fix`, NO `decide`!)
def S17 : ℕ := 131072
def S34 : ℕ := 17179869184
def M40 : ℕ := 1099511627776
def S74 : ℕ := 18889465931478580854784
def M64 : ℕ := 18446744073709551616
def S138 : ℕ := 348449143727040986586495598010130648530944

def stepBlock (entries : List SmallEntry) (a_hi b_hi curMin accLm curOut accAb pk : ℕ) : Bool :=
  let p_out := pk % S17
  let p_min := (pk / S17) % S17
  let a_lo := (pk / S34) % M40
  let nextLm := (pk / S74) % M64
  let nextAb := pk / S138
  let nextMin := max 379 (p_min + 1)
  let nextOut := max 379 p_out
  (isPrimeAny p_min && isPrimeAny p_out &&
   Nat.ble curMin nextMin && Nat.ble nextMin 76729 &&
   Nat.ble curOut nextOut && Nat.ble nextOut 76729 &&
   natBlt 0 b_hi &&
   natBlt (a_hi * logHi p_min 1) (b_hi * logLo (p_min + 1) p_min) &&
   natBlt (B_DEN * logHi (p_out + 1) p_out) (a_lo * logLo p_out 1) &&
   Nat.beq (sumTailSteps (fun q => logLo q 1) curMin (nextMin - curMin) accLm) nextLm &&
   Nat.beq (sumTailSteps (fun q => logHi (q + 1) q) curOut (nextOut - curOut) accAb) nextAb) &&
  match evalSmallList a_lo B_DEN a_hi b_hi p_min p_out entries with
  | none => false
  | some (smLm, smAb) =>
    let totLm := smLm + nextLm
    let totAb := smAb + nextAb
    Nat.ble (3 * SCALE) totLm &&
    Nat.ble SCALE (logLo totLm SCALE) &&
    natBlt totAb (GAMMA_LO + logLo (logLo totLm SCALE) SCALE)

def verifyBlocks (entries : List SmallEntry) (aT bT cmT lmT coT abT : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | a_hi, b_hi, curMin, accLm, curOut, accAb, [] =>
    Nat.beq a_hi aT && Nat.beq b_hi bT &&
    Nat.beq curMin cmT && Nat.beq accLm lmT &&
    Nat.beq curOut coT && Nat.beq accAb abT
  | a_hi, b_hi, curMin, accLm, curOut, accAb, pk :: rest =>
    stepBlock entries a_hi b_hi curMin accLm curOut accAb pk &&
    verifyBlocks entries aT bT cmT lmT coT abT
      ((pk / S34) % M40) B_DEN (max 379 (((pk / S17) % S17) + 1)) ((pk / S74) % M64)
      (max 379 (pk % S17)) (pk / S138) rest

lemma verifyBlocks_append {entries : List SmallEntry}
    {a1 b1 cm1 lm1 co1 ab1 a2 b2 cm2 lm2 co2 ab2 a0 b0 cm0 lm0 co0 ab0 : ℕ}
    {l1 l2 : List ℕ}
    (h1 : verifyBlocks entries a1 b1 cm1 lm1 co1 ab1 a0 b0 cm0 lm0 co0 ab0 l1 = true)
    (h2 : verifyBlocks entries a2 b2 cm2 lm2 co2 ab2 a1 b1 cm1 lm1 co1 ab1 l2 = true) :
    verifyBlocks entries a2 b2 cm2 lm2 co2 ab2 a0 b0 cm0 lm0 co0 ab0 (l1 ++ l2) = true := by
  induction l1 generalizing a0 b0 cm0 lm0 co0 ab0 with
  | nil =>
    simp only [verifyBlocks, Bool.and_eq_true, Nat.beq_eq] at h1
    rcases h1 with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact h2
  | cons pk rest ih =>
    simp only [verifyBlocks, List.cons_append, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

def blocksChunk0 : List ℕ := [97388385086072815663, 93943103866164084783, 80882818500460412981, 70813352371744014395, 68646235981558186045, 67954803232529055805, 60532661692736602179, 56368719812984700999, 54479788420201054281, 54072422231148724303, 48551067722886283347, 42764845931554537561, 38517259804231467105, 36675350864455663717, 35814470729202794599, 34200672639298175083, 33443453171821052013, 32018838220822675569, 27815764155302543487, 26798099468724076675, 25395434635287986313, 24957819884923125899, 22965062880438911125, 22601667037554409623, 21573100933705498781, 20040408748520243367, 19214843827240435885, 18208179342181007541, 16870658974962548929, 16268629114116505799, 15177690704920576211, 13920133849839173859, 13497532690236047593, 12970083991591452913, 12023266852145594625, 11394201495021158669, 11008057065796927765, 10734181002925441307, 9917031365687247155, 9608729164253888823, 9395865946501284157, 8746156038793855313, 8395387296682475869, 8122665944359502183, 7767692463623504245, 918180095231756730796180827752973385039100514271615, 2721390101122166216602618381565885802464262816661901, 4465860988461729903843232914125206171479334353240473]
def blocksChunk1 : List ℕ := [6147405132028296193685443799808120030092966127337893, 7781624126542223379405167021680381685832943782986161, 9378259898180518892330316016792678622597132108825019, 10939133454364020278901890485695475545063498556768713, 12455807594223610477733393110365775602446211817275855, 13952932024144123116169835324081785054755402261594591, 15394392704448630885278490746140300521317028866687467, 17492993653829244181768888658442795510896247914234365, 19510679908316543258617683948968196121209760843170333, 20790605787845554482212015687900122571144054917431853, 22645843992938808294426715559106404937534876078703163, 24452034302474870882335334653884993673624967909081681, 26199676890651101380606408120316619096135793810735711, 27905515488337692265855569660080226945706908393276011, 29562943022045802790711256234653932564176049892622979, 31175783759457243040239573854413246096201412933452435, 32748264319344042419831263186657430918454976903250597, 34276285228193776940155358885454595686768338899436221, 35748418328007556374118929174286920715736942079509207, 37173632004240423878030921205928685667983765293368039, 38565963184637423576805209014763871317647738947371769, 39926855075513594984562026449273921765372573654844179, 41236707020180556209128332224864011551263264609010475, 42513390151834740556583635033895703455832047698969403, 43769615661778384184283104923729784211370587561263957, 44989638721786108361086723441253385615843125084685151, 46185554189102318005528231073771662393847012522328947, 47356535384162181323787260205645252250896471888626575, 48492649585020899136904816238013549428130966800827305, 49967627369285999728869153619962470379572673684571079, 51397217655618610663574087656706449585395497939633119, 52786954349548307125706638434230167972299988668384251, 53807662138949664392323084389799632145803782094717961, 55143422483435217569840035492235272240189834112402469, 56445546094748602987519763373421754498064117677818947, 57716700655281153487412643757457991825483281800758357, 58961216354389235894465700424766512197570204306113663, 60162822900796485381417115918302334928319880138720413, 61333142306259269272491018495233664399953517330433213, 62191283818517462247572827951515402053351159317529805, 63318083939616340187487975107849520032590474150544619, 64411315181741706624735420844792779814164633919554825, 65487620625880139202994032540006496918036664067425559, 66549192731466425649394821285759696121083344898884911, 67576110080785866725076064491987566138041004092163429, 68569314618637793411329103044730301257537956307666323, 69542306510207430956425686566194854538119360347506087, 70501569420841081162529771730292477714725564189640127]
def blocksChunk2 : List ℕ := [71442702968541517397788265441226586600658146376943057, 72372859345864764148273441448654229744693869306316275, 73054849666342279440746205085538070764836624947611149, 73949760116944212835234550097242466512275901833414179, 74830269195447881557206298873593653341660060441249345, 75697064437660696748244795743578292774320071868286547, 76554010259574808722773373779819992772139539555288697, 77391383170412057215388079923852722498332767273223837, 78211273375812206680124615861587794856003468643665593, 79016953570763292494283074657385136231870876048033491, 79809140618294907724103924218366396009297816541857527, 80587591404742575725592175137252962827626188319622931, 81349892642420468333234900665682167067504118777120581, 82095841273286976901616068359536830481776647011698517, 82834491010675011320677747867519694674342702445889395, 83559884825517522811781682671653456785892577736525725, 84269769979813901162766005570535386148256296354842563, 84968593739045212334910359989098719904037606773884883, 85660317288060658509964674336056114387742628199139309, 86341408352940339132246548827437437593509578008823829, 87178110802326668130847355491822629173718171489536051, 88001076843235062248945849175842999388070923516119129, 88812380558563405545428515321392782457451036407105667, 89602511641507263108487332122282808565674067148015805, 90377584660566749011881604588798389540646331390494941, 91141370419477754724924481706160344501891835410909433, 91892923659341143279477756667318412280605354402384165, 92633090440114671423272094751256735503304167858243913, 93363565373125230299743628358001733282326728394803551, 94084146512232428896002905990498067330781918163765641, 94652125479561841287723878277651815820014437968513449, 95348665214589274444105823858836418511985244648114667, 96032358785841750634879373059229320830327089996892691, 96702909938372781545037017415607463490052851414731325, 97361897904331889132914905564826131058841901285378663, 98012797715807439050206022058581042840585016554424961, 98658008266748030385380346493858949390440405000915609, 99296880339950138376962841020568790811532388421470909, 99926436236773908673051007268460957262250409577810663, 100548074332764447155092435517391296063597617217145617, 101160533466422710494736433485873671455647865172790061, 101764258890245942829890561050509080860101156111780701, 102359000448760921936785468910704578902001832566852493, 102945175049172397189573997915518797179550258512923577, 103522335239223680101703244182610677364425400714660833, 104091726044430866289609506548746914457679610326420491, 104652904056986478506367387271860862584472003081538625, 105203579647185263582544841714329336917656820162628723]
def blocksChunk3 : List ℕ := [105747714944870501488487011114095718558023469552503957, 106285008001088246412443703933894238157750392471030971, 106814921706571781469148554996027151539495748758539505, 107339143937822947845986554354814494871656130959248655, 107961474018271115588564049935738216076470014284533053, 108472842762043222151008173799867455450115125320224121, 109076830226243070968838802302217355806707854609616291, 109671998629383929572426217389031636464521111947316685, 110261512151027697135444029844915010724324084380995059, 110843590996924459570163315986590953580998250258632225, 111418676847967737812468643975970419937032807506382423, 111985958481796715800532080800888992207317928001277565, 112453566231442039985117233680490201546008701902130865, 113006935464887162290445167378840777781930983790350043, 113552794973260254549483627274432577240734329402429197, 114091806809585948841023768514914076400883135956782919, 114624854373632243702249074439109268622914219598548839, 115150768795882549067542614268219013961839116931174311, 115670438500393066874678661219469609702106072604872659, 116183563132016234719872195585372580614474115189968899, 116690588254414382089152388418389317799002241008013369, 117191148156970099991294606880281450621932998688641145, 117685346539890807312432069337408261113140486036918429, 118175298452543317956279798583207269149692381932949697, 118578764236800159547479335712874030445314584484385021, 119056954629112628716966898876695681994107711031480633, 119528634207012211894167816285833359990004425055408489, 119995192355359208356996512444495688270546348986995105, 120456871982929998237587219719422423175570605842239953, 120912945740466457147808579184975639891317202640048653, 121363480027740515425330481365392171361527495505875505, 121810389833088463524473828443552305056841424472248945, 122251794589025775778738642517640593583634191130432175, 122688038440303906769463026589396120633818986425750221, 123119522025037085255125237457608554161894173960180505, 123544939830770805185976880368065491527287163359728457, 123966921180872412343528631718798546224991611728302957, 124385522928304197231103213771552273946714025623688083, 124800801324605228279827621335399185106011883156149205, 125211347164082563428541380152363788143688736525652985, 125617669877642085892926602999195267957280691911529531, 126019281436821218459881617107613923551591482284971121, 126416669155064895414642849926100671078968519299044529, 126874835164682939903927673699759937901896614121968901, 127326524942768715026179676341564255561443962325439787, 127774729733574088216868477096926027135453718992000357, 128155400145588387403026744461452712963491163977684367, 128595565218083426538397133505618602070726311925913029]
def blocksChunk4 : List ℕ := [129030046425430048723826632756891677072664369656108563, 129460509715180132810599255606426130371960895642146365, 129826200397465163328564570369237968353902184883164783, 130248240707949482268415199743441004108304561146042037, 130666247149880810879982983730054886426271546072766177, 131081528579780087397761561450396657441922153950091023, 131491808248016207378165091191492789135247440308475767, 131896116395533840118519703692183113300687624308398003, 132296761934865403499405124354181961313928987217106921, 132693664242196471101070424968428574270050080806541365, 133030412142407048688456819704959209484616486971119701, 133420085223090743898995628059864269295481234254338191, 133806634820633383260447918415619600644124547062831297, 134190351924217994772297177381196746087866521212819691, 134516475612127029746832079222057613694864756862228787, 134892408006771101541701906387833368886564724613978515, 135264112347032671942844718073798247875552349694073269, 135632422080752740331928211282910072012986087836359173, 135997249049252596336120994502549468962428947177806389, 136358956456058059830547644083224966094943920819411581, 136717276494307634810651679128615933289768956835797681, 137072835143828349168770212246897054931138054270360307, 137424934621968822043479096150430351914581909553158961, 137774451200969817035726679895372678775863949165206361, 138121468496778557748310379564441305220503799669070749, 138464733419023517002499583048710400489765986814270447, 138804257483251996690033489154679745382838834914532397, 139141393202132805338780464658638680018388608037035123, 139474972690518183911669365605582709141353893403958453, 139805060877376227074805749007980437782685092275690779, 140131496889312462352988467536400327364964271514590539, 140455750683082693185863499496797475819235662654217595, 140778191706072945892777983715220189697256134420340133, 141098552857379689660134334294349736861812140567043553, 141416195330762916003439197482723723775344922372480535, 141731655121148980169220144283631459241793700386709071, 142044057614915042697299220758437863885671481413869229, 142353726530026854602305293112879029730554337629970147, 142661220553464358066458753175450605337312344799846171, 142965636020702702818705801613543320086204637006143355, 143267391080819386476713621388828807115463875594166191, 143566934921696282431209295141420307315110119717085171, 143863945497226631270095693487644730398470718325399597, 144201020380371436632446591561587534871176420420362345, 144535267934968320925099928418117587809821143356547267, 144866279106810886780243738023362992194120950209454349, 145193897578128766810217685763484387740608773471740255, 145518548579182957453304064361029465914265972967350707]
def blocksChunk5 : List ℕ := [145840638517708609300215446901490002013799769672917489, 146120749946384782419865454218721562143015298485330465, 146438843222014765059202956392766203446995272424890983, 146754414936008040258138104369401778291530311282336415, 147067455089964877741832188346096507991396942752654071, 147377723804874202084471485122684126044304507728962357, 147685764056492513959977695322857715931158834946909071, 147990912425177639436494423320156477921644669525435349, 148293896359495708864649325560170885909460432167511063, 148594504171365170910787749700964795422774999985300583, 148892787314528834028531365086023101279929607210804399, 149188899472829988173017338281572460686866055444964573, 149483439736275239820652823990116649472076032878191897, 149775757339849967774483755104477555443614906453468545, 150065332962616242414959213401261766942847685500478909, 150352789499929271362820560272766765459520910593762827, 150638221854004043539729112125566325880213222795650635, 150921788550733150131758115514982170560398099413345923, 151203493192035389845253468857789080526736170040829643, 151482891595500838928265693787490773739899571678619447, 151759569874281925832939078187919573923627410173601655, 152034535771526689803932144020524186224130080584902585, 152307670654588106676058079069126796817701891729664013, 152578904067397763985428162958005714734496796096997449, 152848537084302256788308890337059672274949899623999639, 153115766922727479235440304888459222295671067814013151, 153381240577468317397352480362791909541470295458982207, 153644333840561639233462715865603539803203934378928519, 153905804389930589990141186047485841510519132763072981, 154165502784797102875985618997003828967647073622436381, 154423018971254187340436919256966642355316999261137517, 154678926930760051177099846289068868074504400168954555, 154932968991793441969649639428852718113670885415201555, 155184944131952648725938211381343658808412739495930709, 155435385918518842346056454226888383661238523801775011, 155684091347460031461702903941527562381623103954496505, 155931087870296657176749693834998033686141169306053689, 156176416597407145551209437317956774191690576206376083, 156419912736041055468116669461418749265996051532098785, 156661971107302610306908451744760236343851738060959035, 156902054294941397558489784887457183932355304599989661, 157140264893535703063335696426187165820113746352287199, 157376762889676928511262662786468134641258185143758381, 157641360736311262535377646012677657165996048408784511, 157875043202741022662738763855093669893180923703340727, 158136460175266532254963909139736711901741343718911755, 158395954087979786277957602378009149212011176022650711, 158653694803566266900102379915966977239475492506185667]
def blocksChunk6 : List ℕ := [158881198100418462540829216067386525782694422940889081, 159135548054599742001844970467169677314355261950537819, 159388139746945944167092340552847188105055353579909289, 159639203318359924545088369646761166220179885112307951, 159888912102429086146135113968793721468385340852678969, 160137179914787566954984457637988707547340187423617407, 160383816761100605796513110263222716315866252242727387, 160628690193409528016489614834360714465338709563290165, 160871762420314001555055859292167137290319309621572237, 161113485628100781574332831857711440525010064830247631, 161353822300992808702143773591584128687225913919025967, 161592495949124374399949480094012015657809948834149241, 161803466292341867208291891619407616674285994763498443, 162039189954342428132279209045971226991660088808322075, 162273267760020288380723347163300583658580847329686667, 162505867536421032466432493140540468656333116523295969, 162736675865038699658917041152849550176926021519291713, 162965987233485721142380143687925412907181695019922829, 163194289552448863549849099535883526940389266337969621, 163421150094086904868031695445976159941268893134632501, 163646729877097610506622387387548431668036088388269677, 163870830958324352589059973221810122306287688832399075, 164093363139267133364851903542666606980253155116332873, 164314240923398700536116642087848202047248438628333483, 164533389697652356975368982164521404779237476087773217, 164751101082252530136821264390159165920224791473043557, 164967677171804907909253195091977378238842154015144137, 165183049446572969519641672468307944228115667263043869, 165397170208747226748312408681864764841941341646764395, 165610079440079329123445761827097843375604385650719143, 165822099691230396173680799972644893898224094693964271, 166033013960617883871811375424271915650383157757622859, 166242681289761231174397818691451742173250364775742121, 166473904031036227816736638324605240720712685484391185, 166703760049886334925486616740817266040242906849491825, 166932178406944177505401413366695982274384132854135737, 167159535661094356201656329389574841684439256334744589, 167385650846667872950117609364843731439773715812990053, 167610334617096924764322515300722615255074343509966033, 167833521296338452828023747837868064258280983689575713, 168055545006352741557526578298706328487127405326908795, 168276389011127417742776726718438752177799003305557449, 168495872973247289459820027896521817919538402959703599, 168692305380178108168861315503143362510050492090039969, 168909133693597825346216359556044299935247497000009447, 169103280013505835160858268771959805918173662776803161, 169317622748238120844088536983425579365426595104964557, 169530418179564373605799069725278786988674488670765099]
def blocksChunk7 : List ℕ := [169742019455116574319521697758499276815982224202154129, 169952188938502336586357722609743612982003597323419897, 170161198235375721323164576434196923151831138026013017, 170368825754730512473895324456524725929147573607481803, 170575066551724911408319098334253210334335259079754281, 170780221895488584526085279695027536176166636553126533, 170984350953383034965938695958626369799496750500037347, 171166958462478970893019506767933360926694204405072697, 171368621182350807974404616494976238245347095726670773, 171569203596282670559062228528435863699214601688073225, 171768830013158133940805307136354523989723986036671571, 171947656652519314415343785899872316220772322942010541, 172145295076433037476424184461482185014864382451402003, 172341712438723626646548099764586879247952439062709631, 172536928254285376174219869712884515572121297674192373, 172731157821132966404877567433993005380088256152880701, 172924445928919332012167025177587422317418228378388125, 173116756649401712444580530307884814615008857577637625, 173308097985063142537380940835944571993791678886070093, 173498589939349577877391863446927071133592920425645989, 173688081353977122242937982560755833773213663441864711, 173876666166653534719699251530558404315919667844761691, 174064167739448182333607565168383024233404291265743087, 174250346325760664275292071118100683301406246865357141, 174435363099697064056628829918657140907422209343637985, 174619111073083842583071846903198380136321414063868503, 174801762799679219204069684468916027470359030812789445, 174983331316359457322964438033400520552308695328246565, 175164024236441821529037036333252885768441321370831789, 175343630919282886532257355998123678232771936006065125, 175522713267699741972059317527283587765287323890502689, 175701060732342638214521289732680950630603365824220287, 175878361587471554755457934480831529194861839336492293, 176054715952630509542164129521914755668325904531737957, 176230173544543329548746449496362481385578906344639951, 176404750173393013102187921126402719997885577216282141, 176578621265900969581260926276869958478363972980592261, 176751725169566402785509781656520060329104332563828429, 176924053757161484425500767479137099147991380612239167, 177112532508190630996006723051422956360736565534281637, 177300122598566607226814237944933350101375167221616667, 177486612463210409332778049362583691307533716840403091, 177655089964735334127777700731599024423656715134062855, 177839564346219099853257053585824798143042438728929657, 178022929855902088342503455222302822100129237503726047, 178205445956334150581095189944429525637082427125289539, 178370556061362757867919668669684627253838554275402405, 178551393853706465477683307697626617059048685722817301]
def blocksChunk8 : List ℕ := [178731152446784679071439535525684910107248387237499783, 178909987060404513965398867399980383261426755844854773, 179088008854024208810187531316906058290855606812562505, 179265343290939352251512731385397273899492824590734505, 179441735626949948324107464629994574247941259753313563, 179617297882532069828592281523663755301573773764482425, 179791935479876880652740566934229892059587285062931965, 179965746214721059227993014349642229204313407639410253, 180138904509555582711690656787614256731889495763736237, 180311139204741294157603665645321958137480597766297375, 180482493429222509236833065626654059009062421853001641, 180652911172238517833583162060709890230008816865531925, 180822450373912938880302854090220545015565828942092429, 180991238692422517359390311583529679363735504721172703, 181159296624242785582698692781160639356754384330053975, 181326440529357567381339271181164563268191466527807963, 181492851812133332771716830799447005272517221225224727, 181658652231154374293542650064870889935184920708536981, 181823597757728763875508488752721288629789317684419329, 181987752029123620387419522456780648407800299002682247, 182150834666780791296851980377046432106536815249480713, 182313272314270999999241024890112659558390002507996241, 182475034599373082670248278930079775909196114089893065, 182636099696278023679250106239934204550007031811431729, 182796517560048864309782065151523317892383798811843989, 182956219692901379843793254842658003079558426182966769, 183115343137096204976779958785700272006348505028648505, 183273891168055290742752510527102778979976806838460079, 183431514916753691909638580250463023510121240257519431, 183588333901944605140412879943237811671148626525446077, 183744364943965096426646117565440778210265155689144403, 183899485424606835653779683085279128339457083542757581, 184053829038579533731703821350640717823713199691555147, 184207453847615560753358216304791601873363833380299189, 184360336805288550612178704393733517866631520006595111, 184512551858430437629658363003805843160068960695771803, 184664088551127765988382095850944358561205464798487301, 184814978806200389097501237274057168957074165607588721, 184965148080271438574824757689643878510816885156242421, 185114691689513486090159388146803911357478802154218575, 185263620532021950850310916776667714876645092839548103, 185411867633083815368174138137713847906008581521171775, 185559510357468664783848503935814177052495286337955233, 185706521047374164907078116135181416868583055391352349, 185852889571293012730461994070821084545397791407367817, 185998693227789456085882465863054927842577420104918763, 186143893313571753779609947245342455561694041973614417, 186288472176903182887260615361412495723469397463558111]
def blocksChunk9 : List ℕ := [186432295393073076390991752424989738413538423357466699, 186575703643596849368790045879042332375733922918197407, 186718516440180830662384922956745301111652327735060747, 186860803918320220507123455206178511032471920929040753, 187002512710241063956763337258547278569867582138378719, 187143594000309019715305634960585944222989270070487669, 187283984539429315025254222107446363263933143323929349, 187423656892458618538134352160108789722883690247121781, 187562703836420591584743893651229780033785180089904127, 187701073500478800670174475208099803802417800249502821, 187839047289374126602992463745449249557654698725371049, 187976552437168783152263438568744011206159769146649895, 188113516960890210042245260100034296487372332926135699, 188262319332736611659947122465008701537184684194033173, 188410350120402991223514326237576055848608653489106581, 188557652526704882680679713201484750465453157471645471, 188704304739797197798382727360683244901681979324264347, 188850478334644511196581607813801535981276395789512681, 188996211332623589794818860036410947771908082096304209, 189141350854460216503621392140607522741640590929064135, 189273835261960654479162842622152775782998025282416985, 189417686624110132552782016444709352206351188004860369, 189560957851189524808609925702750861463663540880962107, 189703636806715155039615338889445716957638518183457479, 189845766829397723440271195865803922822517690275885867, 189987240553693268259735181092168772734192311163057085, 190116363851765288995425423058776311106969122521904191, 190256545944077967939407606931803226542293095061550265, 190396069404091258813230590809342555493332010880890219, 190534960744255160181702643670861587421764511827129809, 190673356464991888244640173560158890246611509999728191, 190811178241206017750097454191975035952585904762812123, 190936929365195511337606463001451599297811753841620811, 191073548143041668239552761781149032426275863192041429, 191209603765396063999543287331970929087380722829654105, 191345136662115946783661076342388636491137535237847231, 191468899705682965161619697067499191665963174488340799, 191603364165686055844271103734789144217137435812985265, 191737383933498125698563566172914730607248026749532689, 191871001153694659170871908651287595915864836038097533, 192004008022356710053148100970299426728165610265672477, 192136440362843846635378035206563187295556479308954529, 192268338646130316238407174915763909705461955552508953, 192399669493575742961460187816011946435123137557200085, 192530302044058852683174890445186759198430645918793023, 192660516938868452306319917167341899972859200330431927, 192790232977158333399416468407370153084006008746573359, 192919513761002251315672992098430014167386889657941629]
def blocksChunk10 : List ℕ := [193048409387282048835390860539420282434407666061311735, 193176852938430368042625459709699550818242738111283041, 193304849671150991203637094149006895792697737389441005, 193432323414809548730986758351844840796032591281946725, 193559291417987104257068341742743021149391256714379483, 193696397239230109268216365884261214776670422471442771, 193832966994811583053802261047542696632426637134561759, 193968913708340759710803418188848354430090699103699553, 194104358334529757201028997625092685466928467008193265, 194228927525295813471469192166825436412596118515254093, 194363501786502380770497155065532051487133710829126613, 194497555156659177013124037113151400628971755057611841, 194631103946670619865553565113681139042656178861933795, 194763965264292395597121784773737310198430850002617723, 194896260511645322715339052554453131590234854819530237, 195028130922833234951693012956863463034809054034822781, 195159483011390014346917737889673478649044501252441839, 195290358167498749374027004958854852413625169416980343, 195410754196469711987674570276417291134835367946127351, 195540660430149510204232354545872493691223218281154693, 195669972272659405301943817037493576881314723286911259, 195788941035121408197401155583376669775479466306472347, 195917284964659535861784047212508370818162602912942627, 196045139608182126801050574513087183008928564616792757, 196172538347814048155369063795762490307478262236220193, 196299268876976518475875950284390217618170316784569335, 196425505338355852507624352657170363285939155881856123, 196551306498597038103198198628122395119591130258115817, 196676637614184403382956904451397334649338193659727237, 196801465991877038157351059846730066754146194383080961, 196925774827714986189896653418095890870204272542125739, 197049651560481026913115086756471272374521717403586333, 197173109139242239511134198989908219345642068881608601, 197286725729477128799228133677526340910017555056988167, 197409429545141325727531698549593274808565937619505267, 197531719105647206387601989267318809938496006055956739, 197653494821441900242787437071610626769086732283056541, 197774804377442277195123526650349129793417739873980961, 197895669768803636726526195598601963767895263730635425, 198016211006986264729502901640323943159817747960075019, 198136307505240339017919172345667559476144524000138165, 198255870871426222922355312430536950794590192354628687, 198374962742712950319275957717749804725679852474504453, 198493542765205186179942323374954008735951583466919297, 198602670502553705694578309971837578523044751503693289, 198711363464573834457576341839269126370742797490099879, 198819626629210039952958241119547397221593993590249237, 198936597426095809067112724842151706813647201232656263]
def blocksChunk11 : List ℕ := [199053166320693856181173623685313165999742309705357323, 199160407258196465332123977366919621187076060634847399, 199276180866755284542634808636501793315828548598929687, 199391613641874862210904129860850486526952803718044053, 199506663472430831293034353073759833374948090129324563, 199621296335848798280835515021740792252741989689105079, 199735474883258843647768075384954913075828275235429189, 199849264642961589270062351877004014439625724642630583, 199962722978048872067976121506602080081170876869024841, 200075758793112598337336010198359261129030089451412695, 200188429956147414259219612300587027489581479749655899, 200300593492546013185227715240756696219495802778328611, 200412354982398944409094805410103413953604634029235861, 200523690195249651439617395396101634522992698367844163, 200634635110562918956196508467116981799438248014421939, 200745240439884879273665771956254018892363424025452623, 200855452855861678118109191487213244171647731709681881, 200965366918182796127941421626836162225734125964402991, 201074932620214718747848104941727832906667926762987973, 201184096929043118153486274632195249840333482401112683, 201292934723601388136269188662036526682175316669670085, 201401440120325736864944085476162826048533439272362867, 201509571277791434740172049519146514646890370824840161, 201617427940262771914986692665827244809452156930663511, 201724934951092387047420475655147123573267463960962261, 201832127656612970664957297019266690987335334530032987, 201939000120644910233648437381373375389070560699262411, 202045623734145670837121048199381141612891351538116169, 202151868057268993119781808410922610222632951038518989, 202257836252565267197142003598743610083593897685198661, 202363475619889097503832556615322242716962753600989129, 202468791149729120498658729872963939941282405410580565, 202573712692303721053719778472546365565404394852624647, 202678204928110792708853763723783813001712396532361649, 202782294506192398564514696058246849747102884761610829, 202886072547044970673042924845041190179251302511323849, 202989501022322759239881247589341984569216640832154483, 203092542877595371187856704042772592932088564783688693, 203195325394714476274318916728679260071840210240056417, 203297816712535719529520425956118193917001240868728043, 203399996511944182798598103568521584826235869698370977, 203501773218065750609142226909487658396067691797589523, 203603269973873163528841532677974906320607526651604635, 203704473696494871181921007227131246646961864087351079, 203805366354384583981497278573270364838211748874334115, 203905931388542093731174514433583008737075012229312587, 204006148275661284052008516799694137060125763231985897, 204106058026464125898140935979232863955205628457300325]
def blocksChunk12 : List ℕ := [204205632320049564566763619173401906117413435405152769, 204304887370104706820893014091015211623069377530344075, 204403820589046211343485323222103087144976343407702813, 204502438068810457914407108637407345802696971943850955, 204600711205207237980851271728719244025565549775467611, 204698694926714221242451673006782442622412461024916707, 204796360503351058260817321195487100551423131890922873, 204893731799702704613605715498152442749306504812606975, 204990828852291822893069969943569702405297960958736003, 205087657694863785876603398785998857338699643667527429, 205184177797207991809693308858754756206099552335214539, 205280335288738371348181227017333092879192407066982457, 205376195727722172728879261803241131649424214680320213, 205471792829750093836381928265773128097520748380993891, 205567109851492329442558422172143787568238382670854631, 205662173615170167080160752330902393576154813351770721, 205756990030481084359736906687641134236157175968742115, 205851530015162647534978484153645524503035969560820585, 205945780129182933910264787753517660792073219540696093, 206039715400934058287240682290620959179643594744446135, 206133347768632133898124918354216273403185246942707023, 206233905189524302374022746776492296958198177786412493, 206334157413219607419836214690457238019226028360515189, 206434112021971416332295439289381864088012761321094885, 206533764813483055763268357022186462675673591827578761, 206633124113946815070413029542436422575751215144943635, 206732209815278962199298334610285196357100587674943667, 206830983094669699657875001014738116829347066943029555, 206929483165540315056260441677174308918579822740292045, 207027671688379973251759348235563535542855253891662429, 207125582884379079677172256722360833228879871101813503, 207216234210416216231150596144193540025580161243464575, 207313612934309810287846252010232133145936458839933929, 207410708749556019415183458640006954258236614669419673, 207507515234585573663258502364506139310343089390011713, 207604004947286158808978131298991458423489782466921943, 207700150250762389285891129339891505945641120046696087, 207795979551285360009911774106768991186576226214135597, 207891503557394156000388487561486167211337158147622869, 207986737400492843604049461429158024967914755970746475, 208074912365367747680660158131367679178245527342860519, 208169671303643958059571146209481763147282944948095327, 208264183464312945710141198321534590846220002442791395, 208358426728868414066233777818406560401949717702822527, 208452411368894221913626969883521132420682452604472073, 208539432674754557901076560042517490021051763637537715, 208632875174604911528463655120010442379429974015659073, 208726033997129069165516038077355924063511892618300681]
def blocksChunk13 : List ℕ := [208818870348090062900745600270778629399111953145843091, 208911445475090783923713417032831254381835046214618657, 209003746617226690662552764721367456266640024272555721, 209095790007349592785233704353608454481401043311578975, 209187595326215577138713856173219652674156793040654289, 209279147889829277921704359140249138985156562132848769, 209370416384111495816257126908869050971100621442044207, 209461407574202356282965641931923404688212018060775857, 209552155308800130110301163379280418840341208653550169, 209642656249065122105660906686279512109136767154574051, 209732896552855097712353221208509533514323420964115335, 209822829831135552549454215636496746784227674398577723, 209912515259979218349292075459407980914185237602686129, 210001992248635801496303715581457390831366915801666869, 210091258748224336875373771591883375222699199366878663, 210180251226709347022580774849076680172101218890602117, 210268968779516854822716523065145007274886987169322773, 210357435827008200097999613775779558726328751415809971, 210445648964835248635169202370820570331702857767770197, 210533580237620097501193298205097135051524363962210597, 210621253172997380289692667076658685520338970046028177, 210708721780235925548224778750259191304074771788388885, 210796002576870493369552628538164137363845599094299295, 210883039797797019965442124225347694438855539710155579, 210969842717337914774986830441721250780908871590534093, 211056377949186920735455434536823819081808726025755781, 211142718180532317595155782795553227960578008382102777, 211228840906786157742925455746925863837913374330379657, 211314752583317277865996341933093502116041794962513433, 211400463057646928834255516689420157266008280395079319, 211485970312951466755560953331238310212641542650650411, 211571275695289933847479739329882482816125795146063787, 211656375094356230705833653905570670718111719105159221, 211741217006927770467889891792723114882517036552610041, 211825806676815717082050335395739996195806018573623683, 211910213387208665227041385089667859864744145171964419, 211994395614815953526082079674517704274687523355812539, 212078356758062080749134886218707591185340736468869947, 212162132309976826932585772186928200296751218180678609, 212245678495939613079346527255666999053072639976465491, 212329012681958864257825650516318242353510525441336583, 212412106341896980110032690941050244972237138107753891, 212494933589467073154185129271999952893839254552503907, 212577570173331599924353910270246360521041207599490773, 212660034152215883217925289452231585385662976204662613, 212742294151759021852072419978763151688878140093294587, 212824368849183568740021260950615743289434456614692981, 212906234216830369039874852083312547906111208944757007]
def blocksChunk14 : List ℕ := [212987913937393925303779957642508277342155495032940949, 213069335480488072460626115659944579591216108740209265, 213150526194143855927462126489794955301178137797913333, 213231518783797905924268329726915965194992809735023531, 213312275401949578250929378426102660891120763152297053, 213392783350763626350470134338730597482434907993206003, 213473117795947089301580948279498044136221903259102585, 213553245085327013377579426939157793336574418294861327, 213633168364702268146303914792847575586313051453976277, 213712829329471430336885683379166203901774504001728411, 213792268803587729865914864611090630564186091848134703, 213871526648936310819293085933178447465616501550543035, 213950624946042512892022638120683351227521972313977143, 214029494572352796663456494607393288271715584249623049, 214108161196024885642574745639367329540857354985861761, 214186648102869707676261140561567011110959817295852299, 214264925257964870068414192515114265839461271211799511, 214342972672873692061157619147018985336307851462898815, 214420833945901485925656237475768034644818710009410839, 214498484719407757710418166528649668810364914941490633, 214575936463641420622263085379942080380424006449165921, 214653181142668322028134486841878379561046800697063213, 214730206767050324568035419018376282311509926834272159, 214807088289940489647160258944500993220466123023775783, 214883805547632217212572509327589381786602694538098849, 214960385337955354736156687570394526856562564845730077, 215036809177425073216932318707104113821234725774358953, 215113016947413707141128734729548526084733403165817453, 215189010852907438013670959223989593492960250022001435, 215264793961652527207422242540766018995605586947537891, 215340348678709462225439392550268299956828774790265977, 215415721798707550747028225436200486535933016368676145, 215490890650848603603286309765726756891888504874139109, 215565874306102706118975097828430683707861342786616931, 215640711220362707441453719733252346898378634733485813, 215715359188771421063929494023380584791464101884133263, 215789831334620498034370548713878189314987899336720427, 215864158389730618502838824916532678927897094283264165, 215938340464560161030698406884973432733351775840960815, 216012350188428885858880450554439183131224901833916873, 216086177336445119461193013948536070364632775802159737, 216159788893400942844267700730666443084160322060354373, 216233206216789722469748006655272865478518522172867553, 216306461000500224318026102603728228037773922504475785, 216379533631027046281306418294683680503950504086668579, 216452439792414596657503077992414022640229421191202209, 216525180721657335677556324053847695424985201771218501, 216597775656632488511395936376776141644064965844731591]
def blocksChunk15 : List ℕ := [216670199563011324089693462287815925316473441320896357, 216742481487514463498678086913435073446984218977961959, 216814615329145849221484260055229928095054441989212309, 216886584801044054312512706512691353874477497160501517, 216958404427614736746073728523117236450019823199914387, 217030061761557584304757159991454759630800516982180427, 217101525504473609138334610879736305768986868189432613, 217172777624119623372552161452723298152864866760068019, 217243871637057366325068518081260643806961623358442599, 217314805693718783092553418583401142264256868621159695, 217385577011040562727138624084487594891466943991057819, 217461207617881857506687747937567670465381099452698189, 217536652495405910541208583459404178444970218503737095, 217611914977922577944275752054012426707896659717066619, 217686946759230166548732305416833128296842558646194311, 217761772527647407703070451343486813090692065393054005, 217836409385058275530370722474456370570265205017088485, 217910894906127734692308202507261695817597897861435997, 217985227201564527900725474862237859850476158678930199, 218059378246997821764632593554476625233452855960212397, 218133362899253757373984317982298257150243380955386977, 218207142301722970295203925489900115687700910920897799, 218280783919386423239482645055795009155834978307872147, 218354253169711948728926146391211278610950521603692101, 218427556720622361124325144637490045717309747752015551, 218495862842137820940424577115267528147905056536205111, 218568891118573137907154732871168348668350812601391117, 218641725214754130317476607803016652726924275037968553, 218714406701012093740139006912789527394010394320640307, 218786945086175711342203325830578961628764996787706315, 218859321019818684529866584554017745328856480909826655, 218931526608174111310819124658735304461088148115102509, 219003538794013702123064278855487941510595310365383647, 219075399684280434086054116922886588112305512556207259, 219147087744468775724764589846617110990209331047111949, 219218644044537052426967927990340865768682140314049965, 219289986550148703966424818841801572122682757624045203, 219361151073512926033826333048441512457379272810766155, 219432158829258936162468641079546482959149320583192529, 219503014133277828555398533996862271874363126404030603, 219573689311738608411005061152291172380959448504934723, 219644195662756311934977349905848979642459534695277017, 219714564571493763765580513802474130199532321171513979, 219784779077537342132696842302588976502322468911522591, 219854836986354339843491698040425914037248600271168473, 219924741089370847295300688191779604591060013067740265, 219966619192205767681701525124257102676021925675214001]
def allBlocks : List ℕ :=
  (blocksChunk0 ++ (blocksChunk1 ++ (blocksChunk2 ++ (blocksChunk3 ++ (blocksChunk4 ++ (blocksChunk5 ++ (blocksChunk6 ++ (blocksChunk7 ++ (blocksChunk8 ++ (blocksChunk9 ++ (blocksChunk10 ++ (blocksChunk11 ++ (blocksChunk12 ++ (blocksChunk13 ++ (blocksChunk14 ++ blocksChunk15)))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_0 :
    verifyBlocks smallTableLit 406072387 1000000000000 390 17849150537448 409 12816392489 1 156 379 0 379 0 blocksChunk0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_1 :
    verifyBlocks smallTableLit 93173411 1000000000000 1440 1034989950727996 1471 202329581490 406072387 1000000000000 390 17849150537448 409 12816392489 blocksChunk1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_2 :
    verifyBlocks smallTableLit 38890778 1000000000000 3122 2705853479383185 3187 301919466703 93173411 1000000000000 1440 1034989950727996 1471 202329581490 blocksChunk2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_3 :
    verifyBlocks smallTableLit 20800714 1000000000000 5508 5070311655677529 5573 369051172985 38890778 1000000000000 3122 2705853479383185 3187 301919466703 blocksChunk3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_4 :
    verifyBlocks smallTableLit 12789683 1000000000000 8540 8051402701627545 8627 417617753405 20800714 1000000000000 5508 5070311655677529 5573 369051172985 blocksChunk4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_5 :
    verifyBlocks smallTableLit 8689766 1000000000000 12114 11615761591700673 12227 455313774362 12789683 1000000000000 8540 8051402701627545 8627 417617753405 blocksChunk5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_6 :
    verifyBlocks smallTableLit 6271304 1000000000000 16320 15840271274766131 16427 486528439606 8689766 1000000000000 12114 11615761591700673 12227 455313774362 blocksChunk6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_7 :
    verifyBlocks smallTableLit 4718080 1000000000000 21150 20600536347412398 21269 512417370133 6271304 1000000000000 16320 15840271274766131 16427 486528439606 blocksChunk7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_8 :
    verifyBlocks smallTableLit 3691088 1000000000000 26438 25919595784160056 26591 534621695965 4718080 1000000000000 21150 20600536347412398 21269 512417370133 blocksChunk8 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_9 :
    verifyBlocks smallTableLit 2973603 1000000000000 32300 31658861012307902 32381 553651852025 3691088 1000000000000 26438 25919595784160056 26591 534621695965 blocksChunk9 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_10 :
    verifyBlocks smallTableLit 2439806 1000000000000 38672 38058044875905880 38791 570920035269 2973603 1000000000000 32300 31658861012307902 32381 553651852025 blocksChunk10 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_11 :
    verifyBlocks smallTableLit 2053414 1000000000000 45282 44688627188341750 45413 585755659616 2439806 1000000000000 38672 38058044875905880 38791 570920035269 blocksChunk11 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_12 :
    verifyBlocks smallTableLit 1752927 1000000000000 52268 51672884407519067 52489 599014340413 2053414 1000000000000 45282 44688627188341750 45413 585755659616 blocksChunk12 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_13 :
    verifyBlocks smallTableLit 1524188 1000000000000 59498 59018770298223411 59663 611010926701 1752927 1000000000000 52268 51672884407519067 52489 599014340413 blocksChunk13 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_14 :
    verifyBlocks smallTableLit 1337217 1000000000000 67140 66448263857981629 67271 621605131067 1524188 1000000000000 59498 59018770298223411 59663 611010926701 blocksChunk14 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ver_chunk_15 :
    verifyBlocks smallTableLit A_END B_DEN 74844 74177849096256598 74929 631273237866 1337217 1000000000000 67140 66448263857981629 67271 621605131067 blocksChunk15 = true := by decide +kernel

lemma full_ver_true :
    verifyBlocks smallTableLit A_END B_DEN 74844 74177849096256598 74929 631273237866 1 156 379 0 379 0 allBlocks = true :=
  (verifyBlocks_append ver_chunk_0 (verifyBlocks_append ver_chunk_1 (verifyBlocks_append ver_chunk_2 (verifyBlocks_append ver_chunk_3 (verifyBlocks_append ver_chunk_4 (verifyBlocks_append ver_chunk_5 (verifyBlocks_append ver_chunk_6 (verifyBlocks_append ver_chunk_7 (verifyBlocks_append ver_chunk_8 (verifyBlocks_append ver_chunk_9 (verifyBlocks_append ver_chunk_10 (verifyBlocks_append ver_chunk_11 (verifyBlocks_append ver_chunk_12 (verifyBlocks_append ver_chunk_13 (verifyBlocks_append ver_chunk_14 ver_chunk_15)))))))))))))))

set_option maxRecDepth 200000 in
lemma evalSmallList_sound {a_lo b_lo a_hi b_hi p_min p_out : ℕ} {ps : List ℕ} {smLm smAb : ℕ}
    {m : ℕ} {e : ℝ}
    (hm : 0 < m) (hb_lo : 0 < b_lo) (hb_hi : 0 < b_hi)
    (he_pos : 0 < e) (he_lo : (a_lo : ℝ) / b_lo ≤ e) (he_hi : e ≤ (a_hi : ℝ) / b_hi)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    (hp_all : ∀ p ∈ ps, p.Prime)
    (hsp : ∀ p ∈ ps, p ∈ smallPrimes)
    (hmin_mem : ∀ q : ℕ, q.Prime → q ≤ p_min → 1 ≤ m.factorization q)
    (hout_zero : ∀ q : ℕ, q.Prime → p_out ≤ q → m.factorization q = 0)
    (heval : evalSmallList a_lo b_lo a_hi b_hi p_min p_out (ps.map mkSmallEntry) = some (smLm, smAb)) :
    (smLm : ℝ) / SCALE ≤ ((ps.map (fun p => (m.factorization p : ℝ) * Real.log (p : ℝ))).sum) ∧
    ((ps.map (fun p => Real.log ((σ 1 (p ^ m.factorization p) : ℝ) / (p : ℝ) ^ m.factorization p))).sum) ≤
      (smAb : ℝ) / SCALE := by
  induction ps generalizing smLm smAb with
  | nil =>
    simp [evalSmallList] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp
  | cons p tl ih =>
    have hp : p.Prime := hp_all p (List.mem_cons.mpr (Or.inl rfl))
    have hp_in_sp : p ∈ smallPrimes := hsp p (List.mem_cons.mpr (Or.inl rfl))
    have htl_pr : ∀ q ∈ tl, q.Prime := fun q hq => hp_all q (List.mem_cons.mpr (Or.inr hq))
    have htl_sp : ∀ q ∈ tl, q ∈ smallPrimes := fun q hq => hsp q (List.mem_cons.mpr (Or.inr hq))
    rw [List.map_cons, evalSmallList] at heval
    set ent := mkSmallEntry p
    set cm0 := match ent.candsMin.find? (fun x => natBlt (a_hi * ent.logPHi) (b_hi * (x / 64))) with
      | some x => x % 64
      | none => 0
    set cm := if Nat.ble ent.p p_min && natBlt cm0 1 then 1 else cm0
    set abOpt : Option ℕ :=
      if Nat.ble p_out ent.p then some 0
      else match ent.candsMax.find? (fun x => natBlt (b_lo * (x / B48)) (a_lo * ent.logPLo)) with
        | some x => some (x % B48)
        | none => none
    cases hab : abOpt with
    | none => rw [hab] at heval; simp at heval
    | some ab =>
      cases hrest : evalSmallList a_lo b_lo a_hi b_hi p_min p_out (tl.map mkSmallEntry) with
      | none => rw [hab, hrest] at heval; simp at heval
      | some pair =>
        rcases pair with ⟨restLm, restAb⟩
        rw [hab, hrest] at heval
        injection heval with heval
        rcases Prod.mk.inj heval with ⟨rfl, rfl⟩
        obtain ⟨ih_lm, ih_ab⟩ := ih htl_pr htl_sp hrest
        have hcm0_le : cm0 ≤ m.factorization p := by
          dsimp [cm0]
          cases hfind : ent.candsMin.find? (fun x => natBlt (a_hi * ent.logPHi) (b_hi * (x / 64))) with
          | none => exact Nat.zero_le _
          | some x =>
            dsimp only
            have hmem := List.mem_of_find?_eq_some hfind
            have hsat_b := List.find?_some hfind
            simp only [natBlt, Nat.ble_eq] at hsat_b
            dsimp [ent, mkSmallEntry] at hmem hsat_b
            obtain ⟨d, hd_mem, hd_eq⟩ := List.mem_map.mp hmem
            have hd_lt_mx : d < maxExpFor p := List.mem_range.mp (List.mem_reverse.mp hd_mem)
            have hd_le_25 := maxExpFor_le_25 p
            have hcm_lt_64 : d + 1 < 64 := by omega
            subst hd_eq
            rw [pack_mod hcm_lt_64]
            rw [pack_div hcm_lt_64] at hsat_b
            exact val_ge_of_log hm hp hb_hi he_pos he_hi (by omega) hmax
        have hcm_le : cm ≤ m.factorization p := by
          dsimp [cm]
          by_cases hc1 : (Nat.ble ent.p p_min && natBlt cm0 1) = true
          · rw [if_pos hc1]
            simp only [Bool.and_eq_true, Nat.ble_eq] at hc1
            exact hmin_mem p hp hc1.1
          · rw [if_neg hc1]; exact hcm0_le
        have hlm_head : ((cm * ent.logPLo : ℕ) : ℝ) / SCALE ≤ (m.factorization p : ℝ) * Real.log (p : ℝ) := by
          have hl := logLo_sound (by decide : 0 < 1) hp.one_le
          simp only [Nat.cast_one, div_one] at hl
          have hcmR : (cm : ℝ) ≤ m.factorization p := by exact_mod_cast hcm_le
          have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
          dsimp [ent, mkSmallEntry]
          calc ((cm * logLo p 1 : ℕ) : ℝ) / SCALE
              = (cm : ℝ) * ((logLo p 1 : ℝ) / SCALE) := by push_cast; ring
            _ ≤ (cm : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg cm)
            _ ≤ (m.factorization p : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hcmR hlp_nn
        have hab_head : Real.log ((σ 1 (p ^ m.factorization p) : ℝ) / (p : ℝ) ^ m.factorization p) ≤ (ab : ℝ) / SCALE := by
          dsimp [abOpt] at hab
          by_cases hpout : Nat.ble p_out ent.p = true
          · rw [if_pos hpout] at hab
            simp at hab; subst hab
            have hz : m.factorization p = 0 := hout_zero p hp (Nat.ble_eq.mp hpout)
            rw [hz, pow_zero, show σ 1 1 = 1 by decide]; simp
          · rw [if_neg hpout] at hab
            cases hfind2 : ent.candsMax.find? (fun x => natBlt (b_lo * (x / B48)) (a_lo * ent.logPLo)) with
            | none => simp [hfind2] at hab
            | some x =>
              simp [hfind2] at hab; subst hab
              have hmem2 := List.mem_of_find?_eq_some hfind2
              have hsat2_b := List.find?_some hfind2
              simp only [natBlt, Nat.ble_eq] at hsat2_b
              dsimp [ent, mkSmallEntry] at hmem2 hsat2_b
              obtain ⟨d, hd_mem, hd2_eq⟩ := List.mem_map.mp hmem2
              have hab_lt_b : natBlt (if Nat.beq d 0 then 0 else logHi (sig1Pow p d) (p ^ d)) B48 = true :=
                List.all_eq_true.mp (List.all_eq_true.mp sp_ab_lt_b48_ok p hp_in_sp) d hd_mem
              have hab_lt : (if Nat.beq d 0 then 0 else logHi (sig1Pow p d) (p ^ d)) < B48 := by
                simp only [natBlt, Nat.ble_eq] at hab_lt_b; omega
              subst hd2_eq
              rw [pack_mod hab_lt]
              rw [pack_div hab_lt] at hsat2_b
              have hle_d : m.factorization p ≤ d := val_le_of_log hm hp hb_lo he_lo (by omega) hmax
              by_cases hd0 : d = 0
              · subst hd0
                have hz : m.factorization p = 0 := by omega
                rw [hz, pow_zero, show σ 1 1 = 1 by decide]; simp
              · have hbeq0 : Nat.beq d 0 = false := Bool.eq_false_iff.mpr (fun hh => hd0 (Nat.beq_eq.mp hh))
                rw [hbeq0]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmono := sigma_abundancy_mono hp hle_d
                have hpos_c : 0 < (σ 1 (p ^ m.factorization p) : ℝ) / (p : ℝ) ^ m.factorization p := by
                  have : (0 : ℝ) < σ 1 (p ^ m.factorization p) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
                  have : (0 : ℝ) < (p : ℝ) ^ m.factorization p := pow_pos (by exact_mod_cast hp.pos) _
                  positivity
                have hlog_m := Real.log_le_log hpos_c hmono
                have hhi_d := logHi_sound (pow_pos hp.pos d) (pow_le_sig1Pow p d)
                have hcast_eq : ((sig1Pow p d : ℝ) / ((p ^ d : ℕ) : ℝ)) = (σ 1 (p ^ d) : ℝ) / (p : ℝ) ^ d := by
                  rw [sig1Pow_eq hp, Nat.cast_pow]
                rw [hcast_eq] at hhi_d
                exact hlog_m.trans hhi_d
        simp only [List.map_cons, List.sum_cons]
        refine ⟨?_, ?_⟩
        · calc ((cm * ent.logPLo + restLm : ℕ) : ℝ) / SCALE
              = ((cm * ent.logPLo : ℕ) : ℝ) / SCALE + (restLm : ℝ) / SCALE := by push_cast; ring
            _ ≤ _ := add_le_add hlm_head ih_lm
        · calc _ ≤ (ab : ℝ) / SCALE + (restAb : ℝ) / SCALE := add_le_add hab_head ih_ab
            _ = ((ab + restAb : ℕ) : ℝ) / SCALE := by push_cast; ring

set_option maxRecDepth 200000 in
lemma single_block_robin {m a_lo a_hi b_hi p_min p_out accLm accAb smLm smAb : ℕ} {e : ℝ}
    (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_pos : 0 < e)
    (he_end : (A_END : ℝ) / B_DEN ≤ e)
    (he_lo : (a_lo : ℝ) / B_DEN ≤ e)
    (he_hi : e ≤ (a_hi : ℝ) / b_hi)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    (hinv_lm : accLm = ∑ q ∈ (Finset.Ico 379 (max 379 (p_min + 1))).filter Nat.Prime, logLo q 1)
    (hinv_ab : accAb = ∑ q ∈ (Finset.Ico 379 (max 379 p_out)).filter Nat.Prime, logHi (q + 1) q)
    (hp_min : p_min.Prime) (hp_out : p_out.Prime) (hb_hi : 0 < b_hi)
    (hchk_min : a_hi * logHi p_min 1 < b_hi * logLo (p_min + 1) p_min)
    (hchk_out : B_DEN * logHi (p_out + 1) p_out < a_lo * logLo p_out 1)
    (heval : evalSmallList a_lo B_DEN a_hi b_hi p_min p_out (smallPrimes.map mkSmallEntry) = some (smLm, smAb))
    (htot3 : 3 * SCALE ≤ smLm + accLm)
    (hl2_ge : SCALE ≤ logLo (smLm + accLm) SCALE)
    (hfinal : smAb + accAb < GAMMA_LO + logLo (logLo (smLm + accLm) SCALE) SCALE) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hpmin_fac : 1 ≤ m.factorization p_min := by
    have h1 : sig1Pow p_min 1 = p_min + 1 := by simp [sig1Pow]; omega
    have h0 : p_min * sig1Pow p_min 0 = p_min := by simp [sig1Pow]
    refine val_ge_of_log hm0 hp_min hb_hi he_pos he_hi ?_ hmax
    rwa [h1, h0]
  have hpmin_mem : p_min ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hmin_all : ∀ q : ℕ, q.Prime → q ≤ p_min → 1 ≤ m.factorization q := by
    intro q hq hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hpmin_fac
    · have hqm : q ∈ m.primeFactors := hconsec q p_min hq hpmin_mem hlt
      have hne : m.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      omega
  have hpout_zero : m.factorization p_out = 0 := by
    have h1 : sig1Pow p_out 1 = p_out + 1 := by simp [sig1Pow]; omega
    have h0 : p_out * sig1Pow p_out 0 = p_out := by simp [sig1Pow]
    have hle0 : m.factorization p_out ≤ 0 := by
      refine val_le_of_log hm0 hp_out (by unfold B_DEN; omega) he_lo ?_ hmax
      rwa [h1, h0]
    omega
  have hpout_not_mem : p_out ∉ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; simp [hpout_zero]
  have hout_all : ∀ q : ℕ, q.Prime → p_out ≤ q → m.factorization q = 0 := by
    intro q hq hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hpout_zero
    · by_contra hne
      have hqm : q ∈ m.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
      exact hpout_not_mem (hconsec p_out q hp_out hqm hlt)
  obtain ⟨hsm_lm, hsm_ab⟩ := evalSmallList_sound hm0 (by unfold B_DEN; omega) hb_hi he_pos he_lo he_hi
    hmax smallPrimes_all_prime (fun q hq => hq) hmin_all hout_all heval
  rw [← List.sum_toFinset (fun p => (m.factorization p : ℝ) * Real.log (p : ℝ)) sp_nodup_ok, smallPrimes_toFinset_eq] at hsm_lm
  rw [← List.sum_toFinset (fun p => Real.log ((σ 1 (p ^ m.factorization p) : ℝ) / (p : ℝ) ^ m.factorization p)) sp_nodup_ok, smallPrimes_toFinset_eq] at hsm_ab
  set S_sm := (Finset.Ico 2 379).filter Nat.Prime
  set S_tl_lm := (Finset.Ico 379 (max 379 (p_min + 1))).filter Nat.Prime
  set S_tl_ab := (Finset.Ico 379 (max 379 p_out)).filter Nat.Prime
  have hdisj_lm : Disjoint S_sm S_tl_lm := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hdisj_ab : Disjoint S_sm S_tl_ab := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  have htl_lm_le : (accLm : ℝ) / SCALE ≤ ∑ q ∈ S_tl_lm, (m.factorization q : ℝ) * Real.log (q : ℝ) := by
    rw [hinv_lm, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq_ico, hq_pr⟩ := Finset.mem_filter.mp hq
    have hq_le_min : q ≤ p_min := by
      have := (Finset.mem_Ico.mp hq_ico).2; have := (Finset.mem_Ico.mp hq_ico).1; omega
    have h1f : (1 : ℝ) ≤ m.factorization q := by exact_mod_cast hmin_all q hq_pr hq_le_min
    have hlq := logLo_sound (by decide : 0 < 1) hq_pr.one_le
    simp only [Nat.cast_one, div_one] at hlq
    calc (logLo q 1 : ℝ) / SCALE ≤ 1 * Real.log (q : ℝ) := by simpa using hlq
      _ ≤ (m.factorization q : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right h1f (Real.log_nonneg (by exact_mod_cast hq_pr.one_le))
  have hlm_tot : ((smLm + accLm : ℕ) : ℝ) / SCALE ≤ Real.log (m : ℝ) := by
    rw [log_m_eq_sum hm0]
    have hunion_le : ∑ q ∈ S_sm ∪ S_tl_lm, (m.factorization q : ℝ) * Real.log (q : ℝ) ≤
        ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log (q : ℝ) := by
      have hinter : ∑ q ∈ S_sm ∪ S_tl_lm, (m.factorization q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ (S_sm ∪ S_tl_lm) ∩ m.primeFactors, (m.factorization q : ℝ) * Real.log (q : ℝ) := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro q hqU hqNot
        have hnot_mp : q ∉ m.primeFactors := fun hm_in => hqNot (Finset.mem_inter.mpr ⟨hqU, hm_in⟩)
        have hfz : m.factorization q = 0 := by
          by_contra hne
          exact hnot_mp (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
        simp [hfz]
      rw [hinter]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun q hq _ => ?_
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hq_pr.one_le))
    rw [Finset.sum_union hdisj_lm] at hunion_le
    calc ((smLm + accLm : ℕ) : ℝ) / SCALE
        = (smLm : ℝ) / SCALE + (accLm : ℝ) / SCALE := by push_cast; ring
      _ ≤ _ := (add_le_add hsm_lm htl_lm_le).trans hunion_le
  have htl_ab_le : ∑ q ∈ S_tl_ab, Real.log ((σ 1 (q ^ m.factorization q) : ℝ) / (q : ℝ) ^ m.factorization q) ≤
      (accAb : ℝ) / SCALE := by
    rw [hinv_ab, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq_ico, hq_pr⟩ := Finset.mem_filter.mp hq
    have hq379 : 379 ≤ q := (Finset.mem_Ico.mp hq_ico).1
    have hfq1 : m.factorization q ≤ 1 := factorization_le_one_of_ge_379 hm0 hq_pr hq379 he_end hmax
    have hmono := sigma_abundancy_mono hq_pr hfq1
    have hpos_c : 0 < (σ 1 (q ^ m.factorization q) : ℝ) / (q : ℝ) ^ m.factorization q := by
      have hp1 : (0 : ℝ) < σ 1 (q ^ m.factorization q) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq_pr.ne_zero))
      have hp2 : (0 : ℝ) < (q : ℝ) ^ m.factorization q := pow_pos (by exact_mod_cast hq_pr.pos) _
      exact div_pos hp1 hp2
    have hl_le := Real.log_le_log hpos_c hmono
    have hs1 : (σ 1 (q ^ 1) : ℝ) / (q : ℝ) ^ 1 = ((q + 1 : ℕ) : ℝ) / q := by
      rw [sig1_pp hq_pr]; simp [Finset.sum_range_succ]; ring
    rw [hs1] at hl_le
    exact hl_le.trans (logHi_sound hq_pr.pos (by omega))
  have hab_tot : Real.log ((σ 1 m : ℝ) / m) ≤ ((smAb + accAb : ℕ) : ℝ) / SCALE := by
    rw [log_abundancy_eq_sum hm0]
    have hsub_ab : m.primeFactors ⊆ S_sm ∪ S_tl_ab := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_lt : q < p_out := by
        by_contra! hge
        have hfz := hout_all q hq_pr hge
        have hne := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact hne hfz
      by_cases h379 : q < 379
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_pr.two_le, h379⟩, hq_pr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hq_pr⟩)
    have hunion_ge : ∑ q ∈ m.primeFactors, Real.log ((σ 1 (q ^ m.factorization q) : ℝ) / (q : ℝ) ^ m.factorization q) ≤
        ∑ q ∈ S_sm ∪ S_tl_ab, Real.log ((σ 1 (q ^ m.factorization q) : ℝ) / (q : ℝ) ^ m.factorization q) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_ab fun q hq _ => ?_
      have hq_pr : q.Prime := by
        rcases Finset.mem_union.mp hq with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exact (Finset.mem_filter.mp h2).2
      have hge1 := sigma_abundancy_mono hq_pr (Nat.zero_le (m.factorization q))
      rw [pow_zero, show σ 1 1 = 1 by decide] at hge1
      simp only [Nat.cast_one, pow_zero, div_one] at hge1
      exact Real.log_nonneg hge1
    rw [Finset.sum_union hdisj_ab] at hunion_ge
    calc _ ≤ _ := hunion_ge
      _ ≤ (smAb : ℝ) / SCALE + (accAb : ℝ) / SCALE := add_le_add hsm_ab htl_ab_le
      _ = ((smAb + accAb : ℕ) : ℝ) / SCALE := by push_cast; ring
  set totLm := smLm + accLm
  set l2 := logLo totLm SCALE
  set l3 := logLo l2 SCALE
  have hsc_pos_nat : 0 < SCALE := by unfold SCALE; omega
  have hsc_le_tot : SCALE ≤ totLm := by dsimp [totLm]; omega
  have hl2_sound : (l2 : ℝ) / SCALE ≤ Real.log (Real.log (m : ℝ)) := by
    have h1 := logLo_sound hsc_pos_nat hsc_le_tot
    have hpos : 0 < (totLm : ℝ) / SCALE := div_pos (by exact_mod_cast (lt_of_lt_of_le hsc_pos_nat hsc_le_tot)) scale_pos_real
    exact h1.trans (Real.log_le_log hpos hlm_tot)
  have hl3_sound : (l3 : ℝ) / SCALE ≤ Real.log (Real.log (Real.log (m : ℝ))) := by
    have h1 := logLo_sound hsc_pos_nat hl2_ge
    have hpos : 0 < (l2 : ℝ) / SCALE := div_pos (by exact_mod_cast (lt_of_lt_of_le hsc_pos_nat hl2_ge)) scale_pos_real
    exact h1.trans (Real.log_le_log hpos hl2_sound)
  have hgam := gamma_gt_lo
  have hfinR : ((smAb + accAb : ℕ) : ℝ) / SCALE < (GAMMA_LO : ℝ) / SCALE + (l3 : ℝ) / SCALE := by
    rw [← add_div, div_lt_div_iff_of_pos_right scale_pos_real]
    exact_mod_cast hfinal
  have hlog_robin : Real.log ((σ 1 m : ℝ) / m) < eulerMascheroniConstant + Real.log (Real.log (Real.log (m : ℝ))) :=
    by linarith
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hsig_pos : (0 : ℝ) < σ 1 m := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 m hm0.ne')
  have hll_pos : 0 < Real.log (Real.log (m : ℝ)) := by
    have : (1 : ℝ) ≤ (l2 : ℝ) / SCALE := by
      rw [one_le_div scale_pos_real]; exact_mod_cast hl2_ge
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_robin
  rw [Real.exp_log (div_pos hsig_pos hmR_pos), Real.exp_add, Real.exp_log hll_pos, div_lt_iff₀ hmR_pos] at hexp
  linarith

set_option maxRecDepth 200000 in
lemma verifyBlocks_sound {bls : List ℕ} {cmT lmT coT abT a_hi b_hi curMin accLm curOut accAb : ℕ}
    {m : ℕ} {e : ℝ} {entries : List SmallEntry}
    (hent : entries = smallPrimes.map mkSmallEntry)
    (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_pos : 0 < e)
    (he_end : (A_END : ℝ) / B_DEN < e)
    (he_hi : e ≤ (a_hi : ℝ) / b_hi)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    (hcm_ge : 379 ≤ curMin) (hco_ge : 379 ≤ curOut)
    (hinv_lm : accLm = ∑ q ∈ (Finset.Ico 379 curMin).filter Nat.Prime, logLo q 1)
    (hinv_ab : accAb = ∑ q ∈ (Finset.Ico 379 curOut).filter Nat.Prime, logHi (q + 1) q)
    (hver : verifyBlocks entries A_END B_DEN cmT lmT coT abT a_hi b_hi curMin accLm curOut accAb bls = true) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  induction bls generalizing a_hi b_hi curMin accLm curOut accAb with
  | nil =>
    simp only [verifyBlocks, Bool.and_eq_true, Nat.beq_eq] at hver
    rcases hver with ⟨⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩, _⟩
    exfalso; linarith
  | cons pk tl ih =>
    simp only [verifyBlocks, Bool.and_eq_true] at hver
    rcases hver with ⟨hstep, hver_rest⟩
    unfold stepBlock at hstep
    set p_out := pk % S17
    set p_min := (pk / S17) % S17
    set a_lo := (pk / S34) % M40
    set nextLm := (pk / S74) % M64
    set nextAb := pk / S138
    set nextMin := max 379 (p_min + 1)
    set nextOut := max 379 p_out
    set gcond : Bool :=
      isPrimeAny p_min && isPrimeAny p_out &&
      Nat.ble curMin nextMin && Nat.ble nextMin 76729 &&
      Nat.ble curOut nextOut && Nat.ble nextOut 76729 &&
      natBlt 0 b_hi &&
      natBlt (a_hi * logHi p_min 1) (b_hi * logLo (p_min + 1) p_min) &&
      natBlt (B_DEN * logHi (p_out + 1) p_out) (a_lo * logLo p_out 1) &&
      Nat.beq (sumTailSteps (fun q => logLo q 1) curMin (nextMin - curMin) accLm) nextLm &&
      Nat.beq (sumTailSteps (fun q => logHi (q + 1) q) curOut (nextOut - curOut) accAb) nextAb
    change (gcond && _) = true at hstep
    simp only [Bool.and_eq_true] at hstep
    rcases hstep with ⟨hg, htail⟩
    simp only [gcond, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, natBlt] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1_b, hp2_b⟩, hcm_le⟩, hnm_hi⟩, hco_le⟩, hno_hi⟩, hb_hi'⟩, hchk_min'⟩, hchk_out'⟩, hlm_step⟩, hab_step⟩
    have hp_min : p_min.Prime := isPrimeAny_prime hp1_b
    have hp_out : p_out.Prime := isPrimeAny_prime hp2_b
    have hinv_lm' : nextLm = ∑ q ∈ (Finset.Ico 379 nextMin).filter Nat.Prime, logLo q 1 := by
      rw [← hlm_step]
      have hadd : curMin + (nextMin - curMin) = nextMin := by omega
      rw [sumTailSteps_eq _ curMin (nextMin - curMin) accLm (by omega) (by omega), hadd, hinv_lm]
      simp only [Finset.sum_filter]
      exact Finset.sum_Ico_consecutive _ hcm_ge hcm_le
    have hinv_ab' : nextAb = ∑ q ∈ (Finset.Ico 379 nextOut).filter Nat.Prime, logHi (q + 1) q := by
      rw [← hab_step]
      have hadd : curOut + (nextOut - curOut) = nextOut := by omega
      rw [sumTailSteps_eq _ curOut (nextOut - curOut) accAb (by omega) (by omega), hadd, hinv_ab]
      simp only [Finset.sum_filter]
      exact Finset.sum_Ico_consecutive _ hco_ge hco_le
    cases hev : evalSmallList a_lo B_DEN a_hi b_hi p_min p_out entries with
    | none => simp [hev] at htail
    | some pair =>
      rcases pair with ⟨smLm, smAb⟩
      simp only [hev, Bool.and_eq_true, Nat.ble_eq, natBlt] at htail
      rcases htail with ⟨⟨hc1, hc2⟩, hc3⟩
      by_cases hcut : (a_lo : ℝ) / B_DEN ≤ e
      · have hev_map : evalSmallList a_lo B_DEN a_hi b_hi p_min p_out (smallPrimes.map mkSmallEntry) = some (smLm, smAb) := by
          rwa [← hent]
        exact single_block_robin hm hconsec he_pos he_end.le hcut he_hi hmax
          hinv_lm' hinv_ab' hp_min hp_out (by omega) (by omega) (by omega) hev_map
          hc1 hc2 (by omega)
      · exact ih (le_of_not_ge hcut) (le_max_left 379 _) (le_max_left 379 _) hinv_lm' hinv_ab' hver_rest

set_option maxRecDepth 200000 in
lemma verifyBlocks_end_lm {bls : List ℕ} {aT bT cmT lmT coT abT a_hi b_hi curMin accLm curOut accAb : ℕ}
    {entries : List SmallEntry}
    (hcm_ge : 379 ≤ curMin)
    (hinv_lm : accLm = ∑ q ∈ (Finset.Ico 379 curMin).filter Nat.Prime, logLo q 1)
    (hver : verifyBlocks entries aT bT cmT lmT coT abT a_hi b_hi curMin accLm curOut accAb bls = true) :
    lmT = ∑ q ∈ (Finset.Ico 379 cmT).filter Nat.Prime, logLo q 1 := by
  induction bls generalizing a_hi b_hi curMin accLm curOut accAb with
  | nil =>
    simp only [verifyBlocks, Bool.and_eq_true, Nat.beq_eq] at hver
    rcases hver with ⟨⟨⟨⟨⟨_, _⟩, rfl⟩, rfl⟩, _⟩, _⟩
    exact hinv_lm
  | cons pk tl ih =>
    simp only [verifyBlocks, Bool.and_eq_true] at hver
    rcases hver with ⟨hstep, hver_rest⟩
    unfold stepBlock at hstep
    set p_out := pk % S17
    set p_min := (pk / S17) % S17
    set a_lo := (pk / S34) % M40
    set nextLm := (pk / S74) % M64
    set nextAb := pk / S138
    set nextMin := max 379 (p_min + 1)
    set nextOut := max 379 p_out
    set gcond : Bool :=
      isPrimeAny p_min && isPrimeAny p_out &&
      Nat.ble curMin nextMin && Nat.ble nextMin 76729 &&
      Nat.ble curOut nextOut && Nat.ble nextOut 76729 &&
      natBlt 0 b_hi &&
      natBlt (a_hi * logHi p_min 1) (b_hi * logLo (p_min + 1) p_min) &&
      natBlt (B_DEN * logHi (p_out + 1) p_out) (a_lo * logLo p_out 1) &&
      Nat.beq (sumTailSteps (fun q => logLo q 1) curMin (nextMin - curMin) accLm) nextLm &&
      Nat.beq (sumTailSteps (fun q => logHi (q + 1) q) curOut (nextOut - curOut) accAb) nextAb
    change (gcond && _) = true at hstep
    simp only [Bool.and_eq_true] at hstep
    rcases hstep with ⟨hg, _⟩
    simp only [gcond, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, natBlt] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hcm_le⟩, hnm_hi⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hlm_step⟩, _⟩
    have hinv_lm' : nextLm = ∑ q ∈ (Finset.Ico 379 nextMin).filter Nat.Prime, logLo q 1 := by
      rw [← hlm_step]
      have hadd : curMin + (nextMin - curMin) = nextMin := by omega
      rw [sumTailSteps_eq _ curMin (nextMin - curMin) accLm (by omega) (by omega), hadd, hinv_lm]
      simp only [Finset.sum_filter]
      exact Finset.sum_Ico_consecutive _ hcm_ge hcm_le
    exact ih (le_max_left 379 _) hinv_lm' hver_rest

-- Zero-cost bottom contradiction `(0, A_END / B_DEN]` reusing `full_ver_true`'s certified tail sum up to `74844`!
def bottomThetaSum : ℕ :=
  (smallPrimes.map (fun p => logLo p 1)).sum + 74177849096256598

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bottom_theta_gt_b : natBlt (74500 * SCALE) bottomThetaSum = true := by decide +kernel

private lemma bottom_theta_gt : 74500 * SCALE < bottomThetaSum := by
  have hb := bottom_theta_gt_b
  simp only [natBlt, Nat.ble_eq] at hb
  omega

private lemma merge_ico_two (A B C : ℕ) (hAB : A ≤ B) (hBC : B ≤ C) :
    (∑ q ∈ (Finset.Ico A B).filter Nat.Prime, logLo q 1) +
    (∑ q ∈ (Finset.Ico B C).filter Nat.Prime, logLo q 1) =
    ∑ q ∈ (Finset.Ico A C).filter Nat.Prime, logLo q 1 := by
  simp only [Finset.sum_filter]
  exact Finset.sum_Ico_consecutive _ hAB hBC

set_option maxRecDepth 200000 in
private lemma contra_of_prime_in_factors {m N : ℕ} (hm0 : 0 < m) (hlog : Real.log (m : ℝ) < 74500)
    (hsub : (Finset.Ico 2 N).filter Nat.Prime ⊆ m.primeFactors)
    (hsum_gt : 74500 * SCALE < ∑ q ∈ (Finset.Ico 2 N).filter Nat.Prime, logLo q 1) :
    False := by
  have htheta_le : ((∑ q ∈ (Finset.Ico 2 N).filter Nat.Prime, logLo q 1 : ℕ) : ℝ) / SCALE ≤ Real.log (m : ℝ) := by
    rw [log_m_eq_sum hm0, Nat.cast_sum, Finset.sum_div]
    calc ∑ q ∈ (Finset.Ico 2 N).filter Nat.Prime, (logLo q 1 : ℝ) / SCALE
        ≤ ∑ q ∈ (Finset.Ico 2 N).filter Nat.Prime, (m.factorization q : ℝ) * Real.log (q : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq_pr := (Finset.mem_filter.mp hq).2
          have hqm := hsub hq
          have hne : m.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
          have h1f : (1 : ℝ) ≤ m.factorization q := by exact_mod_cast (by omega : 1 ≤ m.factorization q)
          have hlq := logLo_sound (by decide : 0 < 1) hq_pr.one_le
          simp only [Nat.cast_one, div_one] at hlq
          calc (logLo q 1 : ℝ) / SCALE ≤ 1 * Real.log (q : ℝ) := by simpa using hlq
            _ ≤ (m.factorization q : ℝ) * Real.log (q : ℝ) :=
                mul_le_mul_of_nonneg_right h1f (Real.log_nonneg (by exact_mod_cast hq_pr.one_le))
      _ ≤ ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log (q : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hq_pr.one_le))
  have h74500 : (74500 : ℝ) < ((∑ q ∈ (Finset.Ico 2 N).filter Nat.Prime, logLo q 1 : ℕ) : ℝ) / SCALE := by
    rw [lt_div_iff₀ scale_pos_real]
    exact_mod_cast hsum_gt
  linarith

set_option maxRecDepth 200000 in
lemma bottom_contradiction {m : ℕ} {e : ℝ} (hm : 5040 < m) (hlog : Real.log (m : ℝ) < 74500)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_pos : 0 < e) (he_hi : e ≤ (A_END : ℝ) / B_DEN)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    False := by
  have hm0 : 0 < m := by omega
  have hp_bot_b : isPrimeAny 74843 = true := by decide +kernel
  have hp_bot : Nat.Prime 74843 := isPrimeAny_prime hp_bot_b
  have hchk_bot_b : natBlt (A_END * logHi 74843 1)
      (B_DEN * logLo (sig1Pow 74843 1) (74843 * sig1Pow 74843 0)) = true := by
    decide +kernel
  have hchk_bot : A_END * logHi 74843 1 <
      B_DEN * logLo (sig1Pow 74843 1) (74843 * sig1Pow 74843 0) := by
    simp only [natBlt, Nat.ble_eq] at hchk_bot_b; omega
  have hfac_bot : 1 ≤ m.factorization 74843 :=
    val_ge_of_log hm0 hp_bot (by unfold B_DEN; omega) he_pos he_hi hchk_bot hmax
  have hmem_bot : 74843 ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hsub : (Finset.Ico 2 74844).filter Nat.Prime ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨hq_ico, hq_pr⟩ := Finset.mem_filter.mp hq
    have hq_le : q ≤ 74843 := by have := (Finset.mem_Ico.mp hq_ico).2; omega
    rcases eq_or_lt_of_le hq_le with rfl | hlt
    · exact hmem_bot
    · exact hconsec q 74843 hq_pr hmem_bot hlt
  have hs0 : (smallPrimes.map (fun p => logLo p 1)).sum =
      ∑ q ∈ (Finset.Ico 2 379).filter Nat.Prime, logLo q 1 :=
    (List.sum_toFinset (fun p => logLo p 1) sp_nodup_ok).symm.trans
      (congrArg (fun S => ∑ q ∈ S, logLo q 1) smallPrimes_toFinset_eq)
  have hs_tail : 74177849096256598 = ∑ q ∈ (Finset.Ico 379 74844).filter Nat.Prime, logLo q 1 :=
    verifyBlocks_end_lm le_rfl (by simp) full_ver_true
  have hbot_eq : bottomThetaSum = ∑ q ∈ (Finset.Ico 2 74844).filter Nat.Prime, logLo q 1 :=
    (congrArg₂ (· + ·) hs0 hs_tail).trans (merge_ico_two 2 379 74844 (by omega) (by omega))
  exact contra_of_prime_in_factors hm0 hlog hsub (hbot_eq ▸ bottom_theta_gt)

end UnboxedStreamingVerifier

end AuxCABoxUnified_R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1

open Real Finset AuxCABoxUnified_R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1 in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1.H2 := by
  intro m hm hlog _hcard5 hconsec ⟨e, he0, he_top, hmax⟩
  by_cases hbot : e ≤ (A_END : ℝ) / B_DEN
  · exact False.elim (bottom_contradiction hm hlog hconsec he0 hbot hmax)
  · exact verifyBlocks_sound smallTableLit_eq_map hm hconsec he0 (lt_of_not_ge hbot) (by simpa using he_top) hmax
      le_rfl le_rfl (by simp) (by simp) full_ver_true
