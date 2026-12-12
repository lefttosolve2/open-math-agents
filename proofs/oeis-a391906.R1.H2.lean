import OMAReductions.R_oeis_a391906_R1
import Mathlib
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Coherence of prefixes and row endpoints of the prime-ratio continued fraction -/

namespace A391906Prefix
open OMA.S_oeis_a391906
open scoped List

noncomputable def rowEnd (j : ℕ) : ℕ :=
  (coefficientsThrough (Nat.nth Nat.Prime j)).length

theorem positive_quotients (q p : ℕ) (h : p ≤ q) (d : ℕ) (hd : d ∈ quotients q p) : 0 < d := by
  induction p using Nat.strong_induction_on generalizing q d with
  | h p ih =>
    rw [quotients] at hd
    split at hd
    · simp at hd
    · rename_i hp
      rcases List.mem_cons.mp hd with rfl|hg
      · exact Nat.div_pos h (Nat.pos_of_ne_zero hp)
      · have hm := Nat.mod_lt q (Nat.pos_of_ne_zero hp)
        exact ih _ hm _ hm.le _ hg


end A391906Prefix

/-! # Exact Euclidean-block transfer for both starting continuant coordinates -/

namespace A391906Prefix
open OMA.S_oeis_a391906

def digitStep (s : ℕ × ℕ) (d : ℕ) := (s.2, d*s.2+s.1)

theorem block_value (q p : ℕ) (u v : ℕ) :
    Nat.gcd q p * ((quotients q p).foldl digitStep (u,v)).2 = q*v + p*u := by
  induction p using Nat.strong_induction_on generalizing q u v with
  | h p ih =>
    rw [quotients]
    split
    · rename_i hp
      subst p
      simp
    · rename_i hp
      simp only [List.foldl_cons,digitStep]
      have hm := Nat.mod_lt q (Nat.pos_of_ne_zero hp)
      have he := ih (q%p) hm p v (q/p*v+u)
      rw [show Nat.gcd q p = Nat.gcd p (q%p) from (Nat.gcd_comm q p).trans ((Nat.gcd_rec p q).trans (Nat.gcd_comm _ _))] 
      rw [he]
      calc
        p * (q/p*v+u) + (q%p)*v = (p*(q/p) + q%p)*v + p*u := by ring
        _ = q*v+p*u := by rw [Nat.div_add_mod]


end A391906Prefix

/-! # Uniform logarithmic bound on the length of a prime-ratio block -/

namespace A391906Prefix
open OMA.S_oeis_a391906

/-- Every two positive digits at least double the current second coordinate. -/
theorem fold_length_growth :
    ∀ (L : List ℕ), (∀ d ∈ L, 0 < d) → ∀ s : ℕ × ℕ,
      2^(L.length / 2) * s.2 ≤ (L.foldl digitStep s).2
  | [], _, s => by simp
  | [d], hd, s => by
    have hp := Nat.mul_le_mul_right s.2 (hd d (by simp))
    simp [digitStep] at *
    omega
  | d :: e :: L, h, s => by
    let next := digitStep (digitStep s d) e
    have h₁ := Nat.mul_le_mul_right s.2 (h d (by simp))
    have h₂ := Nat.mul_le_mul_right (d*s.2+s.1) (h e (by simp))
    have hg : 2*s.2 ≤ next.2 := by dsimp [next,digitStep]; omega
    have htail := fold_length_growth L (fun c hc => h c (by simp [hc])) next
    change 2^((L.length+1+1)/2) * s.2 ≤ (L.foldl digitStep next).2
    calc
      _ = 2^(L.length/2) * (2*s.2) := by
        rw [show (L.length+1+1)/2 = L.length/2+1 by omega,pow_succ]
        ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hg).trans htail

theorem block_length_le {q p : ℕ} (hq : 0 < q) (hp : p ≤ q) (hcop : q.Coprime p) :
    (quotients q p).length ≤ 2*Nat.log2 q+1 := by
  have h := fold_length_growth (quotients q p) (positive_quotients q p hp) (0,1)
  have hval := block_value q p 0 1
  simp [hcop.gcd_eq_one] at hval
  simp only [mul_one, hval] at h
  have hl := (Nat.le_log2 hq.ne').mpr h
  omega

end A391906Prefix

/-! # A finite product estimate for the actual numerators at every completed prime row -/

namespace A391906Prefix
open OMA.S_oeis_a391906
open scoped List

/-- Each pair lists the denominator first and the numerator second. -/
def primePairs (b : ℕ) : List (ℕ × ℕ) :=
  ((List.range (b+1)).filter Nat.Prime).flatMap fun q =>
    ((List.range q).filter Nat.Prime).map (fun p => (q,p))

def blockDigits (s : List (ℕ × ℕ)) : List ℕ :=
  s.flatMap (fun i => quotients i.1 i.2)

def denominatorProduct (s : List (ℕ × ℕ)) : ℕ := (s.map Prod.fst).prod

theorem all_digits (b : ℕ) : blockDigits (primePairs b) = coefficientsThrough b := by
  simp [blockDigits,primePairs,coefficientsThrough,List.flatMap_assoc,List.flatMap_map]

theorem pair_valid {i : ℕ × ℕ} {b : ℕ} (hi : i ∈ primePairs b) : i.1.Coprime i.2 ∧ i.2 ≤ i.1 := by
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  have hqp : q.Prime := of_decide_eq_true (List.mem_filter.mp hq).2
  have hpp : p.Prime := of_decide_eq_true (List.mem_filter.mp hp).2
  have hlt := List.mem_range.mp (List.mem_filter.mp hp).1
  exact ⟨(Nat.coprime_primes hqp hpp).mpr hlt.ne',hlt.le⟩


end A391906Prefix

/-! # The number of prime-ratio blocks through a row endpoint -/

namespace A391906Prefix

theorem primePairs_count (b : ℕ) : (primePairs b).length = (Nat.count Nat.Prime (b+1)).choose 2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    have hstep : primePairs (b+1) = primePairs b ++
        (([b+1].filter Nat.Prime).flatMap fun q => ((List.range q).filter Nat.Prime).map (fun p => (q,p))) := by
      unfold primePairs
      rw [List.range_succ (n:=b+1),List.filter_append,List.flatMap_append]
    rw [hstep,List.length_append,ih,Nat.count_succ (p:=Nat.Prime) (n:=b+1)]
    by_cases hp : (b+1).Prime
    · simp only [hp,decide_true,List.filter_cons_of_pos,List.filter_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_map,if_true]
      rw [Nat.choose_succ_succ]
      simp [Nat.count,List.countP_eq_length_filter,add_comm]
    · simp [hp]

theorem endpoint_pair_count (j : ℕ) :
    (primePairs (Nat.nth Nat.Prime j)).length = (j+1).choose 2 := by
  rw [primePairs_count,Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]

end A391906Prefix

/-! # Logarithmic continuant error for the registered prime-ratio word -/

namespace A391906Prefix
open OMA.S_oeis_a391906

/-- Sum of the logs of complete-block denominators, counted once per block. -/
noncomputable def denominatorLogSum (s : List (ℕ × ℕ)) : ℝ :=
  (s.map (fun i => Real.log i.1)).sum


end A391906Prefix

/-! # The mean log denominator of a completed prime-pair prefix tends to infinity -/

namespace A391906Average

open A391906Prefix Filter
open scoped Topology

noncomputable def endpointPairs (j : ℕ) := primePairs (Nat.nth Nat.Prime j)
noncomputable def logMass (j : ℕ) : ℝ := denominatorLogSum (endpointPairs j)
noncomputable def pairMass (j : ℕ) : ℝ := (endpointPairs j).length

private theorem log_sum_append (u v : List (ℕ × ℕ)) :
    denominatorLogSum (u++v) = denominatorLogSum u + denominatorLogSum v := by
  simp [denominatorLogSum]

private theorem log_sum_nonneg (u : List (ℕ × ℕ)) : 0 ≤ denominatorLogSum u := by
  induction u with
  | nil => simp [denominatorLogSum]
  | cons i u ih => exact add_nonneg (Real.log_natCast_nonneg _) ih

theorem grow_after {K : ℕ} {R : ℝ} (hk : 1 ≤ K) (hR : R ≤ Real.log K) (b : ℕ) (hb : K ≤ b) :
    R * (primePairs b).length ≤ denominatorLogSum (primePairs b) + R * (primePairs K).length := by
  induction b, hb using Nat.le_induction with
  | base => linarith [log_sum_nonneg (primePairs K)]
  | succ b hb ih =>
    let row := (([b+1].filter Nat.Prime).flatMap fun q =>
      ((List.range q).filter Nat.Prime).map (fun p => (q,p)))
    have hstep : primePairs (b+1) = primePairs b ++ row := by
      unfold primePairs row
      rw [List.range_succ (n:=b+1), List.filter_append, List.flatMap_append]
    have hq : R ≤ Real.log ((b+1 : ℕ):ℝ) := hR.trans (Real.log_le_log
      (by exact_mod_cast hk) (by exact_mod_cast (show K ≤ b+1 by omega)))
    have hEach : ∀ i ∈ row, R ≤ Real.log (i.1:ℝ) := by
      intro i hi
      obtain ⟨q,hq',hp⟩ := List.mem_flatMap.1 hi
      have heq := List.mem_singleton.1 (List.mem_filter.1 hq').1
      obtain ⟨p,_,rfl⟩ := List.mem_map.1 hp
      simpa [heq] using hq
    have row_le (w : List (ℕ × ℕ)) (hw : ∀ i ∈ w, R ≤ Real.log (i.1:ℝ)) :
        R*w.length ≤ denominatorLogSum w := by
      induction w with
      | nil => simp [denominatorLogSum]
      | cons i w ih =>
        have H := hw i (by simp)
        have T := ih (fun e he => hw e (by simp [he]))
        change R * ((w.length+1 : ℕ):ℝ) ≤ Real.log (i.1:ℝ) + denominatorLogSum w
        push_cast
        linarith
    rw [hstep,List.length_append,log_sum_append,Nat.cast_add]
    linarith [row_le row hEach]

theorem pairMass_tendsto : Tendsto pairMass atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
  filter_upwards with j
  unfold pairMass endpointPairs
  rw [endpoint_pair_count, Nat.choose_succ_succ]
  exact_mod_cast (show j ≤ j.choose 1 + j.choose 2 by simp)

theorem average_log_denominator : Tendsto (fun j => logMass j / pairMass j) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  let R := 2*(max C 0)+1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨K,hKpos,hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ R ≤ Real.log (K:ℝ) := by
    have he := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨K,hK⟩ := eventually_atTop.1 (he (Ici_mem_atTop R))
    exact ⟨K+1, by omega,hK _ (by omega)⟩
  let W : ℝ := (primePairs K).length
  filter_upwards [pairMass_tendsto (Ioi_mem_atTop (2*W)), eventually_ge_atTop K] with j hcount hj
  have hhb : K ≤ Nat.nth Nat.Prime j := hj.trans (Nat.le_add_right j 2 |>.trans (Nat.add_two_le_nth_prime j))
  have H : R * pairMass j ≤ logMass j + R*W := grow_after hKpos hK _ hhb
  have hw : 0 ≤ W := Nat.cast_nonneg _
  have hpm : 0 < pairMass j := by change 2*W < pairMass j at hcount; linarith
  apply (le_div_iff₀ hpm).2
  have hhalf : C ≤ R/2 := by dsimp [R]; linarith [le_max_left C 0]
  have hsmall := mul_le_mul_of_nonneg_right hhalf hpm.le
  have hW : 2*W < pairMass j := hcount
  nlinarith [mul_nonneg hR.le (sub_nonneg.2 hW.le)]

end A391906Average

/-! # Elementary polynomial bound for the prime at the next row -/

namespace A391906Squeeze

/-- A coarse polynomial bound suffices to make the logarithm of the next
prime negligible compared with its rank. -/
theorem nth_prime_next_le_fourth {j : ℕ} (hj : 10 ≤ j) :
    Nat.nth Nat.Prime (j+1) ≤ j^4 := by
  let x : ℝ := j
  have hx : (10:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hj
  have hx0 : 0 < x := by linarith
  have hx4 : 1 < x^4 := one_lt_pow₀ (by linarith) (by decide)
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : Real.log (x^4) ≤ 4*x := by
    rw [Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hx0]
  have hsum : Real.log (x^4+1) ≤ 1+4*x := by
    calc
      _ ≤ Real.log (2*x^4) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (x^4) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := add_le_add hlog2' hl
  have hx2 : 100 ≤ x^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ x-10) (by linarith : 0 ≤ x+10)]
  have hx4' : 100*x^2 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sq_nonneg x)]
  have hlow : x+1 < (x^4 * Real.log 2 - Real.log (x^4+1)) / Real.log (x^4) := by
    apply (lt_div_iff₀ (Real.log_pos hx4)).2
    have hleft := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ x+1)
    have hright := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ x^4)
    nlinarith [sq_nonneg (x-2)]
  have hpi := Chebyshev.pi_ge (j^4)
  push_cast at hpi
  have hpi' : (j:ℝ)+1 < (j^4).primeCounting := hlow.trans_le hpi
  have hnat : j+1 < (j^4).primeCounting := by exact_mod_cast hpi'
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p:=Nat.Prime) hnat)

/-- Explicit comparison used in the row-increment estimate. -/
theorem log2_nth_prime_next_le {j : ℕ} (hj : 10 ≤ j) :
    (Nat.log2 (Nat.nth Nat.Prime (j+1)) : ℝ) ≤ (4*Real.log (j:ℝ)) / Real.log 2 := by
  calc
    _ ≤ Real.logb 2 (Nat.nth Nat.Prime (j+1)) := Real.log2_le_logb _
    _ ≤ Real.log ((j:ℝ)^4) / Real.log 2 := by
      unfold Real.logb
      apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      apply Real.log_le_log
      · exact_mod_cast (Nat.prime_nth_prime (j+1)).pos
      · exact_mod_cast nth_prime_next_le_fourth hj
    _ = _ := by rw [Real.log_pow]; norm_num

end A391906Squeeze

/-! # Uniform size of one prime-ratio block on the denominator log-mass scale -/

namespace A391906Concentration
open A391906Prefix A391906Average OMA.S_oeis_a391906

private theorem pairMass_as_polynomial (j : ℕ) : pairMass j = (j+1 : ℝ) * (j : ℝ) / 2 := by
  unfold pairMass endpointPairs
  rw [endpoint_pair_count, Nat.cast_choose_two]
  push_cast
  ring

/-- The upper half of the prime rows carries at least two thirds of the pairs.
Its denominators are at least the square root of the endpoint index. -/
theorem indexLog_scale_le {j : ℕ} (hj : 10 ≤ j) :
    Real.log (j : ℝ) * pairMass j ≤ 3 * logMass j := by
  let k := j/2
  let K := Nat.nth Nat.Prime k
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkj : k ≤ j := Nat.div_le_self .. 
  have hk2 : 2*k ≤ j := by dsimp [k]; omega
  have hpK : k+2 ≤ K := Nat.add_two_le_nth_prime k
  have hK1 : 1 ≤ K := by omega
  have hJ : K ≤ Nat.nth Nat.Prime j := Nat.nth_monotone Nat.infinite_setOfPred_prime hkj
  have hD : Real.log K * pairMass j ≤
      logMass j + Real.log K * pairMass k := grow_after hK1 le_rfl _ hJ
  have hhalf : 3 * pairMass k ≤ pairMass j := by
    rw [pairMass_as_polynomial, pairMass_as_polynomial]
    have h2r : 2*(k:ℝ) ≤ (j:ℝ) := by exact_mod_cast hk2
    have hk : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
    nlinarith [mul_nonneg (sub_nonneg.mpr h2r)
                 (show 0 ≤ (j:ℝ)+2*(k:ℝ)+1 by positivity),
               mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ (k:ℝ) by positivity)]
  have hKj : j ≤ K^2 := by
    have ht : j ≤ 2*k+1 := by dsimp [k]; omega
    nlinarith [Nat.pow_le_pow_left hpK 2, Nat.zero_le (k^2)]
  have hlogj : Real.log (j:ℝ) ≤ 2*Real.log K := by
    have h := Real.log_le_log (by exact_mod_cast (show 0<j by omega))
      (show (j:ℝ) ≤ (K:ℝ)^2 by exact_mod_cast hKj)
    simpa [Real.log_pow] using h
  have hlogK : 0 ≤ Real.log K := Real.log_natCast_nonneg _
  have hM : 0 ≤ pairMass j := by unfold pairMass; positivity
  nlinarith [mul_nonneg hlogK (sub_nonneg.mpr hhalf),
             mul_le_mul_of_nonneg_right hlogj hM]

private theorem denominator_bounds {j : ℕ} {i : ℕ × ℕ} (hi : i ∈ endpointPairs j) :
    0 < i.1 ∧ i.1 ≤ Nat.nth Nat.Prime j := by
  obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hi
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq'
  obtain ⟨hrange, htest⟩ := List.mem_filter.mp hq
  exact ⟨(of_decide_eq_true htest : q.Prime).pos, Nat.le_of_lt_succ (List.mem_range.mp hrange)⟩

theorem endpointLog_scale_le {j : ℕ} (hj : 10 ≤ j) :
    Real.log (Nat.nth Nat.Prime j) * pairMass j ≤ 12 * logMass j := by
  have hnext := A391906Squeeze.nth_prime_next_le_fourth hj
  have hprev := Nat.nth_monotone (p := Nat.Prime) Nat.infinite_setOfPred_prime (Nat.le_succ j)
  have hq : 0 < Nat.nth Nat.Prime j := (Nat.prime_nth_prime j).pos
  have hlog := Real.log_le_log (by exact_mod_cast hq)
    (show (Nat.nth Nat.Prime j:ℝ) ≤ (j:ℝ)^4 by exact_mod_cast hprev.trans hnext)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hM : 0 ≤ pairMass j := by unfold pairMass; positivity
  nlinarith [mul_le_mul_of_nonneg_right hlog hM, indexLog_scale_le hj]

theorem log_scale_le {j : ℕ} (hj : 10 ≤ j) {i : ℕ × ℕ} (hi : i ∈ endpointPairs j) :
    Real.log i.1 * pairMass j ≤ 12 * logMass j := by
  obtain ⟨hpos,hle⟩ := denominator_bounds hi
  have hlog := Real.log_le_log (by exact_mod_cast hpos)
    (show (i.1:ℝ) ≤ (Nat.nth Nat.Prime j:ℝ) by exact_mod_cast hle)
  have hM : 0 ≤ pairMass j := by unfold pairMass; positivity
  exact (mul_le_mul_of_nonneg_right hlog hM).trans (endpointLog_scale_le hj)

/-- The bound includes the extra digit of Vandehey's long expansion. -/
theorem block_scale_le {j : ℕ} (hj : 10 ≤ j) {i : ℕ × ℕ} (hi : i ∈ endpointPairs j) :
    (((quotients i.1 i.2).length : ℝ)+1) * pairMass j ≤ 48*logMass j := by
  obtain ⟨hc,hp⟩ := pair_valid hi
  obtain ⟨hpos,hq⟩ := denominator_bounds hi
  have hlen := block_length_le hpos hp hc
  have hnlog : (Nat.log2 i.1 : ℝ) * Real.log 2 ≤ Real.log (i.1 : ℝ) := by
    have h := Real.log2_le_logb i.1
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h
  have h2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogi : (2:ℝ)/3 * (Nat.log2 i.1 : ℝ) ≤ Real.log (i.1:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (Nat.log2 i.1:ℝ) by positivity)]
  have hlen' : ((quotients i.1 i.2).length : ℝ) ≤ 2*(Nat.log2 i.1 : ℝ)+1 := by exact_mod_cast hlen
  have hL : ((quotients i.1 i.2).length : ℝ) + 1 ≤ 3*Real.log i.1 + 2 := by linarith
  have hlogj : 1 ≤ Real.log (j:ℝ) := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^2)
      (show (2:ℝ)^2 ≤ (j:ℝ) by exact_mod_cast (show 2^2 ≤ j by omega))
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith
  have hM : 0 ≤ pairMass j := by unfold pairMass; positivity
  nlinarith [mul_le_mul_of_nonneg_right hL hM, log_scale_le hj hi,
             mul_le_mul_of_nonneg_right hlogj hM, indexLog_scale_le hj,
             mul_nonneg (Real.log_natCast_nonneg j) hM]

end A391906Concentration

/-! # A finite weighted estimate from exceptional Euclidean blocks

The sampling list may repeat entries. Each block's length is the one used
by the cited analytic theorem (in particular it can include a final one).
-/

namespace A391906Transfer

private theorem count_errors {ι : Type*} (xs : List ι) (bad : ι → Bool)
    (f : ι → ℝ) (G B : ℝ) (hG : 0 ≤ G)
    (h : ∀ x ∈ xs, |f x| ≤ if bad x then B else G) :
    |(xs.map f).sum| ≤ xs.length * G + (xs.filter bad).length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have ht' := abs_add_le (f x) (xs.map f).sum
    cases hb : bad x <;>
      simp [hb] at hx ⊢ <;> linarith

private theorem list_linear_error {ι : Type*} (xs : List ι) (mass cost : ι → ℝ) (g : ℝ) :
    (xs.map (fun x => mass x - g * cost x)).sum =
      (xs.map mass).sum - g * (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

/-- On a given row, compare its log-denominator mass to its total long cost.
Both upper bounds are expressed relative to the mean mass, so only the
*number* of exceptional blocks is required. -/
theorem normalized_list_error {ι : Type*} (xs : List ι) (bad : ι → Bool)
    (mass cost : ι → ℝ) (D M g K ε : ℝ)
    (hmass : D = (xs.map mass).sum) (hM : M = xs.length)
    (hd : 0 < D) (hm : 0 < M) (hk : 0 ≤ K) (hε : 0 ≤ ε)
    (mx : ∀ x ∈ xs, 0 ≤ mass x ∧ mass x * M ≤ K * D)
    (cx : ∀ x ∈ xs, 0 < cost x ∧ cost x * M ≤ K * D)
    (good : ∀ x ∈ xs, bad x = false → |mass x / cost x - g| ≤ ε) :
    |1 - g * ((xs.map cost).sum / D)| ≤
      K * (ε + (1 + |g|) * ((xs.filter bad).length / M)) := by
  let U := K * D / M
  have hu : 0 ≤ U := by dsimp [U]; positivity
  have bound := count_errors xs bad (fun x => mass x - g * cost x)
    (ε * U) ((1+|g|)*U) (mul_nonneg hε hu) (by
      intro x hx
      obtain ⟨ma,mb⟩ := mx x hx
      obtain ⟨ca,cb⟩ := cx x hx
      have mb' : mass x ≤ U := (le_div_iff₀ hm).2 mb
      have cb' : cost x ≤ U := (le_div_iff₀ hm).2 cb
      cases hb : bad x with
      | false =>
        simp only [Bool.false_eq_true, if_false]
        have hh : mass x - g * cost x = (mass x / cost x - g) * cost x := by
          field_simp
        rw [hh,abs_mul,abs_of_pos ca]
        exact mul_le_mul (good x hx hb) cb' ca.le hε
      | true =>
        simp only [if_true]
        calc
          _ ≤ |mass x| + |g * cost x| := abs_sub _ _
          _ = mass x + |g| * cost x := by rw [abs_of_nonneg ma,abs_mul,abs_of_pos ca]
          _ ≤ U + |g| * U := add_le_add mb' (mul_le_mul_of_nonneg_left cb' (abs_nonneg _))
          _ = _ := by ring)
  rw [list_linear_error, ← hmass, ← hM] at bound
  have eq : 1 - g * ((xs.map cost).sum / D) = (D - g * (xs.map cost).sum) / D := by field_simp
  rw [eq, abs_div,abs_of_pos hd, div_le_iff₀ hd]
  calc
    _ ≤ M * (ε * U) + (xs.filter bad).length * ((1 + |g|) * U) := bound
    _ = _ := by dsimp [U]; field_simp

end A391906Transfer

/-! # Quantitative transfer of a long-expansion exceptional fraction to actual rows -/

namespace A391906Concentration

open A391906Prefix A391906Average OMA.S_oeis_a391906

/-- Vandehey's finite-expansion length includes one extra final digit. -/
def longLength (i : ℕ × ℕ) : ℝ := ((quotients i.1 i.2).length : ℝ) + 1

noncomputable def badBlock (g ε : ℝ) (i : ℕ × ℕ) : Bool := by
  classical
  exact decide (ε ≤ |Real.log i.1 / longLength i - g|)

noncomputable def badFraction (g ε : ℝ) (j : ℕ) : ℝ :=
  (((endpointPairs j).filter (badBlock g ε)).length : ℝ) / pairMass j

private theorem longSum (s : List (ℕ × ℕ)) :
    (s.map longLength).sum = ((blockDigits s).length : ℝ) + (s.length : ℝ) := by
  induction s with
  | nil => simp [blockDigits]
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    change ((quotients i.1 i.2).length : ℝ) + 1 + _ =
      (((quotients i.1 i.2 ++ blockDigits s).length : ℕ) : ℝ) + _
    rw [List.length_append, Nat.cast_add]
    ring

theorem row_error_bound {j : ℕ} (hj : 10 ≤ j) (g ε : ℝ) (hε : 0 ≤ ε) :
    |1 - g * (((rowEnd j : ℝ) + pairMass j) / logMass j)| ≤
      48 * (ε + (1 + |g|) * badFraction g ε j) := by
  have hM : 0 < pairMass j := by
    unfold pairMass endpointPairs
    rw [endpoint_pair_count]
    exact_mod_cast Nat.choose_pos (show 2 ≤ j+1 by omega)
  have hD : 0 < logMass j := by
    have hlog := Real.log_pos (show (1:ℝ)<j by exact_mod_cast (show 1<j by omega))
    linarith [mul_pos hlog hM, indexLog_scale_le hj]
  have hrow : (List.map longLength (endpointPairs j)).sum = (rowEnd j : ℝ) + pairMass j := by
    rw [longSum]
    unfold endpointPairs pairMass rowEnd
    rw [all_digits]
    rfl
  have h := A391906Transfer.normalized_list_error (endpointPairs j) (badBlock g ε)
    (fun i => Real.log i.1) longLength (logMass j) (pairMass j) g 48 ε
    rfl rfl hD hM (by norm_num) hε
    (fun i hi => ⟨Real.log_natCast_nonneg _, by linarith [log_scale_le hj hi]⟩)
    (fun i hi => ⟨by dsimp [longLength]; positivity, block_scale_le hj hi⟩)
    (by
      intro i _ hi
      classical
      simp only [badBlock, decide_eq_false_iff_not, not_le] at hi
      exact hi.le)
  rwa [hrow] at h

end A391906Concentration

/-! # Uniform stability when one digit per block is removed -/

open Filter
open scoped Topology

namespace A391906Transfer

/-- If long block costs differ from the short total by one per block, then an
arbitrarily small exceptional fraction controls the normalized short total.
The cutoff and tolerance depend only on the requested error. -/
theorem short_cost_stability (S M D : ℕ → ℝ) (bad : ℝ → ℕ → ℝ) {g : ℝ} (hg : 0 < g)
    (hp : ∀ᶠ j in atTop, 0 < D j ∧ 0 ≤ M j)
    (hshift : Tendsto (fun j => M j / D j) atTop (𝓝 0))
    (bound : ∀ δ > 0, ∀ᶠ j in atTop,
      |1 - g * ((S j + M j) / D j)| ≤ 48 * (δ + (1 + |g|) * bad δ j)) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ j in atTop,
      bad δ j < δ → |S j / D j - 1/g| < ε := by
  intro ε hε
  let δ := ε*g / (96*(2+g))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have δeq : 48*(δ+(1+g)*δ) = ε*g/2 := by
    dsimp [δ]
    field_simp
    ring
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hp,bound δ hδ,hshift (gt_mem_nhds (show 0 < ε/2 by positivity))] with j hpos herr htail
  intro hbad
  rw [abs_of_pos hg] at herr
  have hsmall : |1-g*((S j+M j)/D j)| < ε*g/2 := by
    rw [← δeq]
    exact herr.trans_lt (by gcongr)
  have mag : |(S j+M j)/D j - 1/g| < ε/2 := by
    have eq : (S j+M j)/D j - 1/g = -(1-g*((S j+M j)/D j))/g := by field_simp; ring
    rw [eq, abs_div, abs_neg, abs_of_pos hg, div_lt_iff₀ hg]
    linarith
  have split : S j/D j - 1/g = ((S j+M j)/D j - 1/g) - M j/D j := by ring
  rw [split]
  have ab := abs_sub ((S j+M j)/D j - 1/g) (M j/D j)
  rw [abs_of_nonneg (div_nonneg hpos.2 hpos.1.le)] at ab
  change M j/D j < ε/2 at htail
  linarith

end A391906Transfer

/-! # Removing Vandehey's extra terminal digit uniformly at completed prime rows -/

open Filter
open scoped Topology
open A391906Concentration A391906Average A391906Prefix

theorem OMA.solution : OMA.R_oeis_a391906_R1.H2 := by
  let g := Real.pi^2 / (12*Real.log 2)
  have hg : 0 < g := by dsimp [g]; positivity
  have hshift := average_log_denominator.inv_tendsto_atTop
  change Tendsto (fun j => (logMass j / pairMass j)⁻¹) atTop (𝓝 0) at hshift
  simp only [inv_div] at hshift
  have hp : ∀ᶠ j : ℕ in atTop, 0 < logMass j ∧ 0 ≤ pairMass j := by
    filter_upwards [average_log_denominator (Ioi_mem_atTop 0), pairMass_tendsto (Ioi_mem_atTop 0)]
      with j h hj
    have hm : 0 < pairMass j := hj
    exact ⟨(div_pos_iff_of_pos_right hm).1 h, hm.le⟩
  apply A391906Transfer.short_cost_stability (fun j => (rowEnd j:ℝ)) pairMass logMass
    (badFraction g) hg hp hshift
  intro δ hδ
  filter_upwards [eventually_ge_atTop 10] with j hj
  exact row_error_bound hj g δ hδ.le
