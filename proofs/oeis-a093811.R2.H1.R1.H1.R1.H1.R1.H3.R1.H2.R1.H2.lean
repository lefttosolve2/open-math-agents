import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD



-- Credit: IbnouT for the upstream decimal helper lemmas below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf37473f34201dcc74dbaceb12d7da726350533a/proofs/oeis-a093811.R1.H3.R1.H4.R1.H1.lean
namespace RecordDigitBound
open Finset

def digitProd (n : ℕ) := (Nat.digits 10 n).prod
end RecordDigitBound
namespace RecordDigitBound

open Finset

-- This extends the already checked decimal lemmas by IbnouT.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf37473f34201dcc74dbaceb12d7da726350533a/proofs/oeis-a093811.R1.H3.R1.H4.R1.H1.lean

end RecordDigitBound
namespace RecordDigitBound

open Finset

end RecordDigitBound


namespace LTS_A093811Padded
def dp (n : ℕ) : ℕ := (Nat.digits 10 n).prod

def padded : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => (n % 10) * padded k (n / 10)

theorem padded_le_pow (k n : ℕ) : padded k n ≤ 9^k := by
  induction k generalizing n with
  | zero => simp [padded]
  | succ k ih =>
    rw [padded, pow_succ']
    exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt n (by decide))) (ih _)

theorem div_decompose (k n : ℕ) :
    dp n = padded k n * dp (n / 10^k) ∨ n < 10^k := by
  induction k generalizing n with
  | zero => left; simp [padded]
  | succ k ih =>
    by_cases hz : n = 0
    · right
      simp [hz]
    · rcases ih (n/10) with hn | hn
      · left
        have hdp : dp n = (n%10)* dp (n / 10) := by
          unfold dp
          rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz]
          rfl
        rw [hdp, hn, padded, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_assoc]
      · right
        rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mp hn

theorem dp_le_pow_of_lt (k n : ℕ) (hn : n < 10^k) : dp n ≤ 9^k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, dp]
  | succ k ih =>
    by_cases hz : n = 0
    · simp [hz, dp, Nat.one_le_pow]
    · have hdp : dp n = (n%10)* dp (n / 10) := by
        unfold dp
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz]
        rfl
      rw [pow_succ] at hn
      rw [hdp, pow_succ']
      exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt n (by decide))) (ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hn))

theorem dp_split_of_pow_le (k n : ℕ) (hn : 10^k ≤ n) :
    dp n = padded k n * dp (n / 10^k) :=
  (div_decompose k n).resolve_right (Nat.not_lt.mpr hn)

theorem padded_append (r k n : ℕ) :
    padded (r+k) n = padded r n * padded k (n / 10^r) := by
  induction r generalizing n with
  | zero => simp [padded]
  | succ r ih =>
    have ht : r+1+k = r+k+1 := by omega
    rw [ht, padded, ih, padded, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_assoc]

theorem div_with_mod_base (r n : ℕ) :
    n % 10^(r+1) / 10 = n / 10 % 10^r := by
  rw [pow_succ']
  exact Nat.mod_mul_right_div_self n _ _

theorem padded_mod (k n : ℕ) :
    padded k (n % 10^k) = padded k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [padded, padded, div_with_mod_base, ih]
    congr 1
    rw [pow_succ', Nat.mod_mod_of_dvd n (dvd_mul_right 10 (10^k))]

end LTS_A093811Padded

namespace LTS_A093811Padded

def paddedRangeBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | w+1, l, h =>
    let B := 10^w
    let a := l/B
    let b := h/B
    if a=b then b*paddedRangeBound w (l%B) (h%B)
    else max ((b-1)*9^w) (b*paddedRangeBound w 0 (h%B))

theorem padded_high_split (w x : ℕ) (hx : x<10^(w+1)) :
    padded (w+1) x = (x/10^w)*padded w (x%10^w) := by
  have hh : x/10^w<10 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<(10:ℕ)))).mpr
    simpa [pow_succ', Nat.mul_comm] using hx
  rw [padded_append, padded_mod, padded, padded, Nat.mul_one, Nat.mod_eq_of_lt hh,
    Nat.mul_comm]

theorem mod_le_of_same_div {B x y : ℕ} (hxy : x≤y) (hdiv : x/B=y/B) :
    x%B≤y%B := by
  have Hx := Nat.div_add_mod x B
  have Hy := Nat.div_add_mod y B
  rw [hdiv] at Hx
  omega

theorem paddedRangeBound_spec (w l h x : ℕ) (hl : l≤x) (hh : x≤h)
    (hu : h<10^w) : padded w x≤paddedRangeBound w l h := by
  induction w generalizing l h x with
  | zero => rfl
  | succ w ih =>
    let B := (10:ℕ)^w
    have Bpos : 0<B := Nat.pow_pos (by decide)
    have lb := Nat.div_le_div_right hl (c:=B)
    have ub := Nat.div_le_div_right hh (c:=B)
    have rlt : h%B<B := Nat.mod_lt _ Bpos
    rw [padded_high_split w x (hh.trans_lt hu), paddedRangeBound]
    change x/B*padded w (x%B) ≤
      if l/B=h/B then h/B*paddedRangeBound w (l%B) (h%B)
      else max ((h/B-1)*9^w) (h/B*paddedRangeBound w 0 (h%B))
    split
    · rename_i eql
      have hx : x/B=h/B := by omega
      rw [hx]
      exact Nat.mul_le_mul_left _ (ih _ _ _ (mod_le_of_same_div hl (eql.trans hx.symm))
        (mod_le_of_same_div hh hx) rlt)
    · by_cases hx : x/B=h/B
      · rw [hx]
        exact (Nat.mul_le_mul_left _ (ih _ _ _ (Nat.zero_le _) (mod_le_of_same_div hh hx) rlt)).trans
          (le_max_right _ _)
      · have step : x/B≤h/B-1 := by omega
        exact (Nat.mul_le_mul step (padded_le_pow _ _)).trans (le_max_left _ _)

def digitRangeBound (l u : ℕ) : ℕ :=
  let w := Nat.log 10 u
  let B := 10^w
  if l<B then max (9^w) (paddedRangeBound (w+1) B u)
  else paddedRangeBound (w+1) l u

theorem dp_eq_padded_of_bounds {x w : ℕ} (hl : 10^w≤x) (hu : x<10^(w+1)) :
    dp x = padded (w+1) x := by
  have one : 1≤x/10^w :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<(10:ℕ)))).mpr (by simpa using hl)
  have hq : x/10^w<10 :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<(10:ℕ)))).mpr (by simpa [pow_succ'] using hu)
  have qn : x/10^w≠0 := by omega
  have eq : dp (x/10^w)=x/10^w := by
    unfold dp
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) qn, List.prod_cons,
      Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq]
    simp
  rw [dp_split_of_pow_le _ _ hl, eq, padded_high_split w x hu, padded_mod, Nat.mul_comm]

theorem digitRangeBound_spec {l u x : ℕ} (hl : l≤x) (hu : x≤u) :
    dp x ≤ digitRangeBound l u := by
  let w := Nat.log 10 u
  let B := (10:ℕ)^w
  have hup : u<10^(w+1) := Nat.lt_pow_succ_log_self (by decide : 1<10) _
  unfold digitRangeBound
  change dp x ≤ if l<B then max (9^w) (paddedRangeBound (w+1) B u)
      else paddedRangeBound (w+1) l u
  split
  · by_cases hx : x<B
    · exact (dp_le_pow_of_lt _ _ hx).trans (le_max_left _ _)
    · have hx' := Nat.le_of_not_gt hx
      rw [dp_eq_padded_of_bounds hx' (hu.trans_lt hup)]
      exact (paddedRangeBound_spec _ _ _ _ hx' hu hup).trans (le_max_right _ _)
  · rename_i h
    have hx : B≤x := (Nat.le_of_not_gt h).trans hl
    rw [dp_eq_padded_of_bounds hx (hu.trans_lt hup)]
    exact paddedRangeBound_spec _ _ _ _ hl hu hup

end LTS_A093811Padded

namespace RecordDigitBound

open Finset

end RecordDigitBound

namespace RecordDigitBound
open Finset

theorem smallLargeGrid {n D Q : ℕ} (nz:n≠0) (Dpos:0<D) (hQ : n/D≤Q)
    (s t : ℕ→ℕ)
    (sm : ∀ d, d∣n → d<D → digitProd (n/d)≤s d)
    (tl : ∀ q, q∣n → D*q≤n → digitProd q≤t q) :
    (∑ d ∈ n.divisors, digitProd (n/d)) ≤
      (∑ d ∈ Ico 1 D, s d) + (∑ q ∈ Icc 1 Q, t q) := by
  let S := n.divisors.filter (fun d=>d<D)
  let L := n.divisors.filter (fun d=>D≤d)
  have hS : S⊆Ico 1 D := by
    intro d hd
    obtain ⟨hd, hD⟩ := mem_filter.mp hd
    have hdpos : 0<d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero nz)
    exact mem_Ico.mpr ⟨hdpos,hD⟩
  have hSmall : (∑ d∈S, digitProd (n/d)) ≤ (∑ d∈Ico 1 D, s d) := calc
    _ ≤ ∑ d∈S, s d := by
      apply Finset.sum_le_sum
      intro d h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact sm d (Nat.mem_divisors.mp a).1 b
    _ ≤ _ := Finset.sum_le_sum_of_subset hS
  let R := L.image (fun d=>n/d)
  have inj : Set.InjOn (fun d=>n/d) ↑L := by
    intro a ha b hb h
    have ad := (Nat.mem_divisors.mp (mem_filter.mp (show a∈L from ha)).1).1
    have bd := (Nat.mem_divisors.mp (mem_filter.mp (show b∈L from hb)).1).1
    change n/a=n/b at h
    rw [← Nat.div_div_self ad nz, ← Nat.div_div_self bd nz, h]
  have hR : ∀ q∈R, q∈Icc 1 Q ∧ q∣n ∧ D*q≤n := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    obtain ⟨hd, hD⟩ := mem_filter.mp hd
    have dv := (Nat.mem_divisors.mp hd).1
    have qv := Nat.div_dvd_of_dvd dv
    have hqp := Nat.pos_of_dvd_of_pos qv (Nat.pos_of_ne_zero nz)
    have hqu := (Nat.div_le_div_left hD Dpos).trans hQ
    have hprod := Nat.mul_le_mul_right (n/d) hD
    rw [Nat.mul_div_cancel' dv] at hprod
    exact ⟨mem_Icc.mpr ⟨hqp,hqu⟩,qv,hprod⟩
  have hLarge : (∑ d∈L, digitProd (n/d)) ≤ (∑ q∈Icc 1 Q,t q) := calc
    _ = ∑ q∈R, digitProd q := (Finset.sum_image inj).symm
    _ ≤ ∑ q∈R, t q := by
      apply Finset.sum_le_sum
      intro q hq
      exact tl q (hR q hq).2.1 (hR q hq).2.2
    _ ≤ _ := Finset.sum_le_sum_of_subset (fun q hq => (hR q hq).1)
  have hSplit : (∑ d∈S, digitProd (n/d)) + (∑ d∈L, digitProd (n/d)) =
      (∑ d∈n.divisors, digitProd (n/d)) := by
    simpa only [S,L,not_lt] using
      Finset.sum_filter_add_sum_filter_not n.divisors (fun d=>d<D) (fun d=>digitProd (n/d))
  rw [← hSplit]
  exact Nat.add_le_add hSmall hLarge

end RecordDigitBound

namespace RecordDigitBound
open Finset LTS_A093811Padded

end RecordDigitBound
namespace RecordDigitBound
open Finset
def intervalPlainSum (f:ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => intervalPlainSum f n + f n

theorem intervalPlainSum_eq (f:ℕ→ℕ) (n:ℕ) :
    intervalPlainSum f n=∑ j∈range n,f j := by
  induction n with
  | zero => simp [intervalPlainSum]
  | succ n ih => rw [intervalPlainSum, sum_range_succ, ih]

end RecordDigitBound

namespace RecordDigitBound
open Finset LTS_A093811Padded

def digitRangeBoundSingleton (l h : ℕ) : ℕ :=
  if l = h then digitProd h else digitRangeBound l h

theorem digitRangeBoundSingleton_spec {l h x : ℕ} (hl : l≤x) (hh : x≤h) :
    digitProd x ≤ digitRangeBoundSingleton l h := by
  unfold digitRangeBoundSingleton
  split
  · rename_i he
    have eq : x=h := le_antisymm hh (he ▸ hl)
    subst x
    exact le_rfl
  · exact digitRangeBound_spec hl hh

def recordPairedCap (L U Q d : ℕ) : ℕ :=
  let l := (L+d-1)/d
  let h := U/d
  if l≤h then digitRangeBoundSingleton l h + (if d≤Q then digitProd d else 0) else 0

def recordPairedScore (L U D : ℕ) : ℕ :=
  intervalPlainSum (fun i => recordPairedCap L U (U/D) (i+1)) (D-1)

theorem recordPairedScore_spec {L U D n : ℕ}
    (hn : 0<n) (hD : 0<D) (hL : L≤n) (hU : n≤U) (hqD : U/D<D) :
    (∑ d ∈ n.divisors, digitProd (n/d)) ≤ recordPairedScore L U D := by
  let Q := U/D
  let t := fun q : ℕ => if (L+q-1)/q≤U/q then digitProd q else 0
  have bounds (d : ℕ) (hd : d∣n) :
      (L+d-1)/d≤n/d ∧ n/d≤U/d := by
    have pd := Nat.pos_of_dvd_of_pos hd hn
    refine ⟨?_,Nat.div_le_div_right hU⟩
    have hlt : (L+d-1)/d<n/d+1 := (Nat.div_lt_iff_lt_mul pd).2 (by
      rw [Nat.add_mul,one_mul,Nat.div_mul_cancel hd]
      omega)
    omega
  let c := fun d : ℕ =>
    if (L+d-1)/d≤U/d then digitRangeBoundSingleton ((L+d-1)/d) (U/d) else 0
  have hsum := smallLargeGrid hn.ne' hD (show n/D≤Q from Nat.div_le_div_right hU)
    c t (fun d hd _ => by
      obtain ⟨hlo,hhi⟩ := bounds d hd
      unfold c
      rw [if_pos (hlo.trans hhi)]
      exact digitRangeBoundSingleton_spec hlo hhi)
    (fun q hd _ => by
      obtain ⟨hlo,hhi⟩ := bounds q hd
      exact le_of_eq (by simp [t, hlo.trans hhi]))
  have hfilter : (Ico 1 D).filter (fun d : ℕ => d≤Q)=Icc 1 Q := by
    ext d
    simp only [mem_filter,mem_Ico,mem_Icc]
    have hcut : Q<D := hqD
    omega
  have htail : (∑ d∈Icc 1 Q,t d)=(∑ d∈Ico 1 D,if d≤Q then t d else 0) := by
    rw [←hfilter, sum_filter]
  refine hsum.trans_eq ?_
  unfold recordPairedScore
  rw [htail,←sum_add_distrib,intervalPlainSum_eq,sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro d hd
  rw [Nat.add_comm 1 d]
  change c (d+1)+(if d+1≤Q then t (d+1) else 0)=
    recordPairedCap L U Q (d+1)
  unfold recordPairedCap c
  by_cases h:(L+d)/(d+1)≤U/(d+1) <;> simp [t,h]

end RecordDigitBound
namespace RecordDigitBound
open Finset LTS_A093811Padded

def belowChain (H L : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (L=H)
  | (U,D)::xs => decide (L ≤ U ∧ 0 < D ∧ U / D < D ∧ recordPairedScore L U D < L) && belowChain H (U+1) xs

theorem belowChain_sound {H L n : ℕ} {xs : List (ℕ × ℕ)} (h : belowChain H L xs = true) (hn : 0<n) (lo : L≤n) (hi : n<H) :
    (∑ d∈n.divisors,digitProd (n/d)) < n := by
  induction xs generalizing L with
  | nil => simp only [belowChain,decide_eq_true_eq] at h; omega
  | cons a xs ih =>
    obtain ⟨U,D⟩ := a
    simp only [belowChain,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hu : n ≤ U
    · exact ((recordPairedScore_spec hn h.1.2.1 lo hu h.1.2.2.1).trans_lt h.1.2.2.2).trans_le lo
    · exact ih h.2 (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock0 : belowChain 3991940 3985686 [(3987998,1997),(3989439,1998),(3989998,1998),(3991939,1998)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock1 : belowChain 3998320 3991940 [(3994829,1999),(3995993,1999),(3997406,2000),(3998319,2000)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock2 : belowChain 3999978 3998320 [(3998998,2000),(3999483,2000),(3999798,2000),(3999977,2000)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock3 : belowChain 4076160 3999978 [(4000031,2001),(4030854,2008),(4055393,2014),(4076159,2019)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock4 : belowChain 4151914 4076160 [(4099820,2025),(4122516,2031),(4137098,2034),(4151913,2038)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock5 : belowChain 4203052 4151914 [(4169996,2043),(4183663,2046),(4196713,2049),(4203051,2051)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock6 : belowChain 4295625 4203052 [(4236856,2059),(4261883,2065),(4281725,2070),(4295624,2073)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock7 : belowChain 4361121 4295625 [(4309771,2076),(4327332,2081),(4348998,2086),(4361120,2089)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock8 : belowChain 4399998 4361121 [(4376639,2093),(4387031,2095),(4394974,2097),(4399997,2098)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock9 : belowChain 4459866 4399998 [(4411511,2101),(4433996,2106),(4447693,2109),(4459865,2112)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock10 : belowChain 4489995 4459866 [(4469994,2115),(4477871,2117),(4482338,2118),(4489994,2119)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock11 : belowChain 4530638 4489995 [(4496267,2121),(4499874,2122),(4501640,2122),(4530637,2129)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock12 : belowChain 4582076 4530638 [(4547696,2133),(4556906,2135),(4567722,2138),(4582075,2141)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock13 : belowChain 4624074 4582076 [(4590975,2143),(4598998,2145),(4603192,2146),(4624073,2151)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock14 : belowChain 4674495 4624074 [(4643393,2155),(4656231,2158),(4668110,2161),(4674494,2163)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock15 : belowChain 4696990 4674495 [(4678998,2164),(4681474,2164),(4689998,2166),(4696989,2168)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock16 : belowChain 4738176 4696990 [(4701270,2169),(4719763,2173),(4729815,2175),(4738175,2177)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock17 : belowChain 4762758 4738176 [(4743767,2179),(4751343,2180),(4757993,2182),(4762757,2183)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock18 : belowChain 4786276 4762758 [(4769998,2185),(4776270,2186),(4780703,2187),(4786275,2188)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock19 : belowChain 4796999 4786276 [(4788998,2189),(4791555,2189),(4794994,2190),(4796998,2191)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock20 : belowChain 4799999 4796999 [(4798569,2191),(4799333,2191),(4799885,2191),(4799998,2191)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock21 : belowChain 4859575 4799999 [(4809540,2194),(4831350,2199),(4848998,2203),(4859574,2205)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock22 : belowChain 4887990 4859575 [(4868998,2207),(4876719,2209),(4881631,2210),(4887989,2211)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock23 : belowChain 4899999 4887990 [(4890926,2212),(4895998,2213),(4898998,2214),(4899998,2214)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock24 : belowChain 4944995 4899999 [(4907919,2216),(4927889,2220),(4938240,2223),(4944994,2224)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock25 : belowChain 4977998 4944995 [(4950890,2226),(4962021,2228),(4970367,2230),(4977997,2232)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock26 : belowChain 4995899 4977998 [(4980324,2232),(4987941,2234),(4990319,2234),(4995898,2236)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pairedUpper {n : ℕ} (lo : 3985686 ≤ n) (hi : n < 4995899) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have hn : 0 < n := by omega
  by_cases h13 : n < 4582076
  ·
    by_cases h6 : n < 4203052
    ·
      by_cases h3 : n < 3999978
      ·
        by_cases h1 : n < 3991940
        ·
          exact belowChain_sound pairedBlock0 hn (by omega) (by omega)
        ·
          by_cases h2 : n < 3998320
          ·
            exact belowChain_sound pairedBlock1 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock2 hn (by omega) (by omega)
      ·
        by_cases h4 : n < 4076160
        ·
          exact belowChain_sound pairedBlock3 hn (by omega) (by omega)
        ·
          by_cases h5 : n < 4151914
          ·
            exact belowChain_sound pairedBlock4 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock5 hn (by omega) (by omega)
    ·
      by_cases h9 : n < 4399998
      ·
        by_cases h7 : n < 4295625
        ·
          exact belowChain_sound pairedBlock6 hn (by omega) (by omega)
        ·
          by_cases h8 : n < 4361121
          ·
            exact belowChain_sound pairedBlock7 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock8 hn (by omega) (by omega)
      ·
        by_cases h11 : n < 4489995
        ·
          by_cases h10 : n < 4459866
          ·
            exact belowChain_sound pairedBlock9 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock10 hn (by omega) (by omega)
        ·
          by_cases h12 : n < 4530638
          ·
            exact belowChain_sound pairedBlock11 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock12 hn (by omega) (by omega)
  ·
    by_cases h20 : n < 4796999
    ·
      by_cases h16 : n < 4696990
      ·
        by_cases h14 : n < 4624074
        ·
          exact belowChain_sound pairedBlock13 hn (by omega) (by omega)
        ·
          by_cases h15 : n < 4674495
          ·
            exact belowChain_sound pairedBlock14 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock15 hn (by omega) (by omega)
      ·
        by_cases h18 : n < 4762758
        ·
          by_cases h17 : n < 4738176
          ·
            exact belowChain_sound pairedBlock16 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock17 hn (by omega) (by omega)
        ·
          by_cases h19 : n < 4786276
          ·
            exact belowChain_sound pairedBlock18 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock19 hn (by omega) (by omega)
    ·
      by_cases h23 : n < 4887990
      ·
        by_cases h21 : n < 4799999
        ·
          exact belowChain_sound pairedBlock20 hn (by omega) (by omega)
        ·
          by_cases h22 : n < 4859575
          ·
            exact belowChain_sound pairedBlock21 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock22 hn (by omega) (by omega)
      ·
        by_cases h25 : n < 4944995
        ·
          by_cases h24 : n < 4899999
          ·
            exact belowChain_sound pairedBlock23 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock24 hn (by omega) (by omega)
        ·
          by_cases h26 : n < 4977998
          ·
            exact belowChain_sound pairedBlock25 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock26 hn (by omega) (by omega)
end RecordDigitBound
theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro n lo hi
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBound.pairedUpper lo hi
