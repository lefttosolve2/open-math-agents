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
private theorem pairedBlock0 : belowChain 5030914 4995899 [(4998223,2236),(4999797,2237),(5000396,2237),(5030913,2243)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock1 : belowChain 5113344 5030914 [(5048933,2247),(5075995,2253),(5099561,2259),(5113343,2262)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock2 : belowChain 5185171 5113344 [(5136521,2267),(5158292,2272),(5170293,2274),(5185170,2278)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock3 : belowChain 5252264 5185171 [(5199336,2281),(5207726,2283),(5230787,2288),(5252263,2292)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock4 : belowChain 5309892 5252264 [(5271991,2297),(5280416,2298),(5299882,2303),(5309891,2305)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock5 : belowChain 5359984 5309892 [(5321993,2307),(5339105,2311),(5348741,2313),(5359983,2316)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock6 : belowChain 5384697 5359984 [(5367039,2317),(5373797,2319),(5379989,2320),(5384696,2321)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock7 : belowChain 5399800 5384697 [(5389797,2322),(5392474,2323),(5397204,2324),(5399799,2324)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock8 : belowChain 5466168 5399800 [(5400891,2324),(5434916,2332),(5451092,2335),(5466167,2338)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock9 : belowChain 5506048 5466168 [(5479998,2341),(5491195,2344),(5499988,2346),(5506047,2347)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock10 : belowChain 5559996 5506048 [(5519991,2350),(5535979,2353),(5549849,2356),(5559995,2358)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock11 : belowChain 5581572 5559996 [(5567939,2360),(5574561,2362),(5578992,2362),(5581571,2363)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock12 : belowChain 5599041 5581572 [(5588918,2365),(5592749,2365),(5596998,2366),(5599040,2367)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock13 : belowChain 5652387 5599041 [(5599995,2367),(5605327,2368),(5635103,2374),(5652386,2378)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock14 : belowChain 5689990 5652387 [(5665589,2381),(5674463,2383),(5682148,2384),(5689989,2386)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock15 : belowChain 5727999 5689990 [(5694383,2387),(5698671,2388),(5700416,2388),(5727998,2394)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock16 : belowChain 5764743 5727999 [(5742365,2397),(5753993,2399),(5759959,2400),(5764742,2401)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock17 : belowChain 5793513 5764743 [(5775239,2404),(5780764,2405),(5789349,2407),(5793512,2407)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock18 : belowChain 5828999 5793513 [(5797979,2408),(5799998,2409),(5807911,2410),(5828998,2415)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock19 : belowChain 5869998 5828999 [(5842424,2418),(5851739,2420),(5862436,2422),(5869997,2423)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock20 : belowChain 5889233 5869998 [(5874407,2424),(5878621,2425),(5879998,2425),(5889232,2427)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock21 : belowChain 5915994 5889233 [(5893997,2428),(5897998,2429),(5900066,2430),(5915993,2433)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock22 : belowChain 5940893 5915994 [(5925386,2435),(5933993,2436),(5939090,2438),(5940892,2438)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock23 : belowChain 5967998 5940893 [(5951546,2440),(5957998,2441),(5961513,2442),(5967997,2443)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock24 : belowChain 5975999 5967998 [(5970943,2444),(5975998,2445)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pairedUpper {n : ℕ} (lo : 4995899 ≤ n) (hi : n < 5975999) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have hn : 0 < n := by omega
  by_cases h12 : n < 5581572
  ·
    by_cases h6 : n < 5359984
    ·
      by_cases h3 : n < 5185171
      ·
        by_cases h1 : n < 5030914
        ·
          exact belowChain_sound pairedBlock0 hn (by omega) (by omega)
        ·
          by_cases h2 : n < 5113344
          ·
            exact belowChain_sound pairedBlock1 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock2 hn (by omega) (by omega)
      ·
        by_cases h4 : n < 5252264
        ·
          exact belowChain_sound pairedBlock3 hn (by omega) (by omega)
        ·
          by_cases h5 : n < 5309892
          ·
            exact belowChain_sound pairedBlock4 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock5 hn (by omega) (by omega)
    ·
      by_cases h9 : n < 5466168
      ·
        by_cases h7 : n < 5384697
        ·
          exact belowChain_sound pairedBlock6 hn (by omega) (by omega)
        ·
          by_cases h8 : n < 5399800
          ·
            exact belowChain_sound pairedBlock7 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock8 hn (by omega) (by omega)
      ·
        by_cases h10 : n < 5506048
        ·
          exact belowChain_sound pairedBlock9 hn (by omega) (by omega)
        ·
          by_cases h11 : n < 5559996
          ·
            exact belowChain_sound pairedBlock10 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock11 hn (by omega) (by omega)
  ·
    by_cases h18 : n < 5793513
    ·
      by_cases h15 : n < 5689990
      ·
        by_cases h13 : n < 5599041
        ·
          exact belowChain_sound pairedBlock12 hn (by omega) (by omega)
        ·
          by_cases h14 : n < 5652387
          ·
            exact belowChain_sound pairedBlock13 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock14 hn (by omega) (by omega)
      ·
        by_cases h16 : n < 5727999
        ·
          exact belowChain_sound pairedBlock15 hn (by omega) (by omega)
        ·
          by_cases h17 : n < 5764743
          ·
            exact belowChain_sound pairedBlock16 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock17 hn (by omega) (by omega)
    ·
      by_cases h21 : n < 5889233
      ·
        by_cases h19 : n < 5828999
        ·
          exact belowChain_sound pairedBlock18 hn (by omega) (by omega)
        ·
          by_cases h20 : n < 5869998
          ·
            exact belowChain_sound pairedBlock19 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock20 hn (by omega) (by omega)
      ·
        by_cases h23 : n < 5940893
        ·
          by_cases h22 : n < 5915994
          ·
            exact belowChain_sound pairedBlock21 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock22 hn (by omega) (by omega)
        ·
          by_cases h24 : n < 5967998
          ·
            exact belowChain_sound pairedBlock23 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock24 hn (by omega) (by omega)
end RecordDigitBound
theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro n lo hi
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBound.pairedUpper lo hi
