import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private theorem pairedBlock0 : belowChain 1031412 1000000 [(1009777,1005),(1018208,1010),(1023866,1012),(1031411,1016)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock1 : belowChain 1053324 1031412 [(1036783,1019),(1042049,1021),(1048585,1025),(1053323,1027)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock2 : belowChain 1075932 1053324 [(1060775,1030),(1067595,1034),(1072385,1036),(1075931,1038)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock3 : belowChain 1093271 1075932 [(1077999,1039),(1079996,1040),(1087331,1043),(1093270,1046)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock4 : belowChain 1110928 1093271 [(1098161,1048),(1100791,1050),(1105892,1052),(1110927,1055)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock5 : belowChain 1127997 1110928 [(1115797,1057),(1118108,1058),(1120055,1059),(1127996,1063)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock6 : belowChain 1139988 1127997 [(1133797,1065),(1136571,1067),(1138787,1068),(1139987,1068)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock7 : belowChain 1155840 1139988 [(1142531,1069),(1148396,1072),(1151990,1074),(1155839,1076)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock8 : belowChain 1168999 1155840 [(1157998,1077),(1160096,1078),(1165995,1080),(1168998,1082)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock9 : belowChain 1180193 1168999 [(1170534,1082),(1175393,1085),(1177805,1086),(1180192,1087)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock10 : belowChain 1191250 1180193 [(1184996,1089),(1187975,1090),(1189797,1091),(1191249,1092)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock11 : belowChain 1197516 1191250 [(1193666,1093),(1195039,1094),(1196103,1094),(1197515,1095)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock12 : belowChain 1199964 1197516 [(1198515,1095),(1199377,1096),(1199735,1096),(1199963,1096)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock13 : belowChain 1238040 1199964 [(1200119,1096),(1217854,1104),(1229510,1109),(1238039,1113)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock14 : belowChain 1260987 1238040 [(1244550,1116),(1250090,1119),(1257337,1122),(1260986,1123)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock15 : belowChain 1288936 1260987 [(1271296,1128),(1276987,1131),(1282334,1133),(1288935,1136)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock16 : belowChain 1310994 1288936 [(1293577,1138),(1298425,1140),(1301852,1141),(1310993,1145)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock17 : belowChain 1330389 1310994 [(1316525,1148),(1319995,1149),(1324781,1151),(1330388,1154)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock18 : belowChain 1349783 1330389 [(1335997,1156),(1339998,1158),(1345377,1160),(1349782,1162)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock19 : belowChain 1360782 1349783 [(1351555,1163),(1356582,1165),(1358996,1166),(1360781,1167)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock20 : belowChain 1377677 1360782 [(1367975,1170),(1371985,1172),(1375406,1173),(1377676,1174)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock21 : belowChain 1390194 1377677 [(1379396,1175),(1380167,1175),(1386903,1178),(1390193,1180)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock22 : belowChain 1397999 1390194 [(1392985,1181),(1394998,1182),(1396998,1182),(1397998,1183)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock23 : belowChain 1409997 1397999 [(1399197,1183),(1399824,1184),(1400035,1184),(1409996,1188)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock24 : belowChain 1435335 1409997 [(1419313,1192),(1425203,1194),(1430783,1197),(1435334,1199)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock25 : belowChain 1449995 1435335 [(1438247,1200),(1439696,1200),(1440351,1201),(1449994,1205)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock26 : belowChain 1469871 1449995 [(1456811,1207),(1462220,1210),(1467395,1212),(1469870,1213)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock27 : belowChain 1481468 1469871 [(1471559,1214),(1475997,1215),(1479494,1217),(1481467,1218)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock28 : belowChain 1494249 1481468 [(1485998,1220),(1489811,1221),(1492105,1222),(1494248,1223)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock29 : belowChain 1499800 1494249 [(1495997,1224),(1497989,1224),(1499183,1225),(1499799,1225)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock30 : belowChain 1519960 1499800 [(1500053,1225),(1509979,1229),(1515736,1232),(1519959,1233)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock31 : belowChain 1541600 1519960 [(1523993,1235),(1531997,1238),(1537811,1241),(1541599,1242)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock32 : belowChain 1558756 1541600 [(1549597,1245),(1553425,1247),(1556387,1248),(1558755,1249)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock33 : belowChain 1574320 1558756 [(1559979,1249),(1561367,1250),(1568998,1253),(1574319,1255)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock34 : belowChain 1585067 1574320 [(1577191,1256),(1579195,1257),(1580375,1258),(1585066,1259)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock35 : belowChain 1595520 1585067 [(1588711,1261),(1590395,1262),(1593494,1263),(1595519,1264)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock36 : belowChain 1599598 1595520 [(1596410,1264),(1597997,1265),(1598898,1265),(1599597,1265)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock37 : belowChain 1623314 1599598 [(1599997,1265),(1601911,1266),(1614731,1271),(1623313,1275)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock38 : belowChain 1655964 1623314 [(1635388,1279),(1644292,1283),(1649994,1285),(1655963,1287)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock39 : belowChain 1674588 1655964 [(1662443,1290),(1667939,1292),(1671431,1293),(1674587,1295)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock40 : belowChain 1688990 1674588 [(1677593,1296),(1679407,1296),(1680037,1297),(1688989,1300)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock41 : belowChain 1700101 1688990 [(1691997,1301),(1696931,1303),(1698998,1304),(1700100,1304)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock42 : belowChain 1713374 1700101 [(1709066,1308),(1713373,1309)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pairedUpper {n : ℕ} (lo : 1000000 ≤ n) (hi : n < 1713374) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have hn : 0 < n := by omega
  by_cases h21 : n < 1377677
  ·
    by_cases h10 : n < 1180193
    ·
      by_cases h5 : n < 1110928
      ·
        by_cases h2 : n < 1053324
        ·
          by_cases h1 : n < 1031412
          ·
            exact belowChain_sound pairedBlock0 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock1 hn (by omega) (by omega)
        ·
          by_cases h3 : n < 1075932
          ·
            exact belowChain_sound pairedBlock2 hn (by omega) (by omega)
          ·
            by_cases h4 : n < 1093271
            ·
              exact belowChain_sound pairedBlock3 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock4 hn (by omega) (by omega)
      ·
        by_cases h7 : n < 1139988
        ·
          by_cases h6 : n < 1127997
          ·
            exact belowChain_sound pairedBlock5 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock6 hn (by omega) (by omega)
        ·
          by_cases h8 : n < 1155840
          ·
            exact belowChain_sound pairedBlock7 hn (by omega) (by omega)
          ·
            by_cases h9 : n < 1168999
            ·
              exact belowChain_sound pairedBlock8 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock9 hn (by omega) (by omega)
    ·
      by_cases h15 : n < 1260987
      ·
        by_cases h12 : n < 1197516
        ·
          by_cases h11 : n < 1191250
          ·
            exact belowChain_sound pairedBlock10 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock11 hn (by omega) (by omega)
        ·
          by_cases h13 : n < 1199964
          ·
            exact belowChain_sound pairedBlock12 hn (by omega) (by omega)
          ·
            by_cases h14 : n < 1238040
            ·
              exact belowChain_sound pairedBlock13 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock14 hn (by omega) (by omega)
      ·
        by_cases h18 : n < 1330389
        ·
          by_cases h16 : n < 1288936
          ·
            exact belowChain_sound pairedBlock15 hn (by omega) (by omega)
          ·
            by_cases h17 : n < 1310994
            ·
              exact belowChain_sound pairedBlock16 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock17 hn (by omega) (by omega)
        ·
          by_cases h19 : n < 1349783
          ·
            exact belowChain_sound pairedBlock18 hn (by omega) (by omega)
          ·
            by_cases h20 : n < 1360782
            ·
              exact belowChain_sound pairedBlock19 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock20 hn (by omega) (by omega)
  ·
    by_cases h32 : n < 1541600
    ·
      by_cases h26 : n < 1449995
      ·
        by_cases h23 : n < 1397999
        ·
          by_cases h22 : n < 1390194
          ·
            exact belowChain_sound pairedBlock21 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock22 hn (by omega) (by omega)
        ·
          by_cases h24 : n < 1409997
          ·
            exact belowChain_sound pairedBlock23 hn (by omega) (by omega)
          ·
            by_cases h25 : n < 1435335
            ·
              exact belowChain_sound pairedBlock24 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock25 hn (by omega) (by omega)
      ·
        by_cases h29 : n < 1494249
        ·
          by_cases h27 : n < 1469871
          ·
            exact belowChain_sound pairedBlock26 hn (by omega) (by omega)
          ·
            by_cases h28 : n < 1481468
            ·
              exact belowChain_sound pairedBlock27 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock28 hn (by omega) (by omega)
        ·
          by_cases h30 : n < 1499800
          ·
            exact belowChain_sound pairedBlock29 hn (by omega) (by omega)
          ·
            by_cases h31 : n < 1519960
            ·
              exact belowChain_sound pairedBlock30 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock31 hn (by omega) (by omega)
    ·
      by_cases h37 : n < 1599598
      ·
        by_cases h34 : n < 1574320
        ·
          by_cases h33 : n < 1558756
          ·
            exact belowChain_sound pairedBlock32 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock33 hn (by omega) (by omega)
        ·
          by_cases h35 : n < 1585067
          ·
            exact belowChain_sound pairedBlock34 hn (by omega) (by omega)
          ·
            by_cases h36 : n < 1595520
            ·
              exact belowChain_sound pairedBlock35 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock36 hn (by omega) (by omega)
      ·
        by_cases h40 : n < 1674588
        ·
          by_cases h38 : n < 1623314
          ·
            exact belowChain_sound pairedBlock37 hn (by omega) (by omega)
          ·
            by_cases h39 : n < 1655964
            ·
              exact belowChain_sound pairedBlock38 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock39 hn (by omega) (by omega)
        ·
          by_cases h41 : n < 1688990
          ·
            exact belowChain_sound pairedBlock40 hn (by omega) (by omega)
          ·
            by_cases h42 : n < 1700101
            ·
              exact belowChain_sound pairedBlock41 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock42 hn (by omega) (by omega)
end RecordDigitBound
theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro n lo hi
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBound.pairedUpper lo hi
