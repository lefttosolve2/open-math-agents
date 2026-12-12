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
private theorem pairedBlock0 : belowChain 1735000 1713374 [(1719997,1312),(1726391,1314),(1731157,1316),(1734999,1318)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock1 : belowChain 1747798 1735000 [(1737323,1319),(1739114,1319),(1740023,1320),(1747797,1323)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock2 : belowChain 1759996 1747798 [(1750935,1324),(1755746,1326),(1758116,1326),(1759995,1327)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock3 : belowChain 1771242 1759996 [(1761679,1328),(1766581,1330),(1769494,1331),(1771241,1331)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock4 : belowChain 1780496 1771242 [(1775993,1333),(1778255,1334),(1779779,1335),(1780495,1335)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock5 : belowChain 1790091 1780496 [(1784898,1337),(1787239,1337),(1788803,1338),(1790090,1338)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock6 : belowChain 1795850 1790091 [(1791997,1339),(1793797,1340),(1794526,1340),(1795849,1341)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock7 : belowChain 1798824 1795850 [(1796696,1341),(1797479,1341),(1797998,1341),(1798823,1342)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock8 : belowChain 1799916 1798824 [(1799197,1342),(1799597,1342),(1799797,1342),(1799915,1342)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock9 : belowChain 1823558 1799916 [(1799979,1342),(1799998,1342),(1809560,1346),(1823557,1351)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock10 : belowChain 1856603 1823558 [(1833835,1355),(1840940,1357),(1849885,1361),(1856602,1363)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock11 : belowChain 1877208 1856603 [(1862195,1365),(1868996,1368),(1872002,1369),(1877207,1371)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock12 : belowChain 1889670 1877208 [(1879949,1372),(1881197,1372),(1886998,1374),(1889669,1375)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock13 : belowChain 1899999 1889670 [(1890841,1376),(1895997,1377),(1898994,1379),(1899998,1379)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock14 : belowChain 1919998 1899999 [(1905095,1381),(1913699,1384),(1917649,1385),(1919997,1386)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock15 : belowChain 1940576 1919998 [(1928933,1389),(1934696,1391),(1937997,1393),(1940575,1394)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock16 : belowChain 1955596 1940576 [(1945893,1395),(1948644,1396),(1950167,1397),(1955595,1399)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock17 : belowChain 1964392 1955596 [(1957944,1400),(1959195,1400),(1959997,1400),(1964391,1402)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock18 : belowChain 1975999 1964392 [(1968866,1404),(1970993,1404),(1973997,1405),(1975998,1406)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock19 : belowChain 1979956 1975999 [(1977871,1407),(1978899,1407),(1979597,1407),(1979955,1408)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock20 : belowChain 1990642 1979956 [(1980161,1408),(1986998,1410),(1988998,1411),(1990641,1411)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock21 : belowChain 1996767 1990642 [(1993494,1412),(1994898,1413),(1995715,1413),(1996766,1414)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock22 : belowChain 1999598 1996767 [(1997751,1414),(1998104,1414),(1999038,1414),(1999597,1415)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock23 : belowChain 2014384 1999598 [(1999889,1415),(1999997,1415),(2000771,1415),(2014383,1420)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock24 : belowChain 2058445 2014384 [(2027696,1424),(2036996,1428),(2046487,1431),(2058444,1435)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock25 : belowChain 2093994 2058445 [(2067533,1438),(2073676,1441),(2084696,1444),(2093993,1448)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock26 : belowChain 2145153 2093994 [(2099996,1450),(2112362,1454),(2132090,1461),(2145152,1465)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock27 : belowChain 2190384 2145153 [(2155175,1469),(2161598,1471),(2178837,1477),(2190383,1480)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock28 : belowChain 2227168 2190384 [(2199974,1484),(2206259,1486),(2217898,1490),(2227167,1493)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock29 : belowChain 2264397 2227168 [(2236805,1496),(2242651,1498),(2252213,1501),(2264396,1505)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock30 : belowChain 2292636 2264397 [(2273178,1508),(2277998,1510),(2281460,1511),(2292635,1515)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock31 : belowChain 2317436 2292636 [(2298331,1517),(2302391,1518),(2309994,1520),(2317435,1523)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock32 : belowChain 2339997 2317436 [(2323950,1525),(2332365,1528),(2337607,1529),(2339996,1530)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock33 : belowChain 2367603 2339997 [(2347175,1533),(2353211,1535),(2360066,1537),(2367602,1539)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock34 : belowChain 2386899 2367603 [(2371103,1540),(2377019,1542),(2381390,1544),(2386898,1545)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock35 : belowChain 2389765 2386899 [(2389764,1546)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pairedUpper {n : ℕ} (lo : 1713374 ≤ n) (hi : n < 2389765) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have hn : 0 < n := by omega
  by_cases h18 : n < 1964392
  ·
    by_cases h9 : n < 1799916
    ·
      by_cases h4 : n < 1771242
      ·
        by_cases h2 : n < 1747798
        ·
          by_cases h1 : n < 1735000
          ·
            exact belowChain_sound pairedBlock0 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock1 hn (by omega) (by omega)
        ·
          by_cases h3 : n < 1759996
          ·
            exact belowChain_sound pairedBlock2 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock3 hn (by omega) (by omega)
      ·
        by_cases h6 : n < 1790091
        ·
          by_cases h5 : n < 1780496
          ·
            exact belowChain_sound pairedBlock4 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock5 hn (by omega) (by omega)
        ·
          by_cases h7 : n < 1795850
          ·
            exact belowChain_sound pairedBlock6 hn (by omega) (by omega)
          ·
            by_cases h8 : n < 1798824
            ·
              exact belowChain_sound pairedBlock7 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock8 hn (by omega) (by omega)
    ·
      by_cases h13 : n < 1889670
      ·
        by_cases h11 : n < 1856603
        ·
          by_cases h10 : n < 1823558
          ·
            exact belowChain_sound pairedBlock9 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock10 hn (by omega) (by omega)
        ·
          by_cases h12 : n < 1877208
          ·
            exact belowChain_sound pairedBlock11 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock12 hn (by omega) (by omega)
      ·
        by_cases h15 : n < 1919998
        ·
          by_cases h14 : n < 1899999
          ·
            exact belowChain_sound pairedBlock13 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock14 hn (by omega) (by omega)
        ·
          by_cases h16 : n < 1940576
          ·
            exact belowChain_sound pairedBlock15 hn (by omega) (by omega)
          ·
            by_cases h17 : n < 1955596
            ·
              exact belowChain_sound pairedBlock16 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock17 hn (by omega) (by omega)
  ·
    by_cases h27 : n < 2145153
    ·
      by_cases h22 : n < 1996767
      ·
        by_cases h20 : n < 1979956
        ·
          by_cases h19 : n < 1975999
          ·
            exact belowChain_sound pairedBlock18 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock19 hn (by omega) (by omega)
        ·
          by_cases h21 : n < 1990642
          ·
            exact belowChain_sound pairedBlock20 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock21 hn (by omega) (by omega)
      ·
        by_cases h24 : n < 2014384
        ·
          by_cases h23 : n < 1999598
          ·
            exact belowChain_sound pairedBlock22 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock23 hn (by omega) (by omega)
        ·
          by_cases h25 : n < 2058445
          ·
            exact belowChain_sound pairedBlock24 hn (by omega) (by omega)
          ·
            by_cases h26 : n < 2093994
            ·
              exact belowChain_sound pairedBlock25 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock26 hn (by omega) (by omega)
    ·
      by_cases h31 : n < 2292636
      ·
        by_cases h29 : n < 2227168
        ·
          by_cases h28 : n < 2190384
          ·
            exact belowChain_sound pairedBlock27 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock28 hn (by omega) (by omega)
        ·
          by_cases h30 : n < 2264397
          ·
            exact belowChain_sound pairedBlock29 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock30 hn (by omega) (by omega)
      ·
        by_cases h33 : n < 2339997
        ·
          by_cases h32 : n < 2317436
          ·
            exact belowChain_sound pairedBlock31 hn (by omega) (by omega)
          ·
            exact belowChain_sound pairedBlock32 hn (by omega) (by omega)
        ·
          by_cases h34 : n < 2367603
          ·
            exact belowChain_sound pairedBlock33 hn (by omega) (by omega)
          ·
            by_cases h35 : n < 2386899
            ·
              exact belowChain_sound pairedBlock34 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock35 hn (by omega) (by omega)
end RecordDigitBound
theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro n lo hi
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBound.pairedUpper lo hi
