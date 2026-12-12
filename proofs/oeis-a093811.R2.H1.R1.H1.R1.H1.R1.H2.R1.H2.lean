import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H2_R1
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
private theorem pairedBlock0 : belowChain 640422 631266 [(635183,797),(637475,799),(639155,800),(640421,801)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock1 : belowChain 651556 640422 [(645011,804),(647888,805),(649626,806),(651555,808)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock2 : belowChain 659448 651556 [(655474,810),(657190,811),(658385,812),(659447,813)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock3 : belowChain 666974 659448 [(659997,813),(661919,814),(664980,816),(666973,817)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock4 : belowChain 670868 666974 [(668492,818),(669455,819),(669998,819),(670867,820)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock5 : belowChain 677592 670868 [(672998,821),(675071,822),(676439,823),(677591,824)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock6 : belowChain 679799 677592 [(678075,824),(678798,824),(679195,825),(679798,825)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock7 : belowChain 684964 679799 [(679998,825),(680996,826),(683898,827),(684963,828)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock8 : belowChain 688767 684964 [(685999,829),(687216,829),(687997,830),(688766,830)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock9 : belowChain 690696 688767 [(689264,831),(689798,831),(689998,831),(690695,832)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock10 : belowChain 695799 690696 [(692981,833),(693998,834),(695092,834),(695798,835)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock11 : belowChain 698087 695799 [(696263,835),(697045,835),(697797,836),(698086,836)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock12 : belowChain 699599 698087 [(698698,836),(698998,837),(699194,837),(699598,837)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock13 : belowChain 700035 699599 [(699801,837),(699920,837),(699988,837),(700034,837)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock14 : belowChain 714975 700035 [(704535,840),(709622,843),(712238,844),(714974,846)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock15 : belowChain 719811 714975 [(716696,847),(717998,848),(719195,849),(719810,849)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock16 : belowChain 734495 719811 [(720069,849),(726998,853),(730484,855),(734494,858)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock17 : belowChain 740464 734495 [(736124,858),(737997,860),(739591,860),(740463,861)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock18 : belowChain 748335 740464 [(743994,863),(746273,864),(747486,865),(748334,866)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock19 : belowChain 753799 748335 [(749517,866),(749998,867),(751595,867),(753798,869)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock20 : belowChain 758229 753799 [(755072,869),(755995,870),(757451,871),(758228,871)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock21 : belowChain 762762 758229 [(758998,872),(759679,872),(759998,872),(762761,874)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock22 : belowChain 768231 762762 [(765313,875),(766898,876),(767752,877),(768230,877)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock23 : belowChain 772999 768231 [(769343,878),(769924,878),(770336,878),(772998,880)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock24 : belowChain 776998 772999 [(773998,880),(775340,881),(775998,881),(776997,882)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock25 : belowChain 779100 776998 [(777597,882),(778049,883),(778788,883),(779099,883)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock26 : belowChain 779960 779100 [(779579,883),(779763,884),(779884,884),(779959,884)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock27 : belowChain 785598 779960 [(779995,884),(780160,884),(783798,886),(785597,887)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock28 : belowChain 788954 785598 [(787111,888),(787898,888),(788375,888),(788953,889)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock29 : belowChain 790415 788954 [(789326,889),(789797,889),(789998,889),(790414,890)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock30 : belowChain 795146 790415 [(791981,890),(793139,891),(794351,892),(795145,892)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock31 : belowChain 797276 795146 [(795798,893),(796175,893),(796894,893),(797275,893)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock32 : belowChain 797999 797276 [(797615,894),(797845,894),(797957,894),(797998,894)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock33 : belowChain 799158 797999 [(798455,894),(798845,894),(798998,894),(799157,894)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock34 : belowChain 799899 799158 [(799498,895),(799698,895),(799798,895),(799898,895)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock35 : belowChain 799999 799899 [(799937,895),(799978,895),(799991,895),(799998,895)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock36 : belowChain 818909 799999 [(800441,895),(807480,899),(811970,902),(818908,905)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock37 : belowChain 833997 818909 [(824757,909),(827898,910),(830675,912),(833996,914)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock38 : belowChain 840021 833997 [(836276,915),(838012,916),(839513,917),(840020,917)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock39 : belowChain 854899 840021 [(845996,920),(848998,922),(850703,923),(854898,925)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock40 : belowChain 861596 854899 [(856898,926),(858167,927),(859998,928),(861595,929)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock41 : belowChain 868518 861596 [(864231,930),(866843,932),(867778,932),(868517,932)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock42 : belowChain 873977 868518 [(869175,933),(869798,933),(870101,933),(873976,935)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock43 : belowChain 878495 873977 [(875898,936),(876998,937),(877887,937),(878494,938)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock44 : belowChain 880022 878495 [(878998,938),(879559,938),(879898,939),(880021,939)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock45 : belowChain 887850 880022 [(883728,941),(885557,942),(887096,942),(887849,943)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock46 : belowChain 889899 887850 [(888222,943),(888997,943),(889449,944),(889898,944)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock47 : belowChain 894591 889899 [(890083,944),(892535,945),(893889,946),(894590,946)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock48 : belowChain 896857 894591 [(895439,947),(895899,947),(896293,947),(896856,948)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock49 : belowChain 898699 896857 [(897128,948),(897801,948),(898127,948),(898698,948)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock50 : belowChain 899699 898699 [(898927,949),(899076,949),(899499,949),(899698,949)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock51 : belowChain 899989 899699 [(899819,949),(899899,949),(899969,949),(899988,949)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock52 : belowChain 915998 899989 [(899998,949),(901169,950),(910436,955),(915997,958)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock53 : belowChain 932104 915998 [(919991,960),(923985,962),(928898,964),(932103,966)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock54 : belowChain 940415 932104 [(935797,968),(937799,969),(939361,970),(940414,970)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock55 : belowChain 949791 940415 [(944898,973),(946898,974),(948351,974),(949790,975)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock56 : belowChain 956694 949791 [(950375,975),(953779,977),(955618,978),(956693,979)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock57 : belowChain 959408 956694 [(957467,979),(958085,979),(958967,980),(959407,980)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock58 : belowChain 966899 959408 [(959867,980),(959998,980),(963494,982),(966898,984)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock59 : belowChain 973890 966899 [(968381,985),(969597,985),(970311,986),(973889,987)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock60 : belowChain 977899 973890 [(975155,988),(976422,989),(977327,989),(977898,989)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock61 : belowChain 979710 977899 [(978284,990),(978898,990),(979185,990),(979709,990)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock62 : belowChain 984799 979710 [(979898,990),(979998,990),(981707,991),(984798,993)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock63 : belowChain 988264 984799 [(985995,993),(986998,994),(987821,994),(988263,995)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock64 : belowChain 989967 988264 [(988982,995),(989399,995),(989798,995),(989966,995)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock65 : belowChain 995798 989967 [(990023,995),(993889,997),(994994,998),(995797,998)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock66 : belowChain 997995 995798 [(996263,999),(997071,999),(997734,999),(997994,999)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock67 : belowChain 999280 997995 [(998235,1000),(998798,1000),(998998,1000),(999279,1000)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock68 : belowChain 999989 999280 [(999598,1000),(999798,1000),(999935,1000),(999988,1000)] = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 180000000 in
private theorem pairedBlock69 : belowChain 1000000 999989 [(999998,1000),(999999,1000)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pairedUpper {n : ℕ} (lo : 631266 ≤ n) (hi : n < 1000000) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have hn : 0 < n := by omega
  by_cases h35 : n < 799899
  ·
    by_cases h17 : n < 734495
    ·
      by_cases h8 : n < 684964
      ·
        by_cases h4 : n < 666974
        ·
          by_cases h2 : n < 651556
          ·
            by_cases h1 : n < 640422
            ·
              exact belowChain_sound pairedBlock0 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock1 hn (by omega) (by omega)
          ·
            by_cases h3 : n < 659448
            ·
              exact belowChain_sound pairedBlock2 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock3 hn (by omega) (by omega)
        ·
          by_cases h6 : n < 677592
          ·
            by_cases h5 : n < 670868
            ·
              exact belowChain_sound pairedBlock4 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock5 hn (by omega) (by omega)
          ·
            by_cases h7 : n < 679799
            ·
              exact belowChain_sound pairedBlock6 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock7 hn (by omega) (by omega)
      ·
        by_cases h12 : n < 698087
        ·
          by_cases h10 : n < 690696
          ·
            by_cases h9 : n < 688767
            ·
              exact belowChain_sound pairedBlock8 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock9 hn (by omega) (by omega)
          ·
            by_cases h11 : n < 695799
            ·
              exact belowChain_sound pairedBlock10 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock11 hn (by omega) (by omega)
        ·
          by_cases h14 : n < 700035
          ·
            by_cases h13 : n < 699599
            ·
              exact belowChain_sound pairedBlock12 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock13 hn (by omega) (by omega)
          ·
            by_cases h15 : n < 714975
            ·
              exact belowChain_sound pairedBlock14 hn (by omega) (by omega)
            ·
              by_cases h16 : n < 719811
              ·
                exact belowChain_sound pairedBlock15 hn (by omega) (by omega)
              ·
                exact belowChain_sound pairedBlock16 hn (by omega) (by omega)
    ·
      by_cases h26 : n < 779100
      ·
        by_cases h21 : n < 758229
        ·
          by_cases h19 : n < 748335
          ·
            by_cases h18 : n < 740464
            ·
              exact belowChain_sound pairedBlock17 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock18 hn (by omega) (by omega)
          ·
            by_cases h20 : n < 753799
            ·
              exact belowChain_sound pairedBlock19 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock20 hn (by omega) (by omega)
        ·
          by_cases h23 : n < 768231
          ·
            by_cases h22 : n < 762762
            ·
              exact belowChain_sound pairedBlock21 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock22 hn (by omega) (by omega)
          ·
            by_cases h24 : n < 772999
            ·
              exact belowChain_sound pairedBlock23 hn (by omega) (by omega)
            ·
              by_cases h25 : n < 776998
              ·
                exact belowChain_sound pairedBlock24 hn (by omega) (by omega)
              ·
                exact belowChain_sound pairedBlock25 hn (by omega) (by omega)
      ·
        by_cases h30 : n < 790415
        ·
          by_cases h28 : n < 785598
          ·
            by_cases h27 : n < 779960
            ·
              exact belowChain_sound pairedBlock26 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock27 hn (by omega) (by omega)
          ·
            by_cases h29 : n < 788954
            ·
              exact belowChain_sound pairedBlock28 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock29 hn (by omega) (by omega)
        ·
          by_cases h32 : n < 797276
          ·
            by_cases h31 : n < 795146
            ·
              exact belowChain_sound pairedBlock30 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock31 hn (by omega) (by omega)
          ·
            by_cases h33 : n < 797999
            ·
              exact belowChain_sound pairedBlock32 hn (by omega) (by omega)
            ·
              by_cases h34 : n < 799158
              ·
                exact belowChain_sound pairedBlock33 hn (by omega) (by omega)
              ·
                exact belowChain_sound pairedBlock34 hn (by omega) (by omega)
  ·
    by_cases h52 : n < 899989
    ·
      by_cases h43 : n < 873977
      ·
        by_cases h39 : n < 840021
        ·
          by_cases h37 : n < 818909
          ·
            by_cases h36 : n < 799999
            ·
              exact belowChain_sound pairedBlock35 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock36 hn (by omega) (by omega)
          ·
            by_cases h38 : n < 833997
            ·
              exact belowChain_sound pairedBlock37 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock38 hn (by omega) (by omega)
        ·
          by_cases h41 : n < 861596
          ·
            by_cases h40 : n < 854899
            ·
              exact belowChain_sound pairedBlock39 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock40 hn (by omega) (by omega)
          ·
            by_cases h42 : n < 868518
            ·
              exact belowChain_sound pairedBlock41 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock42 hn (by omega) (by omega)
      ·
        by_cases h47 : n < 889899
        ·
          by_cases h45 : n < 880022
          ·
            by_cases h44 : n < 878495
            ·
              exact belowChain_sound pairedBlock43 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock44 hn (by omega) (by omega)
          ·
            by_cases h46 : n < 887850
            ·
              exact belowChain_sound pairedBlock45 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock46 hn (by omega) (by omega)
        ·
          by_cases h49 : n < 896857
          ·
            by_cases h48 : n < 894591
            ·
              exact belowChain_sound pairedBlock47 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock48 hn (by omega) (by omega)
          ·
            by_cases h50 : n < 898699
            ·
              exact belowChain_sound pairedBlock49 hn (by omega) (by omega)
            ·
              by_cases h51 : n < 899699
              ·
                exact belowChain_sound pairedBlock50 hn (by omega) (by omega)
              ·
                exact belowChain_sound pairedBlock51 hn (by omega) (by omega)
    ·
      by_cases h61 : n < 977899
      ·
        by_cases h56 : n < 949791
        ·
          by_cases h54 : n < 932104
          ·
            by_cases h53 : n < 915998
            ·
              exact belowChain_sound pairedBlock52 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock53 hn (by omega) (by omega)
          ·
            by_cases h55 : n < 940415
            ·
              exact belowChain_sound pairedBlock54 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock55 hn (by omega) (by omega)
        ·
          by_cases h58 : n < 959408
          ·
            by_cases h57 : n < 956694
            ·
              exact belowChain_sound pairedBlock56 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock57 hn (by omega) (by omega)
          ·
            by_cases h59 : n < 966899
            ·
              exact belowChain_sound pairedBlock58 hn (by omega) (by omega)
            ·
              by_cases h60 : n < 973890
              ·
                exact belowChain_sound pairedBlock59 hn (by omega) (by omega)
              ·
                exact belowChain_sound pairedBlock60 hn (by omega) (by omega)
      ·
        by_cases h65 : n < 989967
        ·
          by_cases h63 : n < 984799
          ·
            by_cases h62 : n < 979710
            ·
              exact belowChain_sound pairedBlock61 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock62 hn (by omega) (by omega)
          ·
            by_cases h64 : n < 988264
            ·
              exact belowChain_sound pairedBlock63 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock64 hn (by omega) (by omega)
        ·
          by_cases h67 : n < 997995
          ·
            by_cases h66 : n < 995798
            ·
              exact belowChain_sound pairedBlock65 hn (by omega) (by omega)
            ·
              exact belowChain_sound pairedBlock66 hn (by omega) (by omega)
          ·
            by_cases h68 : n < 999280
            ·
              exact belowChain_sound pairedBlock67 hn (by omega) (by omega)
            ·
              by_cases h69 : n < 999989
              ·
                exact belowChain_sound pairedBlock68 hn (by omega) (by omega)
              ·
                exact belowChain_sound pairedBlock69 hn (by omega) (by omega)
end RecordDigitBound
theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n lo hi
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBound.pairedUpper lo hi
