import OMAReductions.R_Erdos1135_erdos_1135_R2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
# Odd-run and endpoint tests for the Collatz affine equation

The reduction of @ubuwaits supplies the parity-word target. Its positive gap is D = 2^k−3^s,
where s is the odd count and q = k−s. Every integral word with just one cyclic odd run
satisfies D ∣ 2^q−1. We prove a finite part of the classical one-cycle obstruction in Lean
using two Farey intervals and certified logarithm bounds. It actually applies to every word
whose gap divides 2^q−1: when s ≥ 94 it forces s ≥ 157415167403180186412518096334952709.

For an arbitrary word, only boundaries of even runs are needed to test for a fixed point.
The weighted sum over right endpoints minus the sum over left endpoints equals D(n+1).
This gives a finite divisibility and size test for the surviving words. The absence of
nontrivial positive Collatz cycles in general remains open.

For the stronger classical results on one or several cyclic runs, see Christian Hercher,
“There are no Collatz m-Cycles with m ≤ 91”, Journal of Integer Sequences 26 (2023),
https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R4
open Finset Real
open scoped BigOperators

private def partialSum (x : ℚ) (n : ℕ) : ℚ :=
  ((List.range n).map (fun i : ℕ => x^(2*i+1)/(2*(i:ℚ)+1))).sum

private theorem cast_partialSum (x : ℚ) (n : ℕ) :
    (partialSum x n : ℝ) = ∑ i ∈ range n, (x:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    simp [partialSum,List.range_succ]

private theorem enclosure (x lo hi : ℚ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x < 1)
    (hl : lo < 2*partialSum x n)
    (hh : 2*(partialSum x n+x^(2*n+1)/(1-x^2)) < hi) :
    (lo:ℝ) < Real.log ((1+(x:ℝ))/(1-x)) ∧ Real.log ((1+(x:ℝ))/(1-x)) < (hi:ℝ) := by
  have x0 : (0:ℝ) ≤ x := by exact_mod_cast h0
  have x1 : (x:ℝ) < 1 := by exact_mod_cast h1
  have low := Real.sum_range_le_log_div x0 x1 n
  have high := Real.sum_range_sub_log_div_le (x := (x:ℝ)) (by simpa only [abs_of_nonneg x0] using x1) n
  rw [← cast_partialSum] at low
  rw [← cast_partialSum,abs_of_nonneg x0] at high
  have hl' : (lo:ℝ) < 2*(partialSum x n:ℝ) := by exact_mod_cast hl
  have hh' : 2*((partialSum x n:ℝ)+(x:ℝ)^(2*n+1)/(1-(x:ℝ)^2)) < (hi:ℝ) := by exact_mod_cast hh
  exact ⟨by linarith,by linarith [(abs_le.mp high).2]⟩

private def lowerTwo : ℚ := 693147180559945309417232121458176568075500134360255254120680009493393621969694715605 / 10^84
private def lowerThree : ℚ := 1098612288668109691395245236922525704647490557822749451734694333637494293218608966873 / 10^84
private def err : ℚ := 1 / 10^84

set_option maxRecDepth 8192 in
private theorem log_two :
    (lowerTwo : ℝ) < Real.log 2 ∧ Real.log 2 < ((lowerTwo+err : ℚ) : ℝ) := by
  have h := enclosure ((1:ℚ)/3) lowerTwo (lowerTwo+err) 145 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  convert h using 2

set_option maxRecDepth 8192 in
private theorem log_three :
    (lowerThree : ℝ) < Real.log 3 ∧ Real.log 3 < ((lowerThree+err : ℚ) : ℝ) := by
  have h := enclosure ((1:ℚ)/2) lowerThree (lowerThree+err) 145 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  convert h using 2

private theorem sep_bound {a b c d k s : ℕ} (eqDet : c*b=a*d+1)
    (lower : a*s < b*k) (upper : d*k < c*s) : b+d ≤ s := by
  have h1 : (a:ℤ)*s+1 ≤ (b:ℤ)*k := by exact_mod_cast lower
  have h2 : (d:ℤ)*k+1 ≤ (c:ℤ)*s := by exact_mod_cast upper
  have det : (c:ℤ)*b=(a:ℤ)*d+1 := by exact_mod_cast eqDet
  have h3 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg d)
  have h4 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg b)
  have hs : (b:ℤ)+d ≤ s := by nlinarith only [h3,h4,congrArg (fun x : ℤ => x*s) det]
  exact_mod_cast hs

private theorem neighbor_bound {a b c d k s : ℕ} {ε : ℝ} (hb : 0 < b) (hd : 0 < d) (hs : 0 < s)
    (det : c*b = a*d+1) (hl : (a:ℝ)*log 2 < (b:ℝ)*log 3)
    (he : 0 < ε) (hr : (d:ℝ)*ε ≤ (c:ℝ)*log 2-(d:ℝ)*log 3)
    (pos : 0 < (k:ℝ)*log 2-(s:ℝ)*log 3)
    (close : (k:ℝ)*log 2-(s:ℝ)*log 3 < ε) : b+d ≤ s := by
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  have bs : (0:ℝ)<b := by exact_mod_cast hb
  have ds : (0:ℝ)<d := by exact_mod_cast hd
  have ss : (0:ℝ)<s := by exact_mod_cast hs
  have s1 : (1:ℝ)≤s := by exact_mod_cast hs
  have L : ((a:ℝ)*s)*log 2 < ((b:ℝ)*k)*log 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hl) ss,mul_pos bs pos]
  have R : ((d:ℝ)*k)*log 2 < ((c:ℝ)*s)*log 2 := by
    have hrpos : 0 ≤ (c:ℝ)*log 2-(d:ℝ)*log 3 := (mul_pos ds he).le.trans hr
    nlinarith only [mul_pos ds (sub_pos.mpr close),hr,mul_nonneg (sub_nonneg.mpr s1) hrpos]
  have lN : a*s < b*k := by exact_mod_cast (lt_of_mul_lt_mul_right L l2.le)
  have rN : d*k < c*s := by exact_mod_cast (lt_of_mul_lt_mul_right R l2.le)
  exact sep_bound det lN rN

private theorem power_gap {k s q : ℕ} (length : k = s+q) (hs : 0 < s)
    (gap : 3^s < 2^k) (small : 2^k-3^s < 2^q) :
    0 < (k:ℝ)*log 2-(s:ℝ)*log 3 ∧
    (k:ℝ)*log 2-(s:ℝ)*log 3 < 1/((2:ℝ)^s-1) := by
  have ga : (3:ℝ)^s < (2:ℝ)^k := by exact_mod_cast gap
  have sm : (2:ℝ)^k-(3:ℝ)^s < (2:ℝ)^q := by
    have h := (Nat.cast_lt (α := ℝ)).mpr small
    simpa only [Nat.cast_sub gap.le,Nat.cast_pow,Nat.cast_ofNat] using h
  have lk : (2:ℝ)^k = (2:ℝ)^s*(2:ℝ)^q := by rw [length,pow_add]
  have s1 : 1 < (2:ℝ)^s := one_lt_pow₀ (by norm_num) hs.ne'
  have h3 : (0:ℝ) < (3:ℝ)^s := by positivity
  have h2 : (0:ℝ) < (2:ℝ)^k := by positivity
  have logR : log ((2:ℝ)^k/3^s) = (k:ℝ)*log 2-(s:ℝ)*log 3 := by
    rw [Real.log_div h2.ne' h3.ne',Real.log_pow,Real.log_pow]
  rw [←logR]
  refine ⟨Real.log_pos ((one_lt_div h3).mpr ga),lt_of_le_of_lt (Real.log_le_sub_one_of_pos (div_pos h2 h3)) ?_⟩
  rw [lt_div_iff₀ (sub_pos.mpr s1),sub_mul,one_mul,sub_lt_iff_lt_add,div_mul_eq_mul_div,div_lt_iff₀ h3]
  nlinarith only [mul_pos (sub_pos.mpr sm) (show 0 < (2:ℝ)^s by positivity),lk]

private theorem log_lower_endpoint (a b : ℕ)
    (test : (a:ℚ)*(lowerTwo+err) < (b:ℚ)*lowerThree) :
    (a:ℝ)*log 2 < (b:ℝ)*log 3 := by
  have h : (a:ℝ)*((lowerTwo+err:ℚ):ℝ) < (b:ℝ)*(lowerThree:ℝ) := by exact_mod_cast test
  exact (mul_le_mul_of_nonneg_left log_two.2.le (Nat.cast_nonneg a)).trans_lt
    (h.trans_le (mul_le_mul_of_nonneg_left log_three.1.le (Nat.cast_nonneg b)))

private theorem log_upper_endpoint (c d t : ℕ)
    (test : (d:ℚ)*(1/(2^t-1)) ≤ (c:ℚ)*lowerTwo-(d:ℚ)*(lowerThree+err)) :
    (d:ℝ)*(1/(2^t-1)) ≤ (c:ℝ)*log 2-(d:ℝ)*log 3 := by
  have h : (d:ℝ)*(1/(2^t-1)) ≤ (c:ℝ)*(lowerTwo:ℝ)-(d:ℝ)*((lowerThree+err:ℚ):ℝ) := by exact_mod_cast test
  exact h.trans (sub_le_sub (mul_le_mul_of_nonneg_left log_two.1.le (Nat.cast_nonneg c))
    (mul_le_mul_of_nonneg_left log_three.2.le (Nat.cast_nonneg d)))

private theorem apply_threshold {a b c d t k s : ℕ} (ht : 0 < t) (hst : t ≤ s)
    (hb : 0 < b) (hd : 0 < d) (det : c*b=a*d+1)
    (lower : (a:ℚ)*(lowerTwo+err) < (b:ℚ)*lowerThree)
    (upper : (d:ℚ)*(1/(2^t-1)) ≤ (c:ℚ)*lowerTwo-(d:ℚ)*(lowerThree+err))
    (gap : 0 < (k:ℝ)*log 2-(s:ℝ)*log 3)
    (tight : (k:ℝ)*log 2-(s:ℝ)*log 3 < 1/(2^s-1)) : b+d ≤ s := by
  have pos : 0 < (2:ℝ)^t-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) ht.ne')
  have mono : (2:ℝ)^t ≤ (2:ℝ)^s := pow_le_pow_right₀ (by norm_num) hst
  have bound : 1/((2:ℝ)^s-1) ≤ 1/((2:ℝ)^t-1) := one_div_le_one_div_of_le pos (by linarith)
  exact neighbor_bound hb hd (ht.trans_le hst) det (log_lower_endpoint a b lower)
    (one_div_pos.mpr pos) (log_upper_endpoint c d t upper) gap (tight.trans_le bound)

private theorem long_single_run {k s q : ℕ} (length : k=s+q) (hs : 94 ≤ s)
    (gap : 3^s < 2^k) (small : 2^k-3^s < 2^q) :
    157415167403180186412518096334952709 ≤ s := by
  obtain ⟨pos,tight⟩ := power_gap length (by omega) gap small
  have first := apply_threshold (a := 1193652440098) (b := 753110839881)
    (c := 8573543875303) (d := 5409303924479) (by decide : 0 < 94) hs
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) pos tight
  have second := apply_threshold (a := 181796994337792815792410118554318291)
    (b := 114701132837575264289752140366548320) (c := 67700143040991081441819097014976560)
    (d := 42714034565604922122765955968404389) (by decide : 0 < 256) (by omega : 256 ≤ s)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) pos tight
  exact second

private def below (S : Finset ℕ) (i : ℕ) := (S.filter fun t => i<t).card
private def corr (S : Finset ℕ) : ℕ := ∑ i ∈ S,2^i*3^(below S i)
private def evenSum (k : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ range k \ S,2^i*3^(below S i)

private theorem above_none {k : ℕ} {S : Finset ℕ} (sub : S ⊆ range k) : below S k = 0 := by
  have eqn : S.filter (fun t => k<t) = ∅ := by
    ext t
    simp only [mem_filter,notMem_empty,iff_false,not_and]
    intro mem
    have := mem_range.mp (sub mem)
    omega
  simp [below,eqn]

private theorem below_insert {i k : ℕ} {S : Finset ℕ} (ik : i < k) (h : k ∉ S) :
    below (insert k S) i = below S i+1 := by
  simp [below,filter_insert,ik,h]

private theorem corr_last {k : ℕ} {S : Finset ℕ} (sub : S ⊆ range k) :
    corr (insert k S) = 3*corr S+2^k := by
  have hk : k ∉ S := fun h => (lt_irrefl k) (mem_range.mp (sub h))
  have lst : below (insert k S) k = 0 := by simpa [below,filter_insert] using above_none sub
  unfold corr
  rw [sum_insert hk,lst,pow_zero,mul_one,mul_sum,add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [below_insert (mem_range.mp (sub hi)) hk,pow_succ]
  ring

private theorem even_last {k : ℕ} {S : Finset ℕ} (sub : S ⊆ range k) :
    evenSum (k+1) (insert k S) = 3*evenSum k S := by
  have hk : k ∉ S := fun h => (lt_irrefl k) (mem_range.mp (sub h))
  have sets : range (k+1) \ insert k S = range k \ S := by
    ext i
    simp only [mem_sdiff,mem_range,mem_insert]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
      omega
  unfold evenSum
  rw [sets,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [below_insert (mem_range.mp (mem_sdiff.mp hi).1) hk,pow_succ]
  ring

private theorem even_extend {k : ℕ} {S : Finset ℕ} (sub : S ⊆ range k) :
    evenSum (k+1) S = 2^k+evenSum k S := by
  have hk : k ∉ S := fun h => (lt_irrefl k) (mem_range.mp (sub h))
  have sets : range (k+1) \ S = insert k (range k \ S) := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_range]
    constructor
    · rintro ⟨h,notin⟩
      by_cases e : i=k
      · exact Or.inl e
      · exact Or.inr ⟨by omega,notin⟩
    · rintro (rfl | ⟨h,notin⟩)
      · exact ⟨by omega,hk⟩
      · exact ⟨by omega,notin⟩
  unfold evenSum
  rw [sets,sum_insert (by simp),above_none sub,pow_zero,mul_one]

private theorem balance (k : ℕ) (S : Finset ℕ) (sub : S ⊆ range k) :
    2^k + corr S = 3^S.card + evenSum k S := by
  induction k generalizing S with
  | zero =>
    have : S = ∅ := by simpa using sub
    simp [this,corr,evenSum]
  | succ k ih =>
    by_cases mem : k ∈ S
    · let R := S.erase k
      have rsub : R ⊆ range k := by
        intro i hi
        have h := mem_erase.mp hi
        have h' := mem_range.mp (sub h.2)
        exact mem_range.mpr (by omega)
      have hk : k ∉ R := notMem_erase k S
      have hS : S = insert k R := (insert_erase mem).symm
      rw [hS,corr_last rsub,even_last rsub,card_insert_of_notMem hk,pow_succ,pow_succ]
      linarith [ih R rsub]
    · have rsub : S ⊆ range k := by
        intro i hi
        have h := mem_range.mp (sub hi)
        have ne : i≠k := fun e => mem (e ▸ hi)
        exact mem_range.mpr (by omega)
      rw [even_extend rsub,pow_succ]
      linarith [ih S rsub]

private theorem interval_succ (a q : ℕ) :
    Ico a (a+(q+1)) = insert (a+q) (Ico a (a+q)) := by
  ext i
  simp only [mem_Ico,mem_insert]
  omega

private theorem interval_sub (a q : ℕ) : Ico a (a+q) ⊆ range (a+q) :=
  fun _ hi => mem_range.mpr (mem_Ico.mp hi).2

private theorem corr_block (a s : ℕ) :
    corr (Ico a (a+s)) + 2^(a+s) = 2^a * 3^s := by
  induction s with
  | zero => simp [corr]
  | succ s ih =>
    rw [interval_succ,corr_last (interval_sub a s),← Nat.add_assoc,pow_succ,pow_succ]
    linarith only [ih]

private theorem geometric_block (a q : ℕ) :
    (∑ i ∈ Ico a (a+q), (2:ℕ)^i) + 2^a = 2^(a+q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [interval_succ,sum_insert (by simp),← Nat.add_assoc,pow_succ]
    linarith only [ih]

private theorem even_block {a q k : ℕ} {S : Finset ℕ}
    (block : range k \ S = Ico a (a+q)) :
    evenSum k S = 2^a*(2^q-1)*3^(S.filter fun j => a+q≤j).card := by
  have apart (j : ℕ) (hj : j ∈ S) : j<a ∨ a+q≤j := by
    by_contra! e
    have h : j ∈ Ico a (a+q) := mem_Ico.mpr ⟨e.1,e.2⟩
    rw [←block] at h
    exact (mem_sdiff.mp h).2 hj
  have count {i : ℕ} (hi : i ∈ Ico a (a+q)) : below S i = (S.filter fun j => a+q≤j).card := by
    unfold below
    congr 1
    ext j
    simp only [mem_filter]
    have h := mem_Ico.mp hi
    constructor
    · rintro ⟨hj,greater⟩
      exact ⟨hj,(apart j hj).resolve_left (by omega)⟩
    · rintro ⟨hj,large⟩
      exact ⟨hj,by omega⟩
  have g := geometric_block a q
  rw [pow_add] at g
  have pos : 0 < (2:ℕ)^q := by positivity
  have diff : (∑ i ∈ Ico a (a+q), (2:ℕ)^i) = 2^a*(2^q-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  unfold evenSum
  rw [block,←diff,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [count hi]

private def oneRun (k : ℕ) (S : Finset ℕ) : Prop :=
  (∃ a : ℕ, S = Ico a (a+S.card)) ∨
  (∃ a : ℕ, range k \ S = Ico a (a+(k-S.card)))

private theorem word_length {k : ℕ} {S : Finset ℕ} (sub : S ⊆ range k) :
    k=S.card+(k-S.card) := by
  have h := card_le_card sub
  rw [card_range] at h
  omega

private theorem fixed_balances {k n : ℕ} {S : Finset ℕ} (sub : S ⊆ range k)
    (gap : 3^S.card < 2^k) (fixed : 2^k*n=3^S.card*n+corr S) :
    corr S=(2^k-3^S.card)*n ∧ evenSum k S=(2^k-3^S.card)*(n+1) := by
  have h : 2^k = 3^S.card+(2^k-3^S.card) := by omega
  have b := balance k S sub
  constructor
  · nlinarith only [fixed,congrArg (fun x : ℕ => x*n) h]
  · nlinarith only [b,fixed,h,congrArg (fun x : ℕ => x*n) h]

private theorem gap_coprime {s k : ℕ} (hs : 0 < s) (hk : 0 < k) (gap : 3^s ≤ 2^k) :
    (2^k-3^s).Coprime 2 ∧ (2^k-3^s).Coprime 3 := by
  have cp : (3^s).Coprime (2^k) := ((show Nat.Coprime 3 2 by decide).pow_left s).pow_right k
  exact ⟨(Nat.coprime_pow_right_iff hk (2^k-3^s) 2).mp ((Nat.coprime_self_sub_left gap).mpr cp),
    (Nat.coprime_pow_right_iff hs (2^k-3^s) 3).mp ((Nat.coprime_sub_self_left gap).mpr cp.symm)⟩

private theorem single_residue {k n : ℕ} {S : Finset ℕ} (sub : S ⊆ range k)
    (hs : 0 < S.card) (gap : 3^S.card < 2^k)
    (fixed : 2^k*n=3^S.card*n+corr S) (run : oneRun k S) :
    2^k-3^S.card ∣ 2^(k-S.card)-1 := by
  let s := S.card
  let q := k-s
  let D := 2^k-3^s
  have len : k=s+q := word_length sub
  have hk : 0 < k := by omega
  have hpow : (2:ℕ)^s ≤ 3^s := Nat.pow_le_pow_left (by decide) s
  have ⟨d2,d3⟩ := gap_coprime hs hk gap.le
  obtain ⟨hc,he⟩ := fixed_balances sub gap fixed
  change corr S=D*n at hc
  change evenSum k S=D*(n+1) at he
  change D ∣ 2^q-1
  rcases run with ⟨a,ha⟩ | ⟨a,ha⟩
  · change S = Ico a (a+s) at ha
    have h := corr_block a s
    rw [← ha,pow_add] at h
    have hprod : corr S=2^a*(3^s-2^s) := by rw [Nat.mul_sub]; omega
    have first : D ∣ 2^a*(3^s-2^s) := ⟨n,hprod.symm.trans hc⟩
    have divdiff : D ∣ 3^s-2^s := (d2.pow_right a).dvd_of_dvd_mul_left first
    have both : D ∣ 2^s*(2^q-1) := by
      have eqn : 2^s*(2^q-1) = (3^s-2^s)+D := by
        have e : 2^k=2^s*2^q := by rw [len,pow_add]
        rw [Nat.mul_sub,Nat.mul_one,← e]
        change 2^k-2^s = 3^s-2^s+(2^k-3^s)
        have g : 3^s < 2^k := gap
        omega
      rw [eqn]
      exact dvd_add divdiff dvd_rfl
    exact (d2.pow_right s).dvd_of_dvd_mul_left both
  · change range k \ S = Ico a (a+q) at ha
    have block := even_block ha
    have e : D ∣ 2^a*(2^q-1)*3^(S.filter fun j => a+q≤j).card := ⟨n+1,block.symm.trans he⟩
    have h := (d3.pow_right (S.filter fun j => a+q≤j).card).dvd_of_dvd_mul_right e
    exact (d2.pow_right a).dvd_of_dvd_mul_left h

private def boundaryWeight (S : Finset ℕ) (i : ℕ) : ℕ :=
  2^i*3^(S.filter fun j => i≤j).card

private theorem endpoint_identity (k : ℕ) (S : Finset ℕ) :
    let U := range k \ S
    let V := U.image Nat.succ
    evenSum k S + (∑ i ∈ U \ V,boundaryWeight S i) = ∑ i ∈ V \ U,boundaryWeight S i := by
  let U := range k \ S
  let V := U.image Nat.succ
  change evenSum k S + (∑ i ∈ U \ V,boundaryWeight S i) = ∑ i ∈ V \ U,boundaryWeight S i
  have hw {i : ℕ} (h : i ∈ U) : boundaryWeight S i=2^i*3^(below S i) := by
    have ni := (mem_sdiff.mp h).2
    have e : S.filter (fun j => i≤j)=S.filter (fun j => i<j) := by
      ext j
      simp only [mem_filter]
      by_cases ij : i=j
      · subst j; simp [ni]
      · exact and_congr_right fun _ => by omega
    simp only [boundaryWeight,below,e]
  have successor (i : ℕ) : boundaryWeight S (i+1) = 2*(2^i*3^(below S i)) := by
    have e : S.filter (fun j => i+1≤j)=S.filter (fun j => i<j) := by
      ext j; simp only [mem_filter]; exact and_congr_right fun _ => by omega
    simp only [boundaryWeight,below,e,pow_succ]; ring
  have hU : (∑ i ∈ U,boundaryWeight S i) = evenSum k S := by
    exact sum_congr rfl fun i hi => hw hi
  have hV : (∑ i ∈ V,boundaryWeight S i) = 2*evenSum k S := by
    unfold V
    rw [sum_image (fun _ _ _ _ e => Nat.succ.inj e)]
    unfold evenSum
    rw [mul_sum]
    exact sum_congr rfl fun i _ => successor i
  let I := U∩V
  have lu : U \ I = U \ V := by ext i; simp [I]
  have lv : V \ I = V \ U := by ext i; simp [I]
  have l := sum_sdiff (show I ⊆ U from inter_subset_left) (f := boundaryWeight S)
  have r := sum_sdiff (show I ⊆ V from inter_subset_right) (f := boundaryWeight S)
  rw [lu,hU] at l
  rw [lv,hV] at r
  omega

private def boundaryMass (k : ℕ) (S : Finset ℕ) : ℕ :=
  let U := range k \ S
  let V := U.image Nat.succ
  (∑ i ∈ V \ U,boundaryWeight S i) - (∑ i ∈ U \ V,boundaryWeight S i)

private theorem mass_eq (k : ℕ) (S : Finset ℕ) : boundaryMass k S = evenSum k S := by
  unfold boundaryMass
  have h := endpoint_identity k S
  dsimp only at h ⊢
  omega

private theorem has_large_fixed_iff {k : ℕ} {S : Finset ℕ} (sub : S ⊆ range k)
    (gap : 3^S.card < 2^k) :
    (∃ n : ℕ, 2048 < n ∧ 2^k*n=3^S.card*n+corr S) ↔
      2^k-3^S.card ∣ boundaryMass k S ∧ 2049*(2^k-3^S.card) < boundaryMass k S := by
  rw [mass_eq]
  let D := 2^k-3^S.card
  have hd : 0 < D := Nat.sub_pos_of_lt gap
  have add : 2^k=3^S.card+D := by dsimp [D]; omega
  constructor
  · rintro ⟨n,large,fixed⟩
    have h := (fixed_balances sub gap fixed).2
    change evenSum k S=D*(n+1) at h
    rw [h]
    change D ∣ D*(n+1) ∧ 2049*D < D*(n+1)
    exact ⟨dvd_mul_right _ _,by simpa only [Nat.mul_comm 2049 D] using Nat.mul_lt_mul_of_pos_left (by omega : 2049 < n+1) hd⟩
  · rintro ⟨⟨m,he⟩,large⟩
    change evenSum k S=D*m at he
    change 2049*D < evenSum k S at large
    rw [he,Nat.mul_comm 2049 D] at large
    have hm : 2049 < m := Nat.lt_of_mul_lt_mul_left large
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    refine ⟨n,by omega,?_⟩
    have b := balance k S sub
    nlinarith only [he,b,add,congrArg (fun x : ℕ => x*n) add]

/-- A gap dividing the Mersenne number of the even count forces an enormous odd count. -/
def H1 : Prop := ∀ k s q : ℕ, k=s+q → 94 ≤ s → 3^s < 2^k →
    2^k-3^s ∣ 2^q-1 → 157415167403180186412518096334952709 ≤ s

/-- Remaining cyclic words. Their even-run endpoints must fail the size or divisibility test. -/
def H2 : Prop := ∀ (k : ℕ) (S : Finset ℕ), S ⊆ range k → 94 ≤ S.card →
    3^S.card < 2^k → 2^k*2048^S.card ≤ 6145^S.card →
    let D := 2^k-3^S.card
    let q := k-S.card
    let U := range k \ S
    let V := U.image Nat.succ
    let w := fun i : ℕ => 2^i*3^(S.filter fun j => i≤j).card
    let total := (∑ i ∈ V \ U,w i) - (∑ i ∈ U \ V,w i)
    (157415167403180186412518096334952709 ≤ S.card ∨
      ((¬ ∃ a : ℕ, S = Ico a (a+S.card)) ∧ (¬ ∃ a : ℕ, U = Ico a (a+q)) ∧ ¬ D ∣ 2^q-1)) →
    total ≤ 2049*D ∨ ¬ D ∣ total

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2.H2 := by
  intro short obstruction k n S large sub hs gap slope fixed
  change 2^k*n=3^S.card*n+corr S at fixed
  have len := word_length sub
  have eligible : 157415167403180186412518096334952709 ≤ S.card ∨
      ((¬ ∃ a : ℕ, S=Ico a (a+S.card)) ∧
       (¬ ∃ a : ℕ, range k \ S=Ico a (a+(k-S.card))) ∧ ¬ (2^k-3^S.card) ∣ 2^(k-S.card)-1) := by
    by_cases residue : (2^k-3^S.card) ∣ 2^(k-S.card)-1
    · exact Or.inl (short k S.card (k-S.card) len hs gap residue)
    · have noRun : ¬oneRun k S := fun hr => residue (single_residue sub (by omega) gap fixed hr)
      exact Or.inr ⟨fun h => noRun (Or.inl h),fun h => noRun (Or.inr h),residue⟩
  have bad := obstruction k S sub hs gap slope eligible
  have good := (has_large_fixed_iff sub gap).mp ⟨n,large,fixed⟩
  change boundaryMass k S ≤ 2049*(2^k-3^S.card) ∨ ¬ (2^k-3^S.card) ∣ boundaryMass k S at bad
  exact bad.elim (not_le.mpr good.2) (fun h => h good.1)

theorem H1_holds : H1 := by
  intro k s q len hs gap hit
  have qp : 0 < q := by
    by_contra! h
    have q0 : q=0 := by omega
    have ks : k=s := by omega
    rw [ks] at gap
    exact (not_lt_of_ge (Nat.pow_le_pow_left (by decide : 2≤3) s)) gap
  have mp : 0 < 2^q-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) qp.ne')
  have le := Nat.le_of_dvd mp hit
  exact long_single_run len hs gap (by omega)

theorem equivalent : OMA.R_Erdos1135_erdos_1135_R2.H2 ↔ H2 := by
  constructor
  · intro parent k S sub hs gap slope
    dsimp only
    intro _
    change boundaryMass k S ≤ 2049*(2^k-3^S.card) ∨ ¬ (2^k-3^S.card) ∣ boundaryMass k S
    by_cases low : boundaryMass k S ≤ 2049*(2^k-3^S.card)
    · exact Or.inl low
    · right
      intro hit
      obtain ⟨n,large,fixed⟩ := (has_large_fixed_iff sub gap).mpr ⟨hit,lt_of_not_ge low⟩
      exact parent k n S large sub hs gap slope fixed
  · exact main H1_holds

end OMA.R_Erdos1135_erdos_1135_R2_H2_R4
