import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Sqrt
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
theorem digitProd_suffix_bound (n s : ℕ) : digitProd n ≤ digitProd (n/10^s)*9^s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : digitProd n ≤ digitProd (n/10)*9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [digitProd]
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn), List.prod_cons, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ _ := h.trans (Nat.mul_le_mul_right 9 (ih (n/10)))
      _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ' 10, pow_succ 9, Nat.mul_assoc]
def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w+1, n => n%10 * lowProduct w (n/10)
theorem split_low_full (w n : ℕ) (long : 0<w → 10^(w-1)≤n) :
    digitProd n=lowProduct w n*digitProd (n/10^w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have hn : 10^w≤n := by simpa using long (by omega)
    have pos : 0<n := (by positivity : 0<(10:ℕ)^w).trans_le hn
    have step : digitProd n=n%10*digitProd (n/10) := by
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) pos,List.prod_cons]
    have tail : 0<w → 10^(w-1)≤n/10 := by
      intro wp
      obtain ⟨u,rfl⟩ : ∃ u,w=u+1 := ⟨w-1,by omega⟩
      rw [pow_succ] at hn
      simpa using (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr hn
    rw [step,lowProduct,ih _ tail,Nat.div_div_eq_div_mul,pow_succ' 10 w,mul_assoc]
/-- A prefix of the input puts the corresponding quotient prefix in at most
two consecutive integers, uniformly in the length of the unseen suffix. -/
theorem quotient_prefix_choice {n p q j h : ℕ} (band : 10^j≤q)
    (lo : p*10^j*10^h≤n) (hi : n<(p+1)*10^j*10^h) :
    (n/q)/10^h=p*10^j/q ∨ (n/q)/10^h=((p+1)*10^j-1)/q := by
  have pos : 0<q := (by positivity : 0<(10:ℕ)^j).trans_le band
  have hp : 0<(10:ℕ)^h := by positivity
  have low := (Nat.le_div_iff_mul_le hp).mpr lo
  have high := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have commute : n/q/10^h=n/10^h/q := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm q _]
  rw [commute]
  have l := Nat.div_le_div_right (c:=q) low
  have u := Nat.div_le_div_right (c:=q) (show n/10^h≤(p+1)*10^j-1 by omega)
  have step : ((p+1)*10^j-1)/q<p*10^j/q+2 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have base := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (p*10^j/q))
    rw [Nat.succ_mul] at base
    rw [Nat.succ_mul,show p*10^j/q+2=(p*10^j/q+1)+1 by omega,Nat.succ_mul,Nat.succ_mul]
    omega
  omega
/-- The uniform upper bound summed in both record certificates. -/
theorem ordinary_node_bound {n p q j h w : ℕ} (band : 10^j≤q) (room : w≤h)
    (long : 0<w → 10^(w-1)≤n/q)
    (lo : p*10^j*10^h≤n) (hi : n<(p+1)*10^j*10^h) :
    digitProd (n/q) ≤ max (digitProd (p*10^j/q)) (digitProd (((p+1)*10^j-1)/q)) *
      9^(h-w)*lowProduct w (n/q) := by
  have choice := quotient_prefix_choice band lo hi
  have cap : digitProd (n/q/10^h) ≤
      max (digitProd (p*10^j/q)) (digitProd (((p+1)*10^j-1)/q)) := by
    rcases choice with eq|eq
    · rw [eq]; exact le_max_left _ _
    · rw [eq]; exact le_max_right _ _
  have middle := digitProd_suffix_bound (n/q/10^w) (h-w)
  rw [Nat.div_div_eq_div_mul (n/q) (10^w) (10^(h-w)),← pow_add,Nat.add_sub_of_le room] at middle
  rw [split_low_full w (n/q) long, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (middle.trans (Nat.mul_le_mul_right _ cap))
def nodeHead (p j q : ℕ) : ℕ :=
  max (digitProd (p*10^j/q)) (digitProd (((p+1)*10^j-1)/q))
end RecordDigitBound
namespace RecordDigitBound

open Finset

-- This extends the already checked decimal lemmas by IbnouT.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf37473f34201dcc74dbaceb12d7da726350533a/proofs/oeis-a093811.R1.H3.R1.H4.R1.H1.lean

theorem lowProduct_mod_pow (w n : ℕ) :
    lowProduct w (n % 10^w) = lowProduct w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [pow_succ' 10 w, lowProduct, Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ih]

def suffixCapW (w x u : ℕ) : ℕ :=
  ((range (10^w)).filter fun y => (u*y)%(10^w) = x).sup (lowProduct w)

theorem suffix_cap_of_dvd_w {d n w : ℕ} (hd : d∣n) :
    lowProduct w (n/d) ≤ suffixCapW w (n % 10^w) (d % 10^w) := by
  let y := (n/d) % 10^w
  have hM : 0 < (10:ℕ)^w := by positivity
  have hm : ((d % 10^w)*y) % 10^w = n % 10^w := by
    dsimp [y]
    rw [← Nat.mul_mod, d.mul_div_cancel' hd]
  have hy : y ∈ (range (10^w)).filter
      (fun u => ((d % 10^w)*u) % 10^w = n % 10^w) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM), hm⟩
  exact (lowProduct_mod_pow w (n/d)).symm.le.trans
    (le_sup (f := lowProduct w) hy)

def headWeightW (p J d : ℕ) : ℕ :=
  let j := Nat.log 10 d
  nodeHead p j d * 9^(J-1-j)

def rawWeightW (w p J x d : ℕ) : ℕ :=
  headWeightW p J d * suffixCapW w x (d % 10^w)

def rawScoreW (w p J x : ℕ) : ℕ :=
  ∑ d ∈ Ico 1 (10^J), rawWeightW w p J x d

theorem raw_weight_bound_w {n K t J w p d : ℕ} (ts : 1≤t)
    (room : t+(J-1)+w≤K) (lower : 10^(K-1)≤n)
    (head : n/10^(K-t)=p) (dvd : d∣n) (dpos : 0<d) (small : d<10^J) :
    digitProd (n/d) ≤ rawWeightW w p J (n%10^w) d * 9^(K-(t+(J-1)+w)) := by
  let j := Nat.log 10 d
  have band : 10^j≤d := Nat.pow_log_le_self _ dpos.ne'
  have upper : d<10^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have jlt : j<J :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (band.trans_lt small)
  let h := K-t-j
  have hsplit : K-t=j+h := by dsimp [h]; omega
  have lo : p*10^j*10^h≤n := by
    rw [mul_assoc, ←pow_add, ←hsplit, ←head]
    exact Nat.div_mul_le_self _ _
  have hi : n<(p+1)*10^j*10^h := by
    rw [mul_assoc, ←pow_add, ←hsplit, ←head]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^(K-t))).mp
      (Nat.lt_succ_self _)
  have long : 0<w → 10^(w-1)≤n/d := by
    intro wp
    apply (Nat.le_div_iff_mul_le dpos).mpr
    calc
      10^(w-1)*d ≤ 10^(w-1)*10^(j+1) := Nat.mul_le_mul_left _ upper.le
      _ = 10^((w-1)+(j+1)) := (pow_add ..).symm
      _ ≤ 10^(K-1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := lower
  have middle := ordinary_node_bound (w:=w) band (by dsimp [h]; omega) long lo hi
  change digitProd (n/d) ≤ nodeHead p j d * 9^(h-w) * lowProduct w (n/d) at middle
  have ep : h-w=(J-1-j)+(K-(t+(J-1)+w)) := by dsimp [h]; omega
  calc
    _ ≤ nodeHead p j d * 9^(h-w) * suffixCapW w (n%10^w) (d%10^w) :=
      middle.trans (Nat.mul_le_mul_left _ (suffix_cap_of_dvd_w dvd))
    _ = _ := by
      rw [ep, pow_add]
      unfold rawWeightW headWeightW
      change _ = nodeHead p j d * _ * _ * _
      ring

theorem raw_sum_bound_w {n K t J w p : ℕ} (ts : 1≤t)
    (room : t+(J-1)+w≤K) (lower : 10^(K-1)≤n)
    (head : n/10^(K-t)=p) :
    (∑ d ∈ n.divisors with d<10^J, digitProd (n/d)) ≤
      rawScoreW w p J (n%10^w) * 9^(K-(t+(J-1)+w)) := by
  let B := n.divisors.filter (fun d => d<10^J)
  let W := rawWeightW w p J (n%10^w)
  let m := K-(t+(J-1)+w)
  have np : 0<n := (by positivity : 0<(10:ℕ)^(K-1)).trans_le lower
  have sub : B ⊆ Ico 1 (10^J) := by
    intro d hd
    rcases mem_filter.mp hd with ⟨dm, ds⟩
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp dm).1 np, ds⟩
  change (∑ d ∈ B, digitProd (n/d)) ≤ rawScoreW w p J (n%10^w) * 9^m
  calc
    _ ≤ ∑ d ∈ B, W d * 9^m := by
      apply sum_le_sum
      intro d hd
      rcases mem_filter.mp hd with ⟨dm, ds⟩
      exact raw_weight_bound_w ts room lower head (Nat.mem_divisors.mp dm).1
        (mem_Ico.mp (sub hd)).1 ds
    _ = (∑ d ∈ B, W d) * 9^m := (sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (sum_le_sum_of_subset sub)

theorem digitProd_bound_lt_ten_pow {q k : ℕ} (hq : q<10^k) :
    digitProd q≤9^k := by
  simpa [Nat.div_eq_of_lt hq, digitProd] using (digitProd_suffix_bound q k)

theorem divisor_tail_tau {n K J tau : ℕ} (up : n<10^K)
    (jle : J≤K) (count : n.divisors.card≤tau) :
    (∑ d ∈ n.divisors with 10^J≤d, digitProd (n/d)) ≤ tau*9^(K-J) := by
  let B := n.divisors.filter (fun d => 10^J≤d)
  have hcard : B.card≤tau := (Finset.card_filter_le _ _).trans count
  change (∑ d ∈ B, digitProd (n/d)) ≤ tau*9^(K-J)
  calc
    _ ≤ ∑ d ∈ B, 9^(K-J) := by
      apply sum_le_sum
      intro d hd
      obtain hj := (mem_filter.mp hd).2
      have hdpos : 0<d := (by positivity : 0<(10:ℕ)^J).trans_le hj
      apply digitProd_bound_lt_ten_pow
      apply (Nat.div_lt_iff_lt_mul hdpos).mpr
      calc
        n < 10^K := up
        _ = 10^(K-J)*10^J := by rw [←pow_add, Nat.sub_add_cancel jle]
        _ ≤ 10^(K-J)*d := Nat.mul_le_mul_left _ hj
    _ = B.card*9^(K-J) := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

-- Converts an independently verified upper histogram into the exact scaled score.
theorem residue_histogram_upper (D : Finset ℕ) (M Q S : ℕ) (Mpos : 0<M)
    (a z U : ℕ → ℕ)
    (upper : ∀ r ∈ range M, Q*(∑ d ∈ D with d%M=r, a d) ≤ U r*S) :
    Q*(∑ d ∈ D, a d*z (d%M)) ≤ S*(∑ r ∈ range M, U r*z r) := by
  have maps : ∀ d∈D, d%M∈range M := fun d _ => mem_range.mpr (Nat.mod_lt _ Mpos)
  calc
    _ = ∑ r ∈ range M, ∑ d ∈ D with d%M=r, Q*(a d*z (d%M)) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ r ∈ range M, S*(U r*z r) := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        _ = ∑ d ∈ D with d%M=r, (Q*a d)*z r := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [(Finset.mem_filter.mp hd).2]
          ring
        _ = (Q*(∑ d ∈ D with d%M=r, a d))*z r := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (U r*S)*z r := Nat.mul_le_mul_right _ (upper r hr)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm

-- The suffix scale 9^w cancels analytically; no real logarithms or conversions.
theorem checked_grid_strict_gate {F score tail b n Q A K S w : ℕ}
    (ws : w≤S) (sk : S≤K)
    (parts : F≤score*9^(K-S)+tail)
    (scale : Q*score≤A*9^(S-w))
    (cert : A*9^K+(Q*9^w)*tail < (Q*9^w)*b)
    (lower : b≤n) : F<n := by
  have hd : (Q*9^w)*(score*9^(K-S))≤A*9^K := by
    calc
      _ = (Q*score)*9^(w+(K-S)) := by rw [pow_add]; ring
      _ ≤ (A*9^(S-w))*9^(w+(K-S)) := Nat.mul_le_mul_right _ scale
      _ = _ := by
        rw [mul_assoc, ←pow_add, show (S-w)+(w+(K-S))=K by omega]
  have z : (Q*9^w)*F < (Q*9^w)*b := by
    calc
      _ ≤ (Q*9^w)*(score*9^(K-S)+tail) := Nat.mul_le_mul_left _ parts
      _ ≤ A*9^K+(Q*9^w)*tail := by rw [mul_add]; exact Nat.add_le_add_right hd _
      _ < _ := cert
  exact (Nat.lt_of_mul_lt_mul_left z).trans_le lower

theorem h1_from_checked_grid {n K t J w p tau Q A : ℕ}
    (ts : 1≤t) (room : t+(J-1)+w≤K)
    (lower : 10^(K-1)≤n) (upper : n<10^K)
    (head : n/10^(K-t)=p) (count : n.divisors.card≤tau)
    (scale : Q*rawScoreW w p J (n%10^w)≤A*9^((t+(J-1)+w)-w))
    (cert : A*9^K+(Q*9^w)*(tau*9^(K-J)) <
      (Q*9^w)*(p*10^(K-t))) :
    (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have hs := raw_sum_bound_w (w:=w) ts room lower head
  have ht := divisor_tail_tau upper (by omega : J≤K) count
  have split :
      (∑ d ∈ n.divisors with d<10^J, digitProd (n/d)) +
        (∑ d ∈ n.divisors with 10^J≤d, digitProd (n/d)) =
      ∑ d ∈ n.divisors, digitProd (n/d) := by
    simpa only [not_lt] using
      (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d<10^J)
        (fun d => digitProd (n/d)))
  have hb : p*10^(K-t)≤n := by
    rw [← head]
    exact Nat.div_mul_le_self _ _
  rw [← split]
  exact checked_grid_strict_gate (by omega : w≤t+(J-1)+w) room
    (add_le_add hs ht) scale cert hb

end RecordDigitBound
namespace RecordDigitBound

open Finset

def residuesBelow (M u n : ℕ) : ℕ :=
  n/M + if u<n%M then 1 else 0

theorem residue_index_lt {M u n k : ℕ} (hm : 0<M) (hu : u<M) :
    u+M*k<n ↔ k<residuesBelow M u n := by
  have repr : M*(n/M)+n%M=n := Nat.div_add_mod n M
  have rem : n%M<M := Nat.mod_lt n hm
  have index_cases : u+M*k<n ↔ k<n/M ∨ k=n/M ∧ u<n%M := by
    constructor
    · intro hn
      by_cases h : k<n/M
      · exact Or.inl h
      · have hle : k≤n/M := by
          by_contra hno
          have hh := Nat.mul_le_mul_left M (show n/M+1≤k by omega)
          rw [Nat.mul_add, Nat.mul_one] at hh
          omega
        have hEq : k=n/M := by omega
        right
        refine ⟨hEq, ?_⟩
        rw [hEq] at hn
        omega
    · rintro (hk | ⟨hEq,hrem⟩)
      · have hh := Nat.mul_le_mul_left M (show k+1≤n/M by omega)
        rw [Nat.mul_add, Nat.mul_one] at hh
        omega
      · rw [hEq]
        omega
  rw [index_cases]
  unfold residuesBelow
  by_cases hp : u<n%M
  · simp only [hp, if_pos, and_true]
    omega
  · simp only [hp, if_false, and_false, or_false, add_zero]

theorem residue_range_card {M u n : ℕ} (hm : 0<M) (hu : u<M) :
    ((range n).filter (fun d => d%M=u)).card = residuesBelow M u n := by
  calc
    _ = (range (residuesBelow M u n)).card := by
      apply Finset.card_bij' (fun d _ => d/M) (fun k _ => u+M*k)
      · intro d hd
        obtain ⟨dn,du⟩ := Finset.mem_filter.mp hd
        have hdrepr : u+M*(d/M)=d := by
          rw [← du, Nat.add_comm]
          exact Nat.div_add_mod d M
        exact Finset.mem_range.mpr ((residue_index_lt hm hu).mp (by
          rw [hdrepr]
          exact Finset.mem_range.mp dn))
      · intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · exact (residue_index_lt hm hu).mpr (Finset.mem_range.mp hk)
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      · intro d hd
        rw [← (Finset.mem_filter.mp hd).2, Nat.add_comm]
        exact Nat.div_add_mod d M
      · intro k _
        rw [Nat.add_mul_div_left u k hm, Nat.div_eq_of_lt hu, zero_add]
    _ = _ := Finset.card_range _

theorem residue_Ico_card {M u lo hi : ℕ} (hm : 0<M) (hu : u<M)
    (h : lo≤hi) :
    ((Ico lo hi).filter (fun d => d%M=u)).card =
      residuesBelow M u hi-residuesBelow M u lo := by
  let A := (range lo).filter (fun d => d%M=u)
  let B := (Ico lo hi).filter (fun d => d%M=u)
  have decomp : (range hi).filter (fun d => d%M=u)=A∪B := by
    ext d
    simp only [A, B, mem_filter, mem_range, mem_union, mem_Ico]
    omega
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro d ad bd
    have dl : d<lo := Finset.mem_range.mp (Finset.mem_filter.mp ad).1
    have ld : lo≤d := (Finset.mem_Ico.mp (Finset.mem_filter.mp bd).1).1
    omega
  have eq : residuesBelow M u hi=residuesBelow M u lo+B.card := by
    rw [← residue_range_card hm hu, decomp, Finset.card_union_of_disjoint disj]
    change ((range lo).filter (fun d => d%M=u)).card+B.card=_
    rw [residue_range_card hm hu]
  change B.card = residuesBelow M u hi - residuesBelow M u lo
  omega

theorem quotient_constant_on_Ico {N lo hi q d : ℕ} (hpos : 0<lo)
    (left : N/lo=q) (right : N/(hi-1)=q) (hd : d∈Ico lo hi) :
    N/d=q := by
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hd
  have hdpos : 0<d := hpos.trans_le hl
  have hh' : d≤hi-1 := by omega
  have up : N/d≤N/lo := Nat.div_le_div_left hl hpos
  have down : N/(hi-1)≤N/d := Nat.div_le_div_left hh' hdpos
  omega

theorem head_weight_constant_on_Ico {p J j lo hi a b d : ℕ}
    (loDec : 10^j≤lo) (hiDec : hi≤10^(j+1))
    (headL : p*10^j/lo=a) (headR : p*10^j/(hi-1)=a)
    (endL : ((p+1)*10^j-1)/lo=b) (endR : ((p+1)*10^j-1)/(hi-1)=b)
    (hd : d∈Ico lo hi) :
    headWeightW p J d = max (digitProd a) (digitProd b) * 9^(J-1-j) := by
  obtain ⟨dl, dh⟩ := Finset.mem_Ico.mp hd
  have hpos : 0<lo := (by positivity : 0<(10:ℕ)^j).trans_le loDec
  have hlog : Nat.log 10 d=j :=
    Nat.log_eq_of_pow_le_of_lt_pow (loDec.trans dl) (dh.trans_le hiDec)
  simp only [headWeightW, hlog, nodeHead]
  rw [quotient_constant_on_Ico hpos headL headR hd,
    quotient_constant_on_Ico hpos endL endR hd]

theorem interval_weight_histogram {f : ℕ→ℕ} {M u lo hi v : ℕ}
    (hm : 0<M) (hu : u<M) (hl : lo≤hi)
    (hc : ∀ d ∈ Ico lo hi, f d=v) :
    (∑ d ∈ Ico lo hi with d%M=u, f d) =
      (residuesBelow M u hi-residuesBelow M u lo)*v := by
  calc
    _ = ∑ d ∈ Ico lo hi with d%M=u, v := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hc d (Finset.mem_filter.mp hd).1
    _ = _ := by simp [nsmul_eq_mul, residue_Ico_card hm hu hl]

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

theorem two_ended_upper (r k n : ℕ) (h : 10^(r+k) ≤ n) :
    dp n ≤ padded r (n % 10^r) * 9^k * dp (n/10^(r+k)) := by
  rw [dp_split_of_pow_le _ _ h, padded_append, padded_mod]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (padded_le_pow _ _))


theorem reciprocal_prefix_bracket {n p B M d : ℕ} (hM : 0 < M)
    (lo : p*B*M ≤ n) (hi : n < (p+1)*B*M) :
    p*B/d ≤ n/d/M ∧ n/d/M ≤ ((p+1)*B-1)/d := by
  have hlo : p*B ≤ n/M := (Nat.le_div_iff_mul_le hM).mpr lo
  have hhi : n/M < (p+1)*B := (Nat.div_lt_iff_lt_mul hM).mpr hi
  have hhi' : n/M ≤ (p+1)*B-1 := by omega
  have hquot : n/d/M = n/M/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm M d]
  rw [hquot]
  exact ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi'⟩

theorem reciprocal_endpoints_gap (p B d : ℕ) (hd : B≤d) :
    ((p+1)*B-1)/d ≤ p*B/d+1 := by
  by_cases h0 : d=0
  · simp [h0]
  have hpos : 0<d := Nat.pos_of_ne_zero h0
  have hbnd : (p+1)*B-1 < (p*B/d+2)*d := by
    have heq := Nat.div_add_mod (p*B) d
    have hm := Nat.mod_lt (p*B) hpos
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (p*B/d) d]
    simp only [Nat.one_mul] at *
    rw [two_mul]
    omega
  have hq : ((p+1)*B-1)/d < p*B/d+2 := (Nat.div_lt_iff_lt_mul hpos).mpr hbnd
  omega

theorem reciprocal_prefix_adjacent {n p B M d : ℕ} (hM : 0<M) (hd : B≤d)
    (lo : p*B*M ≤ n) (hi : n < (p+1)*B*M) :
    n/d/M = p*B/d ∨ n/d/M = p*B/d+1 := by
  obtain ⟨hl,hu⟩ := reciprocal_prefix_bracket (d := d) hM lo hi
  have := reciprocal_endpoints_gap p B d hd
  omega

theorem divisor_suffix_linear {n d r : ℕ} (hd : d ∣ n) :
    ((d % 10^r) * ((n/d) % 10^r)) % 10^r = n % 10^r := by
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_div_cancel' hd]

theorem digit_product_divisor_envelope {n p B k r d Z : ℕ}
    (hd : d ∣ n) (hBd : B≤d)
    (lo : p*B*10^(r+k) ≤ n) (hi : n < (p+1)*B*10^(r+k))
    (hq : 10^(r+k) ≤ n/d)
    (hZ : ∀ y < 10^r, ((d % 10^r)*y) % 10^r = n % 10^r → padded r y ≤ Z) :
    dp (n/d) ≤ Z*9^k*
      max (dp (p*B/d)) (dp (((p+1)*B-1)/d)) := by
  have hp := reciprocal_prefix_bracket (d := d) (Nat.pow_pos (by decide : 0 < (10:ℕ))) lo hi
  have hdp : dp (n/d/10^(r+k)) ≤ max (dp (p*B/d)) (dp (((p+1)*B-1)/d)) := by
    by_cases eq : n/d/10^(r+k) = p*B/d
    · rw [eq]
      exact le_max_left _ _
    · have gap := reciprocal_endpoints_gap p B d hBd
      have eq' : n/d/10^(r+k) = ((p+1)*B-1)/d := by omega
      rw [eq']
      exact le_max_right _ _
  exact (two_ended_upper r k (n/d) hq).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (hZ _ (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < (10:ℕ)))) (divisor_suffix_linear hd))) hdp)


theorem defect_bound {n j k a : ℕ} (h : (n/10^j)%10 ≤ a) :
    padded (j+(k+1)) n ≤ 9^j * (a * 9^k) := by
  rw [padded_append, padded]
  exact Nat.mul_le_mul (padded_le_pow _ _)
    (Nat.mul_le_mul h (padded_le_pow _ _))

theorem middle_defect_envelope {n highBound suffix j k a : ℕ}
    (hn : 10^(suffix+(j+(k+1))) ≤ n)
    (h : (n/10^suffix/10^j)%10 ≤ a)
    (hP : dp (n/10^(suffix+(j+(k+1)))) ≤ highBound) :
    dp n ≤ padded suffix (n%10^suffix) * (9^j * (a*9^k)) * highBound := by
  rw [dp_split_of_pow_le _ _ hn, padded_append, ← padded_mod]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (defect_bound h)) hP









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

def firstWithResidue (m r t : ℕ) : ℕ :=
  m*(t/m) + r + (if t%m ≤ r then 0 else m)

theorem firstWithResidue_spec {m r t : ℕ} (hm : 0<m) (hr : r<m) :
    t ≤ firstWithResidue m r t ∧ firstWithResidue m r t < t+m ∧
      firstWithResidue m r t ≡ r [MOD m] := by
  have decomp : m*(t/m)+t%m=t := Nat.div_add_mod t m
  have rt : t%m<m := Nat.mod_lt _ hm
  unfold firstWithResidue
  split
  · rename_i h
    have hmod : m*(t/m)+r ≡ r [MOD m] := Nat.ModEq.modulus_mul_add
    simp only [Nat.add_zero]
    exact ⟨by omega, by omega, hmod⟩
  · rename_i h
    have hmod : m*(t/m)+r+m ≡ r [MOD m] := by
      rw [Nat.add_modulus_modEq_iff]
      exact Nat.ModEq.modulus_mul_add
    exact ⟨by omega, by omega, hmod⟩

theorem firstWithResidue_le_of_mem {m r t j : ℕ}
    (hm : 0<m) (hr : r<m) (hj : t≤j) (hjmod : j ≡ r [MOD m]) :
    firstWithResidue m r t≤j :=
  let hs := firstWithResidue_spec (t:=t) hm hr
  (hs.2.2.trans hjmod.symm).le_of_lt_add (hs.2.1.trans_le (Nat.add_le_add_right hj m))

theorem exists_residue_Ico_iff {m r t b : ℕ} (hm:0<m) (hr:r<m) :
    (∃ j, t≤j ∧ j<b ∧ j ≡ r [MOD m]) ↔ firstWithResidue m r t<b := by
  constructor
  · rintro ⟨j, hjl, hju, hjm⟩
    exact (firstWithResidue_le_of_mem hm hr hjl hjm).trans_lt hju
  · intro h
    have hs := firstWithResidue_spec (t:=t) hm hr
    exact ⟨firstWithResidue m r t, hs.1, h, hs.2.2⟩

theorem affine_div_congruence {A M d j r : ℕ} (hd : 0<d)
    (h : d ∣ A+M*j) (hr : d ∣ A+M*r) :
    j ≡ r [MOD d / Nat.gcd d M] := by
  have H : A+M*j ≡ A+M*r [MOD d] :=
    h.modEq_zero_nat.trans hr.zero_modEq_nat
  exact Nat.ModEq.cancel_left_div_gcd hd (Nat.ModEq.add_left_cancel' A H)

def firstDivIndex (_A M d r a : ℕ) : ℕ :=
  firstWithResidue (d/Nat.gcd d M) r a

theorem firstDivIndex_le {A M d r a j : ℕ}
    (hd : 0<d) (hr : r<d/Nat.gcd d M) (hvalid : d∣A+M*r)
    (hja : a≤j) (hj : d∣A+M*j) : firstDivIndex A M d r a≤j :=
  firstWithResidue_le_of_mem (Nat.zero_lt_of_lt hr) hr hja
    (affine_div_congruence hd hj hvalid)

theorem affine_index_quotient_bounds {A M d r a b j lo hi : ℕ}
    (hd : 0<d) (hr : r<d/Nat.gcd d M) (hvalid : d∣A+M*r)
    (hja : a≤j) (hjb : j<b) (hj : d∣A+M*j)
    (hlo : lo=(A+M*firstDivIndex A M d r a)/d)
    (lastMod : hi ≡ r [MOD d/Nat.gcd d M])
    (lastHigh : b≤hi+d/Nat.gcd d M) :
    lo≤(A+M*j)/d ∧ (A+M*j)/d≤(A+M*hi)/d := by
  have H1 := firstDivIndex_le hd hr hvalid hja hj
  have H2 : j≤hi := ((affine_div_congruence hd hj hvalid).trans lastMod.symm).le_of_lt_add
    (hjb.trans_le lastHigh)
  rw [hlo]
  exact ⟨Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left M H1) A),
         Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left M H2) A)⟩

theorem upper_affine_cutoff {A M D q a j : ℕ}
    (_hM : 0<M) (hlarge : D*q≤A+M*j)
    (hcut : a=0 ∨ A+M*(a-1)<D*q) : a≤j := by
  by_contra! h
  have hh : j≤a-1 := by omega
  have hs := Nat.add_le_add_left (Nat.mul_le_mul_left M hh) A
  rcases hcut with h0 | h1
  · omega
  · exact (not_lt_of_ge (hlarge.trans hs)) h1

theorem affine_tail_reachable {A M D q b a r j : ℕ}
    (hM : 0<M) (hq : 0<q) (hr : r<q/Nat.gcd q M)
    (hvalid : q∣A+M*r)
    (hjb : j<b) (hj : q∣A+M*j) (hlarge : D*q≤A+M*j)
    (hcut : a=0 ∨ A+M*(a-1)<D*q) :
    firstDivIndex A M q r a < b :=
  (firstDivIndex_le hq hr hvalid
    (upper_affine_cutoff hM hlarge hcut) hj).trans_lt hjb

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
open Finset
open LTS_A093811Padded

def modulusGcdCoeff : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, u, _ => u
  | k+1, x, y, u, v => if y=0 then u else modulusGcdCoeff k y (x%y) v (u-(x/y : ℕ)*v)

def residueCandidate (A M d : ℕ) : ℕ :=
  let g := Nat.gcd d M
  ((-((A/g : ℕ) : ℤ) * modulusGcdCoeff 64 M d 1 0) % ((d/g : ℕ) : ℤ)).toNat

theorem gcd_affine_dvd {A M d j : ℕ} (h : d∣A+M*j) : Nat.gcd d M∣A := by
  have hh : Nat.gcd d M ∣ A+M*j := (Nat.gcd_dvd_left d M).trans h
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d M) j)).mpr hh

def smallProgressionCap (A M d a b : ℕ) : ℕ :=
  if ¬Nat.gcd d M∣A then 0
  else
    let m := d/Nat.gcd d M
    let r := residueCandidate A M d
    if r<m ∧ d∣A+M*r then
      let f := firstDivIndex A M d r a
      if f<b then
        let t := (b-1-f)/m
        if t<8 then
          (range (t+1)).sup (fun i=>dp ((A+M*(f+m*i))/d))
        else
          digitRangeBound ((A+M*f)/d) ((A+M*(f+m*t))/d)
      else 0
    else digitRangeBound 0 ((A+M*(b-1))/d)

theorem smallProgressionCap_spec {A M d a b j : ℕ} (hd:0<d)
    (hja:a≤j) (hjb:j<b) (hj:d∣A+M*j) :
    digitProd ((A+M*j)/d) ≤ smallProgressionCap A M d a b := by
  change dp _ ≤ _
  have hg := gcd_affine_dvd hj
  let m := d/Nat.gcd d M
  let r := residueCandidate A M d
  unfold smallProgressionCap
  simp only [hg, not_true_eq_false, if_false]
  change dp _ ≤ if r<m ∧ d∣A+M*r then _ else _
  split
  · rename_i hr
    have mp : 0<m := Nat.zero_lt_of_lt hr.1
    let f := firstDivIndex A M d r a
    have hf : f≤j := firstDivIndex_le hd hr.1 hr.2 hja hj
    have hfb : f<b := hf.trans_lt hjb
    have hfr : f ≡ r [MOD m] := (firstWithResidue_spec mp hr.1).2.2
    have hjr : j ≡ r [MOD m] := affine_div_congruence hd hj hr.2
    have hfj : f ≡ j [MOD m] := hfr.trans hjr.symm
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_exists_eq_add hf).mp hfj
    let t := (b-1-f)/m
    have hit : i≤t := by
      apply (Nat.le_div_iff_mul_le mp).mpr
      rw [Nat.mul_comm i m]
      omega
    change dp _ ≤ if f<b then (if t<8 then (range (t+1)).sup (fun u=>dp ((A+M*(f+m*u))/d))
      else digitRangeBound ((A+M*f)/d) ((A+M*(f+m*t))/d)) else 0
    rw [if_pos hfb]
    split
    · rw [hi]
      exact Finset.le_sup (f:=fun u=>dp ((A+M*(f+m*u))/d)) (mem_range.mpr (by omega))
    · apply digitRangeBound_spec
      · exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left M hf) A)
      · have hjt : j≤f+m*t := by rw [hi]; exact Nat.add_le_add_left (Nat.mul_le_mul_left m hit) f
        exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left M hjt) A)
  · exact digitRangeBound_spec (Nat.zero_le _)
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left M (by omega : j≤b-1)) A))

def tailProgressionCap (A M D a b q : ℕ) : ℕ :=
  if ¬Nat.gcd q M∣A then 0
  else
    let m := q/Nat.gcd q M
    let r := residueCandidate A M q
    if r<m ∧ q∣A+M*r then
      let ac := max a ((D*q-A+M-1)/M)
      if ac=a ∨ A+M*(ac-1)<D*q then
        if firstDivIndex A M q r ac<b then dp q else 0
      else dp q
    else dp q

theorem tailProgressionCap_spec {A M D a b q j : ℕ} (hM : 0<M) (hq:0<q)
    (hja:a≤j) (hjb:j<b) (hj:q∣A+M*j) (ht:D*q≤A+M*j) :
    digitProd q≤tailProgressionCap A M D a b q := by
  change dp _ ≤ _
  have hg := gcd_affine_dvd hj
  let m := q/Nat.gcd q M
  let r := residueCandidate A M q
  unfold tailProgressionCap
  simp only [hg, not_true_eq_false, if_false]
  change dp _ ≤ if r<m ∧ q∣A+M*r then _ else _
  split
  · rename_i hr
    let ac := max a ((D*q-A+M-1)/M)
    change dp _ ≤ if ac=a ∨ A+M*(ac-1)<D*q then
        if firstDivIndex A M q r ac<b then dp q else 0
      else dp q
    split
    · rename_i hc
      have jac : ac≤j := hc.elim (fun h=>h.symm ▸ hja)
        (fun h=>upper_affine_cutoff hM ht (Or.inr h))
      have reach := (firstDivIndex_le hq hr.1 hr.2 jac hj).trans_lt hjb
      simp [reach]
    · rfl
  · rfl

def progressionScore (A M D a b : ℕ) : ℕ :=
  (∑ d ∈ Ico 1 D, smallProgressionCap A M d a b) +
    (∑ q ∈ Icc 1 ((A+M*(b-1))/D), tailProgressionCap A M D a b q)

theorem progressionScore_spec {A M D a b j : ℕ}
    (hM:0<M) (hD:0<D) (hja:a≤j) (hjb:j<b) (nz:A+M*j≠0) :
    (∑ d∈(A+M*j).divisors, digitProd ((A+M*j)/d)) ≤ progressionScore A M D a b := by
  unfold progressionScore
  apply smallLargeGrid nz hD
  · exact Nat.div_le_div_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left M (by omega : j≤b-1)) A)
  · intro d hd hdD
    exact smallProgressionCap_spec (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero nz)) hja hjb hd
  · intro q hq hqD
    exact tailProgressionCap_spec hM (Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero nz)) hja hjb hq hqD

theorem progressionScore_strict {A M D a b j : ℕ}
    (hM:0<M) (hD:0<D) (hja:a≤j) (hjb:j<b)
    (gate: progressionScore A M D a b < A+M*a) :
    (∑ d∈(A+M*j).divisors, digitProd ((A+M*j)/d)) < A+M*j := by
  have hle : A+M*a≤A+M*j :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hja) _
  have nz : A+M*j≠0 := by omega
  exact (progressionScore_spec hM hD hja hjb nz).trans_lt (gate.trans_le hle)

end RecordDigitBound

namespace LTS_A093811Padded
open Finset

theorem sum_full_blocks (f : ℕ→ℕ) (B q : ℕ) :
    (∑ n ∈ range (B*q), f n) = ∑ v ∈ range q, ∑ d ∈ range B, f (B*v+d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sum_blocks_append (f : ℕ→ℕ) (B q r : ℕ) :
    (∑ n ∈ range (B*q+r), f n) =
      (∑ v ∈ range q, ∑ d ∈ range B, f (B*v+d)) +
        (∑ d ∈ range r, f (B*q+d)) := by
  rw [Finset.sum_range_add, sum_full_blocks]

theorem padded_full_block {w v d : ℕ} (hv : v<10) (hd : d<10^w) :
    padded (w+1) (10^w*v+d) = v*padded w d := by
  let B := (10:ℕ)^w
  have Bpos : 0<B := Nat.pow_pos (by decide)
  have hh := Nat.mul_le_mul_left B (show v+1≤10 by omega)
  rw [Nat.mul_add, Nat.mul_one] at hh
  have up : B*v+d<10^(w+1) := by
    rw [pow_succ]
    omega
  rw [padded_high_split w _ up]
  change (B*v+d)/B * padded w ((B*v+d)%B) = _
  rw [Nat.mul_add_div Bpos, Nat.div_eq_of_lt hd, add_zero]
  have hn : d%B=d := Nat.mod_eq_of_lt hd
  simp [hn]

theorem all_padded_sum (w : ℕ) :
    (∑ n ∈ range (10^w), padded w n) = 45^w := by
  induction w with
  | zero => simp [padded]
  | succ w ih =>
    rw [pow_succ 10, sum_full_blocks]
    calc
      _ = ∑ v ∈ range 10, v*45^w := by
        apply Finset.sum_congr rfl
        intro v hv
        calc
          _ = ∑ d ∈ range (10^w), v*padded w d := by
            apply Finset.sum_congr rfl
            intro d hd
            exact padded_full_block (mem_range.mp hv) (mem_range.mp hd)
          _ = _ := by rw [← Finset.mul_sum, ih]
      _ = _ := by
        rw [← Finset.sum_mul]
        have n : (∑ v ∈ range 10,v)=45 := by decide
        rw [n, pow_succ']

def paddedSumBelow : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w+1, U =>
    let B := (10:ℕ)^w
    let a := U/B
    a*(a-1)/2*45^w + a*paddedSumBelow w (U%B)

theorem paddedSumBelow_eq (w U : ℕ) (hU : U<10^w) :
    (∑ n ∈ range (U+1), padded w n)=paddedSumBelow w U := by
  induction w generalizing U with
  | zero =>
    have U0 : U=0 := by simpa using hU
    simp [U0, padded, paddedSumBelow]
  | succ w ih =>
    let B := (10:ℕ)^w
    let a := U/B
    let r := U%B
    have Bpos : 0<B := Nat.pow_pos (by decide)
    have hr : r<B := Nat.mod_lt _ Bpos
    have ha : a<10 := (Nat.div_lt_iff_lt_mul Bpos).mpr (by simpa [B,pow_succ'] using hU)
    have hEq : B*a+r=U := Nat.div_add_mod _ _
    have eq : U+1=B*a+(r+1) := by rw [← Nat.add_assoc, hEq]
    rw [eq, sum_blocks_append]
    change (∑ v ∈ range a, ∑ d ∈ range B,padded (w+1) (B*v+d)) +
      (∑ d ∈ range (r+1),padded (w+1) (B*a+d)) = _
    have hfirst : (∑ v ∈ range a, ∑ d ∈ range B,padded (w+1) (B*v+d)) =
        (a*(a-1)/2)*45^w := by
      calc
        _ = ∑ v ∈ range a, v*45^w := by
          apply Finset.sum_congr rfl
          intro v hv
          calc
            _ = ∑ d ∈ range B, v*padded w d := by
              apply Finset.sum_congr rfl
              intro d hd
              exact padded_full_block ((mem_range.mp hv).trans ha) (mem_range.mp hd)
            _ = _ := by rw [← Finset.mul_sum, all_padded_sum]
        _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_id]
    have hsecond : (∑ d ∈ range (r+1),padded (w+1) (B*a+d)) =
        a*paddedSumBelow w r := by
      calc
        _ = ∑ d ∈ range (r+1), a*padded w d := by
          apply Finset.sum_congr rfl
          intro d hd
          exact padded_full_block ha ((Nat.lt_succ_iff.mp (mem_range.mp hd)).trans_lt hr)
        _ = _ := by rw [← Finset.mul_sum, ih _ hr]
    rw [hfirst, hsecond]
    rfl

end LTS_A093811Padded

namespace LTS_A093811Padded
open Finset

theorem digit_block_padded_sum {w b : ℕ} (lower : 10^w≤b) (upper : b≤10^(w+1)) :
    (∑ n ∈ Ico (10^w) b, dp n)=∑ n ∈ range b, padded (w+1) n := by
  have vanish : (∑ n ∈ range (10^w),padded (w+1) n)=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have nlt : n<10^w := mem_range.mp hn
    have hpow : 10^w≤10^(w+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [padded_high_split w n (nlt.trans_le hpow), Nat.div_eq_of_lt nlt, Nat.zero_mul]
  rw [← Finset.sum_range_add_sum_Ico _ lower, vanish, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  exact dp_eq_padded_of_bounds (mem_Ico.mp hn).1 ((mem_Ico.mp hn).2.trans_le upper)

def powerDigitSum : ℕ→ℕ
  | 0 => 0
  | w+1 => powerDigitSum w + 45^(w+1)

theorem short_dp_sum (w : ℕ) :
    (∑ n ∈ Ico 1 (10^w), dp n)=powerDigitSum w := by
  induction w with
  | zero => simp [powerDigitSum]
  | succ w ih =>
    have lh : (1:ℕ)≤10^w := Nat.one_le_pow _ _ (by decide)
    have ll : (10:ℕ)^w≤10^(w+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Finset.sum_Ico_consecutive dp lh ll, ih, digit_block_padded_sum ll (le_refl _),
      all_padded_sum, powerDigitSum]

def digitSumBelow (U : ℕ) : ℕ :=
  if U=0 then 0 else
    let w := Nat.log 10 U
    powerDigitSum w + paddedSumBelow (w+1) U

theorem digitSumBelow_eq (U : ℕ) :
    (∑ n ∈ Icc 1 U, dp n)=digitSumBelow U := by
  by_cases h0 : U=0
  · simp [digitSumBelow, h0]
  · let w := Nat.log 10 U
    have hL : 10^w≤U := Nat.pow_log_le_self _ h0
    have hU : U<10^(w+1) := Nat.lt_pow_succ_log_self (by decide : 1<10) _
    have hLL : 1≤(10:ℕ)^w := Nat.one_le_pow _ _ (by decide)
    have hLU : (10:ℕ)^w≤U+1 := hL.trans (Nat.le_succ _)
    have eq : Icc 1 U=Ico 1 (U+1) := by
      ext n
      simp only [mem_Icc,mem_Ico]
      omega
    rw [eq, ← Finset.sum_Ico_consecutive dp hLL hLU, short_dp_sum,
      digit_block_padded_sum hLU (Nat.succ_le_of_lt hU),
      paddedSumBelow_eq _ _ hU]
    simp [digitSumBelow, h0, w]

end LTS_A093811Padded

namespace RecordDigitBound
open Finset
open LTS_A093811Padded

theorem h1_gridDigitSum_gate {n K t J w p S : ℕ}
    (ts : 1≤t) (room : t+(J-1)+w≤K) (lower : 10^(K-1)≤n)
    (head : n/10^(K-t)=p)
    (cap : rawScoreW w p J (n%10^w)≤S)
    (cert : S * 9^(K-(t+(J-1)+w)) +
      digitSumBelow (((p+1)*10^(K-t)-1)/10^J) < p*10^(K-t)) :
    (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have np : 0<n := (Nat.pow_pos (by decide : 0<(10:ℕ))).trans_le lower
  have Dp : 0<(10:ℕ)^J := Nat.pow_pos (by decide)
  let Q := ((p+1)*10^(K-t)-1)/10^J
  have ub : n<(p+1)*10^(K-t) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<(10:ℕ)))).mp
    simpa only [head] using Nat.lt_succ_self p
  have nQ : n/10^J≤Q := Nat.div_le_div_right (by omega)
  have lb : p*10^(K-t)≤n := by
    rw [← head]
    exact Nat.div_mul_le_self _ _
  let factor := 9^(K-(t+(J-1)+w))
  let SS := fun d => rawWeightW w p J (n%10^w) d * factor
  have bd := smallLargeGrid (Nat.ne_of_gt np) Dp nQ SS digitProd
    (fun d hd dh => raw_weight_bound_w ts room lower head hd (Nat.pos_of_dvd_of_pos hd np) dh)
    (fun _ _ _ => le_refl _)
  let Z := rawScoreW w p J (n%10^w)
  have bds : (∑ d ∈Ico 1 (10^J), SS d)=Z*factor := by
    unfold SS Z rawScoreW
    rw [Finset.sum_mul]
  have htail : (∑ q ∈ Icc 1 Q, digitProd q)=digitSumBelow Q := digitSumBelow_eq Q
  have bf : Z*factor≤S*factor := Nat.mul_le_mul_right _ cap
  rw [bds, htail] at bd
  exact bd.trans_lt ((Nat.add_le_add_right bf _).trans_lt (cert.trans_le lb))

end RecordDigitBound

namespace RecordDigitBound
open Finset
open LTS_A093811Padded

def coarseHead (p k e : ℕ) : ℕ :=
  digitRangeBound (p*10^k/(e+1)) (((p+1)*10^k-1)/e)

theorem pred_mul_div {a c : ℕ} (ha : 0<a) (hc : 0<c) :
    (a*c-1)/c=a-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have down : k*c≤(k+1)*c-1 := by rw [Nat.add_mul,one_mul]; omega
  have up : (k+1)*c-1<(k+1)*c :=
    Nat.sub_lt (Nat.mul_pos (Nat.succ_pos k) hc) (by decide)
  have h1 := (Nat.le_div_iff_mul_le hc).mpr down
  have h2 := (Nat.div_lt_iff_lt_mul hc).mpr up
  simpa [Nat.succ_eq_add_one] using Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1

theorem scaledQuotBounds {A d c e:ℕ} (hc:0<c) (he:0<e) (hd:d/c=e) :
    (A/c)/(e+1)≤A/d ∧ A/d≤(A/c)/e := by
  have lower : e*c≤d := (Nat.le_div_iff_mul_le hc).mp (by rw [hd])
  have upper : d<(e+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (by omega)
  have dp : 0<d := (Nat.mul_pos he hc).trans_le lower
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm c (e+1),mul_comm c e]
  exact ⟨Nat.div_le_div_left upper.le dp,Nat.div_le_div_left lower (Nat.mul_pos he hc)⟩

theorem headWeight_coarse {p J j k d e : ℕ}
    (kj:k≤j) (hd:d∈Ico (10^j) (10^(j+1))) (he:0<e) (hq:d/10^(j-k)=e) :
    headWeightW p J d≤coarseHead p k e*9^(J-1-j) := by
  let c := (10:ℕ)^(j-k)
  let A := p*10^j
  let B := (p+1)*10^j-1
  have hc : 0<c := Nat.pow_pos (by decide)
  have hpow : (10:ℕ)^j=10^k*c := by rw [←pow_add,Nat.add_sub_cancel' kj]
  have AQ : A/c=p*10^k := by
    unfold A
    rw [hpow,←Nat.mul_assoc,Nat.mul_div_cancel _ hc]
  have BQ : B/c=(p+1)*10^k-1 := by
    unfold B
    rw [hpow,←Nat.mul_assoc,pred_mul_div (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) hc]
  have AB : A≤B := by
    unfold A B
    have pos : (0:ℕ)<10^j := Nat.pow_pos (by decide)
    rw [Nat.add_mul,one_mul]
    omega
  have b1 := scaledQuotBounds (A:=A) hc he hq
  have b2 := scaledQuotBounds (A:=B) hc he hq
  have nlog : Nat.log 10 d=j := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  unfold headWeightW nodeHead
  rw [nlog]
  apply Nat.mul_le_mul_right
  unfold coarseHead
  rw [←AQ,←BQ]
  have mid := Nat.div_le_div_right (c:=d) AB
  apply max_le
  · exact digitRangeBound_spec b1.1 (mid.trans b2.2)
  · exact digitRangeBound_spec (b1.1.trans mid) b2.2

theorem decade_projection_range {j k d:ℕ} (kj:k≤j)
    (hd : d∈Ico (10^j) (10^(j+1))) :
    d/10^(j-k)∈Ico (10^k) (10^(k+1)) := by
  let c := (10:ℕ)^(j-k)
  have hc : 0<c := Nat.pow_pos (by decide)
  have h1 : (10:ℕ)^j=10^k*c := by rw [←pow_add,Nat.add_sub_cancel' kj]
  have h2 : (10:ℕ)^(j+1)=10^(k+1)*c := by rw [←pow_add,show k+1+(j-k)=j+1 by omega]
  exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hc).mpr (h1 ▸ (mem_Ico.mp hd).1),
    (Nat.div_lt_iff_lt_mul hc).mpr (h2 ▸ (mem_Ico.mp hd).2)⟩

def blockCount (M u c e : ℕ) : ℕ :=
  residuesBelow M u ((e+1)*c)-residuesBelow M u (e*c)

theorem decade_hist_coarsen {p J j k M u:ℕ} (kj:k≤j) (hm:0<M) (hu:u<M) :
    (∑ d∈Ico (10^j) (10^(j+1)) with d%M=u,headWeightW p J d)
      ≤ (∑ e∈Ico (10^k) (10^(k+1)), blockCount M u (10^(j-k)) e * coarseHead p k e) *
        9^(J-1-j) := by
  let c := (10:ℕ)^(j-k)
  let D := (Ico (10^j) (10^(j+1))).filter fun d=>d%M=u
  let E := Ico (10^k) (10^(k+1))
  have hc : 0<c := Nat.pow_pos (by decide)
  have maps : ∀ d∈D,d/c∈E :=
    fun d hd => decade_projection_range kj (mem_filter.mp hd).1
  have hepos : ∀ e∈E, 0<e :=
    fun e he=>(Nat.pow_pos (by decide : 0<(10:ℕ))).trans_le (mem_Ico.mp he).1
  let ff := fun e => (D.filter fun d=>d/c=e)
  have sub : ∀ e∈E, ff e⊆(Ico (e*c) ((e+1)*c)).filter (fun d=>d%M=u) := by
    intro e he d hd
    obtain ⟨hd,hq⟩ := mem_filter.mp hd
    obtain ⟨_,hm⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hc).mp (by rw [hq]),
      (Nat.div_lt_iff_lt_mul hc).mp (by omega)⟩,hm⟩
  have hdcard : ∀ e∈E, (ff e).card≤blockCount M u c e := by
    intro e he
    apply (Finset.card_le_card (sub e he)).trans
    have hc' : e*c≤(e+1)*c := Nat.mul_le_mul_right c (Nat.le_succ _)
    exact (residue_Ico_card hm hu hc').le
  change (∑ d∈D,headWeightW p J d) ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to maps (headWeightW p J),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  change (∑ d∈ff e,headWeightW p J d)≤_
  calc
    _ ≤ ∑ d∈ff e, coarseHead p k e*9^(J-1-j) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨ha,hq⟩ := mem_filter.mp hd
      exact headWeight_coarse kj (mem_filter.mp ha).1 (hepos e he) hq
    _ = (ff e).card*(coarseHead p k e*9^(J-1-j)) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (hdcard e he)

end RecordDigitBound

namespace RecordDigitBound
open Finset

theorem residues_scaled {M u c e:ℕ} (hc:0<c) :
    residuesBelow (c*M) u (c*e)=residuesBelow M (u/c) e := by
  unfold residuesBelow
  rw [Nat.mul_div_mul_left _ _ hc, Nat.mul_mod_mul_left]
  have iff' : u<c*(e%M) ↔ u/c<e%M := by
    rw [Nat.mul_comm c (e%M)]
    exact (Nat.div_lt_iff_lt_mul hc).symm
  simp only [iff']

theorem blockCount_uniform {u M g e:ℕ} (hm:0<M) :
    blockCount M u (M*g) e=g := by
  have group (v:ℕ) : residuesBelow M u (M*v)=v := by
    have dv : (M*v)/M=v := by rw [mul_comm M v,Nat.mul_div_cancel _ hm]
    have mv : (M*v)%M=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    simp [residuesBelow,dv,mv]
  unfold blockCount
  rw [show (e+1)*(M*g)=M*((e+1)*g) by ac_rfl,
    show e*(M*g)=M*(e*g) by ac_rfl, group,group,Nat.add_mul,one_mul]
  omega

theorem blockCount_short {u M c e:ℕ} (hm:0<M) (hc:0<c) (hu:u<c*M) :
    blockCount (c*M) u c e = if e%M=u/c then 1 else 0 := by
  unfold blockCount
  rw [mul_comm (e+1) c, mul_comm e c, residues_scaled hc, residues_scaled hc]
  have hU : u/c<M := (Nat.div_lt_iff_lt_mul hc).mpr (by simpa [mul_comm] using hu)
  rw [←residue_Ico_card hm hU (Nat.le_succ e)]
  have ee : Ico e (e+1) = {e} := by ext; simp only [mem_Ico, mem_singleton]; omega
  rw [ee]
  by_cases h:e%M=u/c
  · have H : ({e}:Finset ℕ).filter (fun d=>d%M=u/c)={e} := by
      ext d
      simp only [mem_filter,mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl,h⟩
    simp [H,h]
  · simp [h]

theorem decade_sum (f : ℕ→ℕ) (J:ℕ) :
    (∑ d∈Ico 1 (10^J),f d)=∑ j∈range J,∑ d∈Ico (10^j) (10^(j+1)),f d := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,←ih,Finset.sum_Ico_consecutive f (Nat.one_le_pow _ _ (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))]

theorem decade_hist_decompose (p J M u :ℕ) :
    (∑ d∈Ico 1 (10^J) with d%M=u,headWeightW p J d)=
      ∑ j∈range J,∑ d∈Ico (10^j) (10^(j+1)) with d%M=u,headWeightW p J d := by
  simp only [Finset.sum_filter]
  exact decade_sum _ _

end RecordDigitBound

namespace RecordDigitBound
open Finset

def coarseTotal (p k:ℕ) : ℕ := ∑ e∈Ico (10^k) (10^(k+1)),coarseHead p k e

def coarseColumn (p k a w u:ℕ) : ℕ :=
  if w≤a then (10^(a-w))*coarseTotal p k
  else (∑ e∈Ico (10^k) (10^(k+1)) with e%(10^(w-a))=u/(10^a),coarseHead p k e)

theorem coarseColumn_eq {p k a w u:ℕ} (hu:u<10^w) :
    (∑ e∈Ico (10^k) (10^(k+1)),blockCount (10^w) u (10^a) e*coarseHead p k e)
      =coarseColumn p k a w u := by
  unfold coarseColumn
  split
  · rename_i h
    unfold coarseTotal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have pow : (10:ℕ)^a=10^w*10^(a-w) := by rw [←pow_add,Nat.add_sub_of_le h]
    rw [pow,blockCount_uniform (Nat.pow_pos (by decide))]
  · rename_i h
    have pow : (10:ℕ)^w=10^a*10^(w-a) := by rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    have u' : u<10^a*10^(w-a) := pow ▸ hu
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    rw [pow,blockCount_short (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) u']
    split <;> simp_all

theorem decade_hist_pow_coarse {p J j k w u:ℕ} (kj:k≤j) (hu:u<10^w) :
    (∑ d∈Ico (10^j) (10^(j+1)) with d%(10^w)=u,headWeightW p J d)
       ≤coarseColumn p k (j-k) w u*9^(J-1-j) := by
  have h := decade_hist_coarsen (p:=p) (J:=J) kj (Nat.pow_pos (by decide)) hu
  rwa [coarseColumn_eq hu] at h

end RecordDigitBound

namespace RecordDigitBound
open Finset

def decadeColumn (p J w u j : ℕ) : ℕ :=
  ∑ d∈Ico (10^j) (10^(j+1)) with d%(10^w)=u,headWeightW p J d

def coreColumn (p k w lo u : ℕ) : ℕ :=
  ∑ j∈range (k+w),
    if j<lo then decadeColumn p (k+w) w u j
    else coarseColumn p k (j-k) w u *9^(k+w-1-j)

def geomMix (L : ℕ) : ℕ :=
  ∑ j∈range L,10^j*9^(L-1-j)

theorem decadeColumn_extend {p J J0 w j u : ℕ} (h0 : J0≤J) (hj:j<J0) :
    decadeColumn p J w u j = decadeColumn p J0 w u j*9^(J-J0) := by
  unfold decadeColumn
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hD,_⟩ := mem_filter.mp hd
  have dLog : Nat.log 10 d=j := Nat.log_eq_of_pow_le_of_lt_pow
    (mem_Ico.mp hD).1 (mem_Ico.mp hD).2
  simp only [headWeightW,dLog]
  rw [show J-1-j=(J0-1-j)+(J-J0) by omega,pow_add,Nat.mul_assoc]

theorem core_sum_bound {p k w lo u : ℕ} (hlo:k≤lo) (hu:u<10^w) :
    (∑ j∈range (k+w),decadeColumn p (k+w) w u j) ≤ coreColumn p k w lo u := by
  unfold coreColumn
  apply Finset.sum_le_sum
  intro j hj
  split
  · rfl
  · rename_i h
    exact decade_hist_pow_coarse (hlo.trans (Nat.le_of_not_gt h)) hu

theorem hist_fast_coarse {p J k w lo u : ℕ} (hw:k+w≤J) (hl:k≤lo) (hu:u<10^w) :
    (∑ d∈Ico 1 (10^J) with d%(10^w)=u, headWeightW p J d) ≤
      coreColumn p k w lo u*9^(J-(k+w)) + coarseTotal p k*geomMix (J-(k+w)) := by
  let J0:=k+w
  let L:=J-J0
  have hJL : J0+L=J := Nat.add_sub_of_le hw
  have dec := decade_hist_decompose p J (10^w) u
  change _=∑ j∈range J,decadeColumn p J w u j at dec
  have sim : (∑ j∈range J,decadeColumn p J w u j)=
      (∑ j∈range J0,decadeColumn p (J0+L) w u j) +
      (∑ j∈range L,decadeColumn p (J0+L) w u (J0+j)) := by
    rw [←hJL,Finset.sum_range_add]
  rw [dec,sim]
  have hA : (∑ j∈range J0,decadeColumn p (J0+L) w u j)≤
      coreColumn p k w lo u*9^L := by
    have eq : (∑ j∈range J0,decadeColumn p (J0+L) w u j)=
      (∑ j∈range J0,decadeColumn p J0 w u j)*9^L := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simpa only [Nat.add_sub_cancel_left] using
        decadeColumn_extend (p:=p) (J:=J0+L) (J0:=J0) (w:=w) (u:=u)
          (Nat.le_add_right _ _) (mem_range.mp hj)
    rw [eq]
    exact Nat.mul_le_mul_right _ (core_sum_bound hl hu)
  have hB : (∑ j∈range L,decadeColumn p (J0+L) w u (J0+j))≤coarseTotal p k*geomMix L := by
    unfold geomMix
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : k≤J0+j := by dsimp [J0]; omega
    have bnd := decade_hist_pow_coarse (p:=p) (J:=J0+L) (j:=J0+j) hjk hu
    change decadeColumn p (J0+L) w u (J0+j) ≤ _ at bnd
    apply bnd.trans
    have hgap : J0+j-k=w+j := by dsimp [J0]; omega
    have hexp : J0+L-1-(J0+j)=L-1-j := by omega
    rw [hgap,hexp,coarseColumn,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    apply le_of_eq
    ac_rfl
  change _≤coreColumn p k w lo u*9^L+coarseTotal p k*geomMix L
  exact Nat.add_le_add hA hB

theorem rawScore_coarseFiber (w p J x : ℕ) :
    rawScoreW w p J x =
      ∑ u∈range (10^w),
        (∑ d∈Ico 1 (10^J) with d%(10^w)=u,headWeightW p J d)*
          suffixCapW w x u := by
  have maps : ∀ d∈Ico 1 (10^J),d%(10^w)∈range (10^w) :=
    fun d _=>mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  unfold rawScoreW rawWeightW
  rw [←Finset.sum_fiberwise_of_maps_to maps
    (fun d=>headWeightW p J d*suffixCapW w x (d%(10^w)))]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

def coarseCoreDot (p k w lo : ℕ) (z : ℕ→ℕ) : ℕ :=
  ∑ u∈range (10^w),coreColumn p k w lo u*z u

def coarseRawCap (p J k w lo : ℕ) (z : ℕ→ℕ) : ℕ :=
  coarseCoreDot p k w lo z*9^(J-(k+w)) +
    (coarseTotal p k*geomMix (J-(k+w)))*(∑ u∈range (10^w),z u)

theorem rawScore_coarse_upper {p J k w lo x : ℕ} (hw:k+w≤J) (hl:k≤lo)
    (z:ℕ→ℕ) (hz:∀ u<10^w,suffixCapW w x u≤z u) :
    rawScoreW w p J x≤coarseRawCap p J k w lo z := by
  rw [rawScore_coarseFiber]
  let L := J-(k+w)
  calc
    _ ≤ ∑ u∈range (10^w),(coreColumn p k w lo u*9^L+coarseTotal p k*geomMix L)*z u := by
      apply Finset.sum_le_sum
      intro u h
      have hu := mem_range.mp h
      exact Nat.mul_le_mul (hist_fast_coarse hw hl hu) (hz u hu)
    _ = coarseRawCap p J k w lo z := by
      unfold coarseRawCap coarseCoreDot
      rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Nat.add_mul]
      ac_rfl

end RecordDigitBound

namespace RecordDigitBound
open Finset

def suffixBlockMass (z : ℕ→ℕ) (c b : ℕ) : ℕ :=
  ∑ u∈Ico (b*c) ((b+1)*c),z u

theorem filter_range_quotient {c B b:ℕ} (hc:0<c) (hb:b<B) :
    ((range (c*B)).filter fun d=>d/c=b)=Ico (b*c) ((b+1)*c) := by
  ext d
  simp only [mem_filter,mem_Ico, mem_range]
  constructor
  · rintro ⟨_,r⟩
    exact ⟨(Nat.le_div_iff_mul_le hc).mp (by rw [r]),(Nat.div_lt_iff_lt_mul hc).mp (by omega)⟩
  · rintro ⟨lo,hi⟩
    have high : (b+1)*c≤c*B := by rw [mul_comm c B]; exact Nat.mul_le_mul_right c (by omega)
    have qlo := (Nat.le_div_iff_mul_le hc).mpr lo
    have qhi := (Nat.div_lt_iff_lt_mul hc).mpr hi
    exact ⟨hi.trans_le high,by omega⟩

def sparseCoreDot (p k w lo:ℕ) (z:ℕ→ℕ) : ℕ :=
  ∑ j∈range (k+w),
    if j<lo then ∑ d∈Ico (10^j) (10^(j+1)),headWeightW p (k+w) d*z (d%(10^w))
    else (∑ e∈Ico (10^k) (10^(k+1)),
      coarseHead p k e * suffixBlockMass z (10^(j-k)) (e%(10^(w-(j-k))))) *
        9^(k+w-1-j)

theorem weighted_coarseColumn_sum {p k a w : ℕ} (h:a<w) (z:ℕ→ℕ) :
    (∑ u∈range (10^w),coarseColumn p k a w u*z u) =
      ∑ e∈Ico (10^k) (10^(k+1)),
        coarseHead p k e*suffixBlockMass z (10^a) (e%(10^(w-a))) := by
  let c := (10:ℕ)^a
  let B := (10:ℕ)^(w-a)
  let E := Ico (10^k) (10^(k+1))
  have hM : (10:ℕ)^w=c*B := by dsimp [c, B]; rw [←pow_add,Nat.add_sub_of_le h.le]
  have hc : 0<c := Nat.pow_pos (by decide)
  have hB : 0<B := Nat.pow_pos (by decide)
  rw [hM]
  simp only [coarseColumn,if_neg (Nat.not_le_of_gt h)]
  change (∑ u∈range (c*B), (∑ e∈E with e%B=u/c,coarseHead p k e)*z u)=_
  simp_rw [Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  unfold suffixBlockMass
  change (∑ u∈range (c*B),(if e%B=u/c then coarseHead p k e else 0)*z u)=
    coarseHead p k e*(∑ u∈Ico ((e%B)*c) ((e%B+1)*c),z u)
  rw [←filter_range_quotient hc (Nat.mod_lt e hB),Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases eq:e%B=u/c
  · simp only [if_pos eq,if_pos eq.symm]
  · simp only [if_neg eq,if_neg (Ne.symm eq),zero_mul,mul_zero]

theorem sparseCoreDot_eq {p k w lo : ℕ} (hl:k≤lo) (z:ℕ→ℕ) :
    coarseCoreDot p k w lo z=sparseCoreDot p k w lo z := by
  unfold coarseCoreDot coreColumn sparseCoreDot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases mode:j<lo
  · simp only [mode,if_true,decadeColumn]
    have maps : ∀ d∈Ico (10^j) (10^(j+1)),d%(10^w)∈range (10^w) :=
      fun d _=>mem_range.mpr (Nat.mod_lt d (Nat.pow_pos (by decide)))
    rw [←Finset.sum_fiberwise_of_maps_to maps
      (fun d=>headWeightW p (k+w) d*z (d%(10^w)))]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [(mem_filter.mp hd).2]
  · simp only [mode,if_false]
    have ja : j-k<w := by
      have v := mem_range.mp hj
      have jl : lo≤j := Nat.le_of_not_gt mode
      omega
    calc
      _ = (∑ u∈range (10^w),coarseColumn p k (j-k) w u*z u)*9^(k+w-1-j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u hu
        ac_rfl
      _ = _ := by rw [weighted_coarseColumn_sum ja,Finset.sum_mul]

def sparseRawCap (p J k w lo : ℕ) (z : ℕ→ℕ) : ℕ :=
  sparseCoreDot p k w lo z*9^(J-(k+w)) +
    (coarseTotal p k*geomMix (J-(k+w)))*(∑ u∈range (10^w),z u)

theorem rawScore_sparse_upper {p J k w lo x:ℕ} (hw:k+w≤J) (hl:k≤lo)
    (z:ℕ→ℕ) (hz:∀ u<10^w,suffixCapW w x u≤z u) :
    rawScoreW w p J x≤sparseRawCap p J k w lo z := by
  have b := rawScore_coarse_upper (p:=p) (J:=J) hw hl z hz
  rwa [coarseRawCap,sparseCoreDot_eq hl] at b

end RecordDigitBound

namespace RecordDigitBound
def qResidueCandidate (M x u : ℕ) : ℕ :=
  let g := Nat.gcd M u
  (((x/g : ℕ) : ℤ) * modulusGcdCoeff 32 u M 1 0 % ((M/g : ℕ) : ℤ)).toNat

theorem gcd_dvd_of_quotient_mod {M x u q : ℕ} (hm : 0<M) (h : (u*q)%M=x) :
    Nat.gcd M u∣x := by
  have hx : x<M := by rw [← h]; exact Nat.mod_lt _ hm
  have hm' : u*q ≡ x [MOD M] := by
    change (u*q)%M=x%M
    rw [h, Nat.mod_eq_of_lt hx]
  exact (hm'.dvd_iff (Nat.gcd_dvd_left _ _)).mp
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

theorem quotient_mod_congruent {M x u q r : ℕ} (hm:0<M)
    (h:(u*q)%M=x) (hr:(u*r)%M=x) :
    q ≡ r [MOD M/Nat.gcd M u] :=
  Nat.ModEq.cancel_left_div_gcd hm (h.trans hr.symm)


end RecordDigitBound
-- Checked 4.33.1 with definitions from lts-a093811-h1-nontau-grid-checked-4331.lean
-- and qResidueCandidate, gcd_dvd_of_quotient_mod, quotient_mod_congruent from lts-a093811-window-k7-leaf-checked-4331.lean.
-- This is a source fragment, not a standalone Lean file.
namespace RecordDigitBound
open Finset

def compactSuffixCap (w x u : ℕ) : ℕ :=
  let M := 10^w
  let g := Nat.gcd M u
  let m := M/g
  let r := qResidueCandidate M x u
  if ¬g∣x then 0 else
  if r<m ∧ (u*r)%M=x then
    (range g).sup (fun i => lowProduct w (r+m*i))
  else suffixCapW w x u

theorem compactSuffixCap_upper (w x u : ℕ) :
    suffixCapW w x u≤compactSuffixCap w x u := by
  let M := (10:ℕ)^w
  let g := Nat.gcd M u
  let m := M/g
  let r := qResidueCandidate M x u
  have mp : 0<M := Nat.pow_pos (by decide)
  unfold compactSuffixCap
  change suffixCapW w x u ≤ if ¬g∣x then 0 else
    if r<m ∧ (u*r)%M=x then (range g).sup (fun i=>lowProduct w (r+m*i))
    else suffixCapW w x u
  split
  · rename_i hbad
    unfold suffixCapW
    apply Finset.sup_le
    intro y hy
    have hh : (u*y)%M=x := (mem_filter.mp hy).2
    exact (hbad (gcd_dvd_of_quotient_mod mp hh)).elim
  · split
    · rename_i hr
      apply Finset.sup_le
      intro y hy
      have h1 : y<M := mem_range.mp (mem_filter.mp hy).1
      have hh : (u*y)%M=x := (mem_filter.mp hy).2
      have hm : 0<m := Nat.zero_lt_of_lt hr.1
      have hyMod : y≡r [MOD m] := quotient_mod_congruent mp hh hr.2
      have rr : y%m=r := Nat.mod_eq_of_modEq hyMod hr.1
      have yEq : r+m*(y/m)=y := by
        rw [← rr, Nat.add_comm]
        exact Nat.div_add_mod y m
      have mG : m*g=M := Nat.div_mul_cancel (Nat.gcd_dvd_left M u)
      have yi : y/m < g := (Nat.div_lt_iff_lt_mul hm).mpr (by
        rw [Nat.mul_comm g m, mG]
        exact h1)
      rw [← yEq]
      exact Finset.le_sup (f:=fun i=>lowProduct w (r+m*i)) (mem_range.mpr yi)
    · rfl

end RecordDigitBound

namespace LTS_A093811Tau

theorem primeExponentStep {p e:ℕ} (hp : 2≤p) (he : 5≤e) :
    (e+2)^4≤p*(e+1)^4 := by
  have h := Nat.pow_le_pow_left (show 6*(e+2)≤7*(e+1) by omega) 4
  rw [mul_pow, mul_pow] at h
  have h0 : (7:ℕ)^4≤6^4*p :=
    (by decide : (7:ℕ)^4≤6^4*2).trans (Nat.mul_le_mul_left _ hp)
  have h1 := h.trans (Nat.mul_le_mul_right ((e+1)^4) h0)
  rw [Nat.mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

theorem checkSixExponents {p a b:ℕ} (hp:2≤p)
    (base : ∀ e:Fin 6, a*(e.val+1)^4≤b*p^e.val) (e:ℕ) :
    a*(e+1)^4≤b*p^e := by
  induction e with
  | zero => exact base ⟨0,by decide⟩
  | succ e ih =>
    by_cases h:e+1<6
    · exact base ⟨e+1,h⟩
    · have hstep := Nat.mul_le_mul_left a (primeExponentStep hp (by omega : 5≤e))
      calc
        _ ≤ p*(a*(e+1)^4) := by simpa only [Nat.mul_left_comm] using hstep
        _ ≤ p*(b*p^e) := Nat.mul_le_mul_left p ih
        _ = _ := by rw [pow_succ']; ac_rfl

theorem local2 (e:ℕ) : 2*(e+1)^4≤81*2^e :=
  checkSixExponents (by decide) (by decide +kernel) e

theorem local3 (e:ℕ) : 27*(e+1)^4≤256*3^e :=
  checkSixExponents (by decide) (by decide +kernel) e

theorem local7 (e:ℕ) : 7*(e+1)^4≤16*7^e :=
  checkSixExponents (by decide) (by decide +kernel) e

theorem local11 (e:ℕ) : 11*(e+1)^4≤16*11^e :=
  checkSixExponents (by decide) (by decide +kernel) e

theorem local13 (e:ℕ) : 13*(e+1)^4≤16*13^e :=
  checkSixExponents (by decide) (by decide +kernel) e

theorem localLarge (p e:ℕ) (hp:16≤p) : (e+1)^4≤p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h : (e+2)^4≤(2*(e+1))^4 := Nat.pow_le_pow_left (by omega) 4
    rw [mul_pow] at h
    exact h.trans ((Nat.mul_le_mul hp ih).trans (by rw [pow_succ']))

theorem remainingSmallPrimes {p:ℕ} (hp:p.Prime) (not5:p≠5) (lt:p<17) :
    p=2 ∨ p=3 ∨ p=7 ∨ p=11 ∨ p=13 := by
  have chk : ∀ p : Fin 17, p.val.Prime → p.val≠5 →
      p.val=2 ∨ p.val=3 ∨ p.val=7 ∨ p.val=11 ∨ p.val=13 := by decide +kernel
  exact chk ⟨p,lt⟩ hp not5

end LTS_A093811Tau


namespace LTS_A093811Tau
open Finset

def specialPrimes : Finset ℕ := {2,3,7,11,13}

def tauNumLocal (onlyEven : Bool) (p : ℕ) : ℕ :=
  if p=2 then if onlyEven then 8 else 81
  else if p=3 then 256 else if p∈({7,11,13}:Finset ℕ) then 16 else 1

def tauDenLocal (onlyEven : Bool) (p : ℕ) : ℕ :=
  if p=2 then if onlyEven then 1 else 2
  else if p=3 then 27 else if p∈({7,11,13}:Finset ℕ) then p else 1

def tauNum (onlyEven : Bool) : ℕ :=
  (if onlyEven then 8 else 81)*256*16^3

def tauDen (onlyEven : Bool) : ℕ :=
  (if onlyEven then 1 else 2)*27*7*11*13

theorem localPrimeGate {p e : ℕ} (hp:p.Prime) (not5:p≠5)
    (b:Bool) (h2:p=2 → b=true → e=1) :
    tauDenLocal b p*(e+1)^4≤tauNumLocal b p*p^e := by
  by_cases pBig:17≤p
  · have e2:p≠2 := by omega
    have e3:p≠3 := by omega
    have e7:p≠7 := by omega
    have e11:p≠11 := by omega
    have e13:p≠13 := by omega
    simp [tauNumLocal,tauDenLocal,e2,e3,e7,e11,e13,localLarge p e (by omega : 16≤p)]
  · rcases remainingSmallPrimes hp not5 (by omega) with p2|p3|p7|p11|p13
    · subst p
      cases b
      · exact local2 e
      · rw [h2 rfl rfl]
        decide
    · subst p; exact local3 e
    · subst p; exact local7 e
    · subst p; exact local11 e
    · subst p; exact local13 e

theorem numDen_special {p:ℕ} (hx:p∉specialPrimes) (b:Bool) :
    tauNumLocal b p=1 ∧ tauDenLocal b p=1 := by
  simp only [specialPrimes,mem_insert,mem_singleton,not_or] at hx
  simp [tauNumLocal,tauDenLocal,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2]

theorem prime_in_special {p:ℕ} (hp:p∈specialPrimes) : p.Prime ∧ p≠5 := by
  simp only [specialPrimes,mem_insert,mem_singleton] at hp
  rcases hp with h|h|h|h|h <;> subst p <;> decide

theorem specialize_2_factorization {n:ℕ} (hn:n≠0) (hx:n%4=2) : n.factorization 2=1 := by
  have h2d : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h2 : 1≤n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp h2d
  have h4 : ¬(2:ℕ)^2∣n := by
    intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    change n%4=0 at hz
    omega
  have h2u : ¬2≤n.factorization 2 := fun h =>
    h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  omega

theorem tauFourth_bound {n:ℕ} (hn:n≠0) (h5:¬5∣n) (b:Bool)
    (h2:b=true → n%4=2) :
    tauDen b*n.divisors.card^4≤tauNum b*n := by
  let S := n.primeFactors ∪ specialPrimes
  have subL : n.primeFactors⊆S := Finset.subset_union_left
  have subR : specialPrimes⊆S := Finset.subset_union_right
  have factZero (p:ℕ) (hp:p∉n.primeFactors) : n.factorization p=0 :=
    Finsupp.notMem_support_iff.mp (by simpa using hp)
  have prodD : (∏ p∈S, tauDenLocal b p)=tauDen b := by
    rw [← Finset.prod_subset subR (fun p _ h=> (numDen_special h b).2)]
    cases b <;> decide +kernel
  have prodN : (∏ p∈S, tauNumLocal b p)=tauNum b := by
    rw [← Finset.prod_subset subR (fun p _ h=> (numDen_special h b).1)]
    cases b <;> decide +kernel
  have prodPow : (∏ p∈S, p^n.factorization p)=n := by
    rw [← Finset.prod_subset subL (fun p _ h=>by rw [factZero p h,pow_zero])]
    exact Nat.prod_factorization_pow_eq_self hn
  have prodCount : (∏ p∈S, (n.factorization p+1)^4)=n.divisors.card^4 := by
    rw [Finset.prod_pow,
      ← Finset.prod_subset subL (fun p _ h=>by rw [factZero p h,zero_add]),
      Nat.card_divisors hn]
  have f (p:ℕ) (hp:p∈S) : p.Prime ∧ p≠5 := by
    rcases Finset.mem_union.mp hp with hs|hs
    · exact ⟨Nat.prime_of_mem_primeFactors hs, fun he=>h5 (he ▸ Nat.dvd_of_mem_primeFactors hs)⟩
    · exact prime_in_special hs
  have hp : (∏ p∈S, tauDenLocal b p*(n.factorization p+1)^4) ≤
      (∏ p∈S, tauNumLocal b p*p^n.factorization p) := by
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨prime,hn5⟩ := f p hp
    exact localPrimeGate prime hn5 b (fun hp hb=>hp.symm ▸ specialize_2_factorization hn (h2 hb))
  simpa only [Finset.prod_mul_distrib,prodD,prodN,prodPow,prodCount] using hp

end LTS_A093811Tau

namespace LTS_A093811Tau
open Finset
open scoped Nat

theorem local5 (e:ℕ) : 25*(e+1)^4≤81*5^e :=
  checkSixExponents (by decide) (by decide +kernel) e

theorem pow5_mod4 (e:ℕ) : (5^e:ℕ)%4=1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod,ih]

theorem tauFourth_bound_with5 {n:ℕ} (hn:n≠0) (b:Bool)
    (h2:b=true → n%4=2) :
    (25*tauDen b)*n.divisors.card^4≤(81*tauNum b)*n := by
  let e := n.factorization 5
  let m := ordCompl[5] n
  have prime5 : (5:ℕ).Prime := by decide
  have eq : 5^e*m=n := Nat.ordProj_mul_ordCompl_eq_self n 5
  have mne : m≠0 := (Nat.ordCompl_pos 5 hn).ne'
  have cop : (5^e).Coprime m := (Nat.coprime_ordCompl prime5 hn).pow_left e
  have ht : n.divisors.card=(e+1)*m.divisors.card := by
    rw [←eq,cop.card_divisors_mul,Nat.divisors_prime_pow prime5,Finset.card_map,Finset.card_range]
  have hn5 : ¬5∣m := Nat.not_dvd_ordCompl prime5 hn
  have hm2 : b=true→m%4=2 := by
    intro ht
    have q := h2 ht
    rw [←eq,Nat.mul_mod,pow5_mod4,one_mul,Nat.mod_mod] at q
    exact q
  have h0 := tauFourth_bound mne hn5 b hm2
  have h5 := local5 e
  calc
    _ = (25*(e+1)^4)*(tauDen b*m.divisors.card^4) := by rw [ht,mul_pow]; ac_rfl
    _ ≤ (81*5^e)*(tauNum b*m) := Nat.mul_le_mul h5 h0
    _ = _ := by
      rw [←eq]
      ac_rfl

def gridTauNumerator (b2 b5:Bool) : ℕ := (if b5 then 1 else 81)*tauNum b2
def gridTauDenominator (b2 b5:Bool) : ℕ := (if b5 then 1 else 25)*tauDen b2

theorem gridTau_bound {n nMax T:ℕ} {b2 b5:Bool}
    (hn:n≠0) (hm:n≤nMax) (h2:b2=true→n%4=2) (h5:b5=true→¬5∣n)
    (gate:gridTauNumerator b2 b5*nMax < gridTauDenominator b2 b5*(T+1)^4) :
    n.divisors.card≤T := by
  have both : gridTauDenominator b2 b5*n.divisors.card^4 ≤ gridTauNumerator b2 b5*n := by
    cases b5
    · exact tauFourth_bound_with5 hn b2 h2
    · simpa only [gridTauDenominator,gridTauNumerator,if_true,one_mul] using
        tauFourth_bound hn (h5 rfl) b2 h2
  by_contra! hbad
  have h := Nat.mul_le_mul_left (gridTauDenominator b2 b5)
    (Nat.pow_le_pow_left (show T+1≤n.divisors.card by omega) 4)
  exact (not_lt_of_ge ((h.trans both).trans (Nat.mul_le_mul_left _ hm))) gate

end LTS_A093811Tau

namespace RecordDigitBound
open Finset LTS_A093811Padded

theorem divisor_tail_prefix_tau {n K J t p tau : ℕ}
    (room : t+J≤K) (head:n/10^(K-t)=p) (count:n.divisors.card≤tau) :
    (∑ d ∈ n.divisors with 10^J≤d, digitProd (n/d)) ≤
      tau * (digitRangeBound 0 p * 9^(K-t-J)) := by
  let B := n.divisors.filter (fun d => 10^J≤d)
  have hcard : B.card≤tau := (Finset.card_filter_le _ _).trans count
  change (∑ d ∈ B, digitProd (n/d)) ≤ tau * (digitRangeBound 0 p * 9^(K-t-J))
  calc
    _ ≤ ∑ d ∈ B, digitRangeBound 0 p * 9^(K-t-J) := by
      apply sum_le_sum
      intro d hd
      have jd := (mem_filter.mp hd).2
      have pm : 0<(10:ℕ)^(K-t-J) := Nat.pow_pos (by decide)
      have pd : 0<(10:ℕ)^J*10^(K-t-J) := Nat.mul_pos (Nat.pow_pos (by decide)) pm
      have le : (10:ℕ)^J*10^(K-t-J)≤d*10^(K-t-J) := Nat.mul_le_mul_right _ jd
      have q : (n/d)/10^(K-t-J) ≤ p := by
        rw [Nat.div_div_eq_div_mul,←head,show (10:ℕ)^(K-t)=10^J*10^(K-t-J) by rw [←pow_add,show J+(K-t-J)=K-t by omega]]
        exact Nat.div_le_div_left le pd
      exact (digitProd_suffix_bound _ _).trans
        (Nat.mul_le_mul_right _ (digitRangeBound_spec (Nat.zero_le _) q))
    _ = B.card*(digitRangeBound 0 p*9^(K-t-J)) := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

theorem prefix_tau_grid_band {n L K t J w p S tau : ℕ}
    (ts : 1≤t) (rl : t+(J-1)+w≤L) (rt : t+J≤L) (kl:L≤K)
    (lower : 10^(K-1)≤n) (head:n/10^(K-t)=p)
    (count:n.divisors.card≤tau) (raw:rawScoreW w p J (n%10^w)≤S)
    (gate:S*9^(L-(t+(J-1)+w)) + tau*(digitRangeBound 0 p*9^(L-t-J)) <
      p*10^(L-t)) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have s := raw_sum_bound_w (w:=w) ts (rl.trans kl) lower head
  have s' := s.trans (Nat.mul_le_mul_right _ raw)
  have big := divisor_tail_prefix_tau (rt.trans kl) head count
  have split :
      (∑ d ∈ n.divisors with d<10^J, digitProd (n/d)) +
        (∑ d ∈ n.divisors with 10^J≤d, digitProd (n/d)) =
      ∑ d ∈ n.divisors, digitProd (n/d) := by
    simpa only [not_lt] using
      (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d<10^J)
        (fun d => digitProd (n/d)))
  have G : (∑ d ∈ n.divisors,digitProd (n/d)) ≤
      (S*9^(L-(t+(J-1)+w)) + tau*(digitRangeBound 0 p*9^(L-t-J)))*9^(K-L) := by
    rw [←split]
    apply (Nat.add_le_add s' big).trans
    rw [show K-(t+(J-1)+w)=L-(t+(J-1)+w)+(K-L) by omega,
      show K-t-J=L-t-J+(K-L) by omega, pow_add,pow_add]
    simp only [add_mul,Nat.mul_assoc,le_refl]

  have G' := Nat.mul_lt_mul_of_pos_right gate
    (Nat.pow_pos (by decide : 0<(9:ℕ)) : 0<9^(K-L))
  have up : (p*10^(L-t))*9^(K-L) ≤ n := by
    have pow := Nat.pow_le_pow_left (by decide : (9:ℕ)≤10) (K-L)
    apply (Nat.mul_le_mul_left _ pow).trans
    rw [Nat.mul_assoc,←pow_add,show L-t+(K-L)=K-t by omega,←head]
    exact Nat.div_mul_le_self _ _
  exact G.trans_lt (G'.trans_le up)

end RecordDigitBound

namespace RecordDigitBound
open Finset

def sumRangeNat (f:ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => sumRangeNat f n+f n

theorem sumRangeNat_eq (f:ℕ→ℕ) (n:ℕ) :
    sumRangeNat f n=∑ i∈range n,f i := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ n ih => rw [sumRangeNat, Finset.sum_range_succ, ih]

def sumIcoNat (a b:ℕ) (f:ℕ→ℕ) : ℕ := sumRangeNat (fun i=>f (a+i)) (b-a)

theorem sumIcoNat_eq (f:ℕ→ℕ) (a b:ℕ) :
    sumIcoNat a b f = ∑ i∈Ico a b,f i := by
  rw [sumIcoNat,sumRangeNat_eq,Finset.sum_Ico_eq_sum_range]

def fastRaw (p J k w lo : ℕ) (z : ℕ→ℕ) : ℕ :=
  let cq := coarseHead p k
  let low := sumRangeNat (fun j =>
    if j<lo then sumIcoNat (10^j) (10^(j+1)) (fun d=>headWeightW p (k+w) d*z (d%(10^w)))
    else sumIcoNat (10^k) (10^(k+1)) (fun e =>
      let c := 10^(j-k)
      let i := e%(10^(w-(j-k)))
      cq e * sumIcoNat (i*c) ((i+1)*c) z) * 9^(k+w-1-j)) (k+w)
  low * 9^(J-(k+w)) +
    (sumIcoNat (10^k) (10^(k+1)) cq*geomMix (J-(k+w)))*sumRangeNat z (10^w)

theorem fastRaw_eq (p J k w lo : ℕ) (z : ℕ→ℕ) :
    fastRaw p J k w lo z = sparseRawCap p J k w lo z := by
  simp [fastRaw,sparseRawCap,sparseCoreDot,suffixBlockMass,coarseTotal,sumRangeNat_eq,sumIcoNat_eq]

end RecordDigitBound

namespace RecordDigitBound
open Finset

def zpack (M B : ℕ) (z : ℕ→ℕ) : ℕ := sumRangeNat (fun j=>z j*B^j) M
def hpack (M B : ℕ) (h : ℕ→ℕ) : ℕ := sumRangeNat (fun i=>h i*B^(M-1-i)) M

theorem dot_eq_unpack {M B : ℕ} (hm:2≤M) (hb:1<B) (h z:ℕ→ℕ)
    (carry:(∑ i∈range M,h i)*(∑ j∈range M,z j)<B) :
    (hpack M B h*zpack M B z)/B^(M-1)%B = ∑ i∈range M,h i*z i := by
  let R := range M
  let C := ∑ i∈R,h i*z i
  let W := fun i j=> h i*z j
  let F := fun i j=> W i j*B^(M-1-i+j)
  let A := fun i j=> if j<i then F i j else 0
  let D := fun i j=> if j=i then W i j else 0
  let U := fun i j=> if i<j then W i j*B^(j-i-1) else 0
  let L := ∑ i∈R,∑ j∈R,A i j
  let H := ∑ i∈R,∑ j∈R,U i j
  have split (i j:ℕ) (hi:i∈R) :
      F i j = A i j+(B^(M-1)*D i j+B^M*U i j) := by
    have hi' := mem_range.mp hi
    rcases lt_trichotomy j i with lt|eq|gt
    · simp [A,D,U,lt,ne_of_lt lt,Nat.not_lt_of_ge lt.le]
    · subst j
      simp [F,A,D,U,show M-1-i+i=M-1 by omega, Nat.mul_comm]
    · simp only [A,D,U,if_neg (Nat.not_lt_of_ge gt.le),if_neg (ne_of_gt gt),
          if_pos gt,zero_add,mul_zero]
      change W i j*B^(M-1-i+j)= B^M*(W i j*B^(j-i-1))
      rw [show M-1-i+j=M+(j-i-1) by omega,pow_add]
      ac_rfl
  have sumW : (∑ i∈R,∑ j∈R,W i j)=(∑ i∈R,h i)*(∑ j∈R,z j) := by
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [W,Finset.mul_sum]
  have small : L<B^(M-1) := by
    have bd : L≤(∑ i∈R,∑ j∈R,W i j)*B^(M-2) := by
      unfold L
      simp only [Finset.sum_mul]
      apply sum_le_sum; intro i hi
      apply sum_le_sum; intro j hj
      by_cases hj':j<i
      · simp only [A,if_pos hj',F]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by
          have hx := mem_range.mp hi
          omega))
      · simp [A,hj']
    exact bd.trans_lt ((Nat.mul_lt_mul_of_pos_right (sumW ▸ carry)
      (Nat.pow_pos (by omega : 0<B) : 0<B^(M-2))).trans_le (by
        rw [←pow_succ',show M-2+1=M-1 by omega]))
  have diag : (∑ i∈R,∑ j∈R,D i j)=C := by
    unfold C
    apply sum_congr rfl
    intro i hi
    simp [D,hi,W]
  have cBound : C<B := by
    apply LT.lt.trans_le' carry
    rw [←sumW,←diag]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    by_cases eq:j=i <;> simp [D,eq]
  have eq : hpack M B h*zpack M B z = L+(B^(M-1)*C+B^M*H) := by
    unfold hpack zpack
    rw [sumRangeNat_eq,sumRangeNat_eq]
    change (∑ i∈R,h i*B^(M-1-i))*(∑ j∈R,z j*B^j)=_
    rw [Finset.sum_mul]
    calc
      _ = ∑ i∈R,∑ j∈R,F i j := by
        apply sum_congr rfl; intro i hi
        rw [Finset.mul_sum]
        apply sum_congr rfl; intro j hj
        simp only [F,W,pow_add]
        ac_rfl
      _ = _ := by
        trans ∑ i∈R,∑ j∈R,(A i j+(B^(M-1)*D i j+B^M*U i j))
        · apply sum_congr rfl; intro i hi
          apply sum_congr rfl; intro j hj
          exact split i j hi
        · simp only [Finset.sum_add_distrib,←Finset.mul_sum,L,H,diag]
  have bpos : 0<B^(M-1) := Nat.pow_pos (by omega)
  have e : B^M=B^(M-1)*B := by rw [←pow_succ,show M-1+1=M by omega]
  rw [eq,e,Nat.mul_assoc,←Nat.mul_add,Nat.add_mul_div_left _ _ bpos,
      Nat.div_eq_of_lt small,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cBound]

end RecordDigitBound

namespace RecordDigitBound
open Finset

def histogramCoeff (p J k w lo u : ℕ) : ℕ :=
  coreColumn p k w lo u*9^(J-(k+w)) + coarseTotal p k*geomMix (J-(k+w))

theorem fastRaw_linear {p J k w lo:ℕ} (hl:k≤lo) (z:ℕ→ℕ) :
    fastRaw p J k w lo z =
      ∑ u∈range (10^w),histogramCoeff p J k w lo u*z u := by
  rw [fastRaw_eq]
  unfold sparseRawCap
  rw [←sparseCoreDot_eq hl]
  unfold histogramCoeff coarseCoreDot
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  rw [Nat.add_mul]
  ac_rfl

theorem packed_fastRaw {p J k w lo B:ℕ} (hl:k≤lo) (hw:2≤10^w) (hb:1<B)
    (z:ℕ→ℕ) (carry:fastRaw p J k w lo (fun _=>1)*sumRangeNat z (10^w)<B) :
    (fastRaw p J k w lo (fun i=>B^(10^w-1-i))*zpack (10^w) B z)/B^(10^w-1)%B =
      fastRaw p J k w lo z := by
  let H := histogramCoeff p J k w lo
  have carry' : (∑ i∈range (10^w),H i)*(∑ j∈range (10^w),z j)<B := by
    simpa only [fastRaw_linear hl, sumRangeNat_eq,mul_one,H] using carry
  rw [fastRaw_linear hl,fastRaw_linear hl]
  simpa only [hpack,sumRangeNat_eq,H] using dot_eq_unpack hw hb H z carry'

end RecordDigitBound

namespace LTS_A093811Tau

def chooseTau (nMax:ℕ) (b2 b5:Bool) : ℕ :=
  Nat.sqrt (Nat.sqrt (gridTauNumerator b2 b5*nMax/gridTauDenominator b2 b5))

theorem chooseTau_gate (nMax:ℕ) (b2 b5:Bool) :
    gridTauNumerator b2 b5*nMax < gridTauDenominator b2 b5*(chooseTau nMax b2 b5+1)^4 := by
  have denPos : 0<gridTauDenominator b2 b5 := by
    cases b2 <;> cases b5 <;> decide
  let m := gridTauNumerator b2 b5*nMax/gridTauDenominator b2 b5
  have m1 : m.sqrt < (chooseTau nMax b2 b5+1)^2 :=
    Nat.lt_succ_sqrt' m.sqrt
  have m2 : m < ((chooseTau nMax b2 b5+1)^2)^2 := Nat.sqrt_lt'.mp m1
  rw [←pow_mul] at m2
  simpa only [m, show 2*2=(4:ℕ) by decide, Nat.mul_comm] using
    (Nat.div_lt_iff_lt_mul denPos).mp m2

end LTS_A093811Tau

namespace RecordDigitBound
open Finset LTS_A093811Padded LTS_A093811Tau

def allUpto (f:ℕ→Bool) : ℕ→Bool
  | 0=>true
  | x+1=>f x && allUpto f x

theorem allUpto_spec {f:ℕ→Bool} {N x:ℕ} (C:allUpto f N=true) (hx:x<N) : f x=true := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [allUpto,Bool.and_eq_true] at C
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with lt|eq
    · exact ih C.2 lt
    · simpa only [eq] using C.1

def bandBase : ℕ := 2^64
def lowCap (x:ℕ) : ℕ→ℕ := compactSuffixCap 2 x
def lowMass (x:ℕ) : ℕ := sumRangeNat (lowCap x) 100
def lowPack (x:ℕ) : ℕ := zpack 100 bandBase (lowCap x)
def bandUpper (U p:ℕ) : ℕ := (p+1)*10^(U-3)
def bandTau (U p x:ℕ) : ℕ := chooseTau (bandUpper U p) (x%4==2) (x%5!=0)
def bandHigh (J k p : ℕ) : ℕ := fastRaw p J k 2 (k+1) (fun i=>bandBase^(99-i))
def bandMass (J k p : ℕ) : ℕ := fastRaw p J k 2 (k+1) (fun _=>1)
def bandValue (H Z:ℕ) : ℕ := (H*Z)/bandBase^99%bandBase

def bandRow (L U J k p : ℕ) : Bool :=
  let h := bandHigh J k p
  let m := bandMass J k p
  let scale := 9^(L-(J+4))
  let tscale := digitRangeBound 0 p*9^(L-3-J)
  let lower := p*10^(L-3)
  allUpto (fun x=>decide (m*lowMass x<bandBase) &&
    decide (bandValue h (lowPack x)*scale+bandTau U p x*tscale<lower)) 100

theorem bandRow_sound {L U J k p n K:ℕ}
    (hL:J+4≤L) (hJ:k+2≤J) (hP:3≤K) (hLK:L≤K) (hK:K≤U)
    (lower:10^(K-1)≤n) (head:n/10^(K-3)=p)
    (gate:bandRow L U J k p=true) :
    (∑ d∈n.divisors,digitProd (n/d))<n := by
  let x := n%100
  have xlt : x<100 := Nat.mod_lt _ (by decide)
  have fx := allUpto_spec gate xlt
  simp only [Bool.and_eq_true,decide_eq_true_eq] at fx
  have C := packed_fastRaw (p:=p) (J:=J) (k:=k) (w:=2) (lo:=k+1) (B:=bandBase)
    (by omega) (by decide) (by decide) (lowCap x) fx.1
  have hb : bandValue (bandHigh J k p) (lowPack x) = fastRaw p J k 2 (k+1) (lowCap x) := C
  have Npos : n≠0 := ((Nat.pow_pos (by decide : (0:ℕ)<10)).trans_le lower).ne'
  have nUB : n≤bandUpper U p := by
    have bpos : 0<(10:ℕ)^(K-3) := Nat.pow_pos (by decide)
    have b1 := (Nat.div_lt_iff_lt_mul bpos).mp (show n/10^(K-3)<p+1 by omega)
    exact b1.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have b2 : (x%4==2)=true → n%4=2 := by
    intro hh
    have h := beq_iff_eq.mp hh
    rwa [Nat.mod_mod_of_dvd _ (by decide:4∣100)] at h
  have b5 : (x%5!=0)=true → ¬5∣n := by
    intro hh hd
    have h : x%5=n%5 := Nat.mod_mod_of_dvd _ (by decide:5∣100)
    rw [h,Nat.mod_eq_zero_of_dvd hd] at hh
    contradiction
  have tc : n.divisors.card≤bandTau U p x :=
    gridTau_bound Npos nUB b2 b5 (chooseTau_gate _ _ _)
  have cap : rawScoreW 2 p J (n%10^2)≤fastRaw p J k 2 (k+1) (lowCap x) := by
    rw [fastRaw_eq]
    exact rawScore_sparse_upper hJ (by omega) (lowCap x) (fun u _=>compactSuffixCap_upper 2 x u)
  apply prefix_tau_grid_band (L:=L) (t:=3) (ts:=by decide) (rl:=by omega) (rt:=by omega)
    hLK lower head tc cap
  rw [←hb]
  rw [show 3+(J-1)+2=J+4 by omega]
  exact fx.2

end RecordDigitBound


namespace RecordDigitBoundGrouped

open Finset RecordDigitBound LTS_A093811Padded

def coarseHead (lo hi k e : ℕ) : ℕ :=
  digitRangeBound (lo*10^k/(e+1)) (((hi+1)*10^k-1)/e)

def lowHead (lo hi J d:ℕ) : ℕ :=
  let j := Nat.log 10 d
  digitRangeBound (lo*10^j/d) (((hi+1)*10^j-1)/d) * 9^(J-1-j)

theorem endpoints_nested {lo p hi j d:ℕ} (l:lo≤p) (h:p≤hi) :
    lo*10^j/d ≤ p*10^j/d ∧ ((p+1)*10^j-1)/d ≤ ((hi+1)*10^j-1)/d := by
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right _ l),
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right h 1)) _)⟩

theorem endpoints_inside {lo p hi j d:ℕ} (l:lo≤p) (h:p≤hi) :
    let A:=lo*10^j/d
    let B:=((hi+1)*10^j-1)/d
    let a:=p*10^j/d
    let b:=((p+1)*10^j-1)/d
    A≤a ∧ a≤b ∧ b≤B := by
  obtain ⟨l,h⟩ := endpoints_nested (j:=j) (d:=d) l h
  refine ⟨l,?_,h⟩
  apply Nat.div_le_div_right
  have pos : (0:ℕ)<10^j := Nat.pow_pos (by decide)
  rw [Nat.add_mul,one_mul]
  omega

theorem head_low {lo p hi J d:ℕ} (l:lo≤p) (h:p≤hi) :
    headWeightW p J d≤lowHead lo hi J d := by
  obtain ⟨a,b,c⟩ := endpoints_inside (j:=Nat.log 10 d) (d:=d) l h
  unfold headWeightW nodeHead lowHead
  apply Nat.mul_le_mul_right
  exact max_le (digitRangeBound_spec a (b.trans c)) (digitRangeBound_spec (a.trans b) c)

theorem head_coarse {lo p hi J j k d e : ℕ} (l:lo≤p) (h:p≤hi)
    (kj:k≤j) (hd:d∈Ico (10^j) (10^(j+1))) (he:0<e) (hq:d/10^(j-k)=e) :
    headWeightW p J d≤coarseHead lo hi k e*9^(J-1-j) := by
  let c := (10:ℕ)^(j-k)
  let A := lo*10^j
  let B := (hi+1)*10^j-1
  have hc : 0<c := Nat.pow_pos (by decide)
  have hpow : (10:ℕ)^j=10^k*c := by rw [←pow_add,Nat.add_sub_cancel' kj]
  have AQ : A/c=lo*10^k := by
    unfold A
    rw [hpow,←Nat.mul_assoc,Nat.mul_div_cancel _ hc]
  have BQ : B/c=(hi+1)*10^k-1 := by
    unfold B
    rw [hpow,←Nat.mul_assoc,pred_mul_div (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) hc]
  have b1 := scaledQuotBounds (A:=A) hc he hq
  have b2 := scaledQuotBounds (A:=B) hc he hq
  have nlog : Nat.log 10 d=j := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  unfold headWeightW nodeHead
  rw [nlog]
  apply Nat.mul_le_mul_right
  unfold coarseHead
  rw [←AQ,←BQ]
  obtain ⟨x,y,z⟩ := endpoints_inside (j:=j) (d:=d) l h
  exact max_le (digitRangeBound_spec (b1.1.trans x) (y.trans (z.trans b2.2)))
    (digitRangeBound_spec (b1.1.trans (x.trans y)) (z.trans b2.2))

theorem decade_hist_coarsen {lo p hi J j k M u:ℕ} (l:lo≤p) (h:p≤hi) (kj:k≤j) (hm:0<M) (hu:u<M) :
    (∑ d∈Ico (10^j) (10^(j+1)) with d%M=u,headWeightW p J d)
      ≤ (∑ e∈Ico (10^k) (10^(k+1)), blockCount M u (10^(j-k)) e * coarseHead lo hi k e) *
        9^(J-1-j) := by
  let c := (10:ℕ)^(j-k)
  let D := (Ico (10^j) (10^(j+1))).filter fun d=>d%M=u
  let E := Ico (10^k) (10^(k+1))
  have hc : 0<c := Nat.pow_pos (by decide)
  have maps : ∀ d∈D,d/c∈E :=
    fun d hd => decade_projection_range kj (mem_filter.mp hd).1
  have hepos : ∀ e∈E, 0<e :=
    fun e he=>(Nat.pow_pos (by decide : 0<(10:ℕ))).trans_le (mem_Ico.mp he).1
  let ff := fun e => (D.filter fun d=>d/c=e)
  have sub : ∀ e∈E, ff e⊆(Ico (e*c) ((e+1)*c)).filter (fun d=>d%M=u) := by
    intro e he d hd
    obtain ⟨hd,hq⟩ := mem_filter.mp hd
    obtain ⟨_,hm⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hc).mp (by rw [hq]),
      (Nat.div_lt_iff_lt_mul hc).mp (by omega)⟩,hm⟩
  have hdcard : ∀ e∈E, (ff e).card≤blockCount M u c e := by
    intro e he
    apply (Finset.card_le_card (sub e he)).trans
    have hc' : e*c≤(e+1)*c := Nat.mul_le_mul_right c (Nat.le_succ _)
    exact (residue_Ico_card hm hu hc').le
  change (∑ d∈D,headWeightW p J d) ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to maps (headWeightW p J),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  change (∑ d∈ff e,headWeightW p J d)≤_
  calc
    _ ≤ ∑ d∈ff e, coarseHead lo hi k e*9^(J-1-j) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨ha,hq⟩ := mem_filter.mp hd
      exact head_coarse l h kj (mem_filter.mp ha).1 (hepos e he) hq
    _ = (ff e).card*(coarseHead lo hi k e*9^(J-1-j)) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (hdcard e he)

def coarseTotal (lo hi k:ℕ) : ℕ := ∑ e∈Ico (10^k) (10^(k+1)),coarseHead lo hi k e

def coarseColumn (lo hi k a w u:ℕ) : ℕ :=
  if w≤a then (10^(a-w))*coarseTotal lo hi k
  else (∑ e∈Ico (10^k) (10^(k+1)) with e%(10^(w-a))=u/(10^a),coarseHead lo hi k e)

theorem coarseColumn_eq {lo hi k a w u:ℕ} (hu:u<10^w) :
    (∑ e∈Ico (10^k) (10^(k+1)),blockCount (10^w) u (10^a) e*coarseHead lo hi k e)
      =coarseColumn lo hi k a w u := by
  unfold coarseColumn
  split
  · rename_i h
    unfold coarseTotal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have pow : (10:ℕ)^a=10^w*10^(a-w) := by rw [←pow_add,Nat.add_sub_of_le h]
    rw [pow,blockCount_uniform (Nat.pow_pos (by decide))]
  · rename_i h
    have pow : (10:ℕ)^w=10^a*10^(w-a) := by rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    have u' : u<10^a*10^(w-a) := pow ▸ hu
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    rw [pow,blockCount_short (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) u']
    split <;> simp_all

theorem decade_hist_pow_coarse {lo p hi J j k w u:ℕ} (l:lo≤p) (h:p≤hi) (kj:k≤j) (hu:u<10^w) :
    (∑ d∈Ico (10^j) (10^(j+1)) with d%(10^w)=u,headWeightW p J d)
       ≤coarseColumn lo hi k (j-k) w u*9^(J-1-j) := by
  have hh := decade_hist_coarsen (p:=p) (J:=J) l h kj (Nat.pow_pos (by decide)) hu
  rwa [coarseColumn_eq hu] at hh

end RecordDigitBoundGrouped

namespace RecordDigitBoundGrouped
open Finset RecordDigitBound LTS_A093811Padded

def decadeLow (l h J w u j : ℕ) : ℕ :=
  ∑ d∈Ico (10^j) (10^(j+1)) with d%(10^w)=u,lowHead l h J d

def coreColumn (l h k w cut u : ℕ) : ℕ :=
  ∑ j∈range (k+w),
    if j<cut then decadeLow l h (k+w) w u j
    else coarseColumn l h k (j-k) w u *9^(k+w-1-j)

theorem core_sum_bound {l p h k w cut u : ℕ} (lP:l≤p) (hP:p≤h) (hlo:k≤cut) (hu:u<10^w) :
    (∑ j∈range (k+w),decadeColumn p (k+w) w u j) ≤ coreColumn l h k w cut u := by
  unfold coreColumn
  apply Finset.sum_le_sum
  intro j hj
  split
  · unfold decadeColumn decadeLow
    exact sum_le_sum (fun d hd => head_low lP hP)
  · rename_i h
    exact decade_hist_pow_coarse lP hP (hlo.trans (Nat.le_of_not_gt h)) hu

theorem hist_fast_coarse {l p h J k w cut u : ℕ} (lP:l≤p) (hP:p≤h) (hw:k+w≤J) (hl:k≤cut) (hu:u<10^w) :
    (∑ d∈Ico 1 (10^J) with d%(10^w)=u, headWeightW p J d) ≤
      coreColumn l h k w cut u*9^(J-(k+w)) + coarseTotal l h k*geomMix (J-(k+w)) := by
  let J0:=k+w
  let L:=J-J0
  have hJL : J0+L=J := Nat.add_sub_of_le hw
  have dec := decade_hist_decompose p J (10^w) u
  change _=∑ j∈range J,decadeColumn p J w u j at dec
  have sim : (∑ j∈range J,decadeColumn p J w u j)=
      (∑ j∈range J0,decadeColumn p (J0+L) w u j) +
      (∑ j∈range L,decadeColumn p (J0+L) w u (J0+j)) := by
    rw [←hJL,Finset.sum_range_add]
  rw [dec,sim]
  have hA : (∑ j∈range J0,decadeColumn p (J0+L) w u j)≤
      coreColumn l h k w cut u*9^L := by
    have eq : (∑ j∈range J0,decadeColumn p (J0+L) w u j)=
      (∑ j∈range J0,decadeColumn p J0 w u j)*9^L := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simpa only [Nat.add_sub_cancel_left] using
        decadeColumn_extend (p:=p) (J:=J0+L) (J0:=J0) (w:=w) (u:=u)
          (Nat.le_add_right _ _) (mem_range.mp hj)
    rw [eq]
    exact Nat.mul_le_mul_right _ (core_sum_bound lP hP hl hu)
  have hB : (∑ j∈range L,decadeColumn p (J0+L) w u (J0+j))≤coarseTotal l h k*geomMix L := by
    unfold geomMix
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : k≤J0+j := by dsimp [J0]; omega
    have bnd := decade_hist_pow_coarse (p:=p) (J:=J0+L) (j:=J0+j) lP hP hjk hu
    change decadeColumn p (J0+L) w u (J0+j) ≤ _ at bnd
    apply bnd.trans
    have hgap : J0+j-k=w+j := by dsimp [J0]; omega
    have hexp : J0+L-1-(J0+j)=L-1-j := by omega
    rw [hgap,hexp,coarseColumn,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    apply le_of_eq
    ac_rfl
  change _≤coreColumn l h k w cut u*9^L+coarseTotal l h k*geomMix L
  exact Nat.add_le_add hA hB


def sparseCoreDot (l h k w cut:ℕ) (z:ℕ→ℕ) : ℕ :=
  ∑ j∈range (k+w),
    if j<cut then ∑ d∈Ico (10^j) (10^(j+1)),lowHead l h (k+w) d*z (d%(10^w))
    else (∑ e∈Ico (10^k) (10^(k+1)),
      coarseHead l h k e * suffixBlockMass z (10^(j-k)) (e%(10^(w-(j-k))))) *
        9^(k+w-1-j)

theorem weighted_coarseColumn_sum {l h k a w : ℕ} (ha:a<w) (z:ℕ→ℕ) :
    (∑ u∈range (10^w),coarseColumn l h k a w u*z u) =
      ∑ e∈Ico (10^k) (10^(k+1)),
        coarseHead l h k e*suffixBlockMass z (10^a) (e%(10^(w-a))) := by
  let c := (10:ℕ)^a
  let B := (10:ℕ)^(w-a)
  let E := Ico (10^k) (10^(k+1))
  have hM : (10:ℕ)^w=c*B := by dsimp [c, B]; rw [←pow_add,Nat.add_sub_of_le ha.le]
  have hc : 0<c := Nat.pow_pos (by decide)
  have hB : 0<B := Nat.pow_pos (by decide)
  rw [hM]
  simp only [coarseColumn,if_neg (Nat.not_le_of_gt ha)]
  change (∑ u∈range (c*B), (∑ e∈E with e%B=u/c,coarseHead l h k e)*z u)=_
  simp_rw [Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  unfold suffixBlockMass
  change (∑ u∈range (c*B),(if e%B=u/c then coarseHead l h k e else 0)*z u)=
    coarseHead l h k e*(∑ u∈Ico ((e%B)*c) ((e%B+1)*c),z u)
  rw [←filter_range_quotient hc (Nat.mod_lt e hB),Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases eq:e%B=u/c
  · simp only [if_pos eq,if_pos eq.symm]
  · simp only [if_neg eq,if_neg (Ne.symm eq),zero_mul,mul_zero]

theorem sparseCoreDot_eq {l h k w cut : ℕ} (hl:k≤cut) (z:ℕ→ℕ) :
    (∑ u∈range (10^w),coreColumn l h k w cut u*z u)=sparseCoreDot l h k w cut z := by
  unfold coreColumn sparseCoreDot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases mode:j<cut
  · simp only [mode,if_true,decadeLow]
    have maps : ∀ d∈Ico (10^j) (10^(j+1)),d%(10^w)∈range (10^w) :=
      fun d _=>mem_range.mpr (Nat.mod_lt d (Nat.pow_pos (by decide)))
    rw [←Finset.sum_fiberwise_of_maps_to maps
      (fun d=>lowHead l h (k+w) d*z (d%(10^w)))]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [(mem_filter.mp hd).2]
  · simp only [mode,if_false]
    have ja : j-k<w := by
      have v := mem_range.mp hj
      have jl : cut≤j := Nat.le_of_not_gt mode
      omega
    calc
      _ = (∑ u∈range (10^w),coarseColumn l h k (j-k) w u*z u)*9^(k+w-1-j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u hu
        ac_rfl
      _ = _ := by rw [weighted_coarseColumn_sum ja,Finset.sum_mul]

def sparseRawCap (l h J k w cut : ℕ) (z : ℕ→ℕ) : ℕ :=
  sparseCoreDot l h k w cut z*9^(J-(k+w)) +
    (coarseTotal l h k*geomMix (J-(k+w)))*(∑ u∈range (10^w),z u)


def fastRaw (l h J k w cut : ℕ) (z : ℕ→ℕ) : ℕ :=
  let cq := coarseHead l h k
  let low := sumRangeNat (fun j =>
    if j<cut then sumIcoNat (10^j) (10^(j+1)) (fun d=>lowHead l h (k+w) d*z (d%(10^w)))
    else sumIcoNat (10^k) (10^(k+1)) (fun e =>
      let c := 10^(j-k)
      let i := e%(10^(w-(j-k)))
      cq e * sumIcoNat (i*c) ((i+1)*c) z) * 9^(k+w-1-j)) (k+w)
  low * 9^(J-(k+w)) +
    (sumIcoNat (10^k) (10^(k+1)) cq*geomMix (J-(k+w)))*sumRangeNat z (10^w)

theorem fastRaw_eq (l h J k w cut : ℕ) (z : ℕ→ℕ) :
    fastRaw l h J k w cut z = sparseRawCap l h J k w cut z := by
  simp [fastRaw,sparseRawCap,sparseCoreDot,suffixBlockMass,coarseTotal,sumRangeNat_eq,sumIcoNat_eq]

def histogramCoeff (l h J k w cut u:ℕ) : ℕ :=
  coreColumn l h k w cut u*9^(J-(k+w))+coarseTotal l h k*geomMix (J-(k+w))

theorem fastRaw_linear {l h J k w cut :ℕ} (hl:k≤cut) (z:ℕ→ℕ) :
    fastRaw l h J k w cut z = ∑ u∈range (10^w),histogramCoeff l h J k w cut u*z u := by
  rw [fastRaw_eq]
  unfold sparseRawCap histogramCoeff
  rw [←sparseCoreDot_eq hl,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  rw [Nat.add_mul]
  ac_rfl

theorem raw_le_grouped {l p h J k w cut x:ℕ} (lP:l≤p) (hP:p≤h)
    (hw:k+w≤J) (hl:k≤cut) (z:ℕ→ℕ) (hz:∀u<10^w,suffixCapW w x u≤z u) :
    rawScoreW w p J x≤fastRaw l h J k w cut z := by
  rw [rawScore_coarseFiber,fastRaw_linear hl]
  apply sum_le_sum
  intro u hu
  exact Nat.mul_le_mul (hist_fast_coarse lP hP hw hl (mem_range.mp hu)) (hz u (mem_range.mp hu))

end RecordDigitBoundGrouped

namespace RecordDigitBoundGrouped
open Finset RecordDigitBound LTS_A093811Padded LTS_A093811Tau
theorem divisor_tail_prefix_tau {n K J t p hi tau : ℕ}
    (room : t+J≤K) (head:n/10^(K-t)=p) (pHi:p≤hi) (count:n.divisors.card≤tau) :
    (∑ d ∈ n.divisors with 10^J≤d, digitProd (n/d)) ≤
      tau * (digitRangeBound 0 hi * 9^(K-t-J)) := by
  let B := n.divisors.filter (fun d => 10^J≤d)
  have hcard : B.card≤tau := (Finset.card_filter_le _ _).trans count
  change (∑ d ∈ B, digitProd (n/d)) ≤ tau * (digitRangeBound 0 hi * 9^(K-t-J))
  calc
    _ ≤ ∑ d ∈ B, digitRangeBound 0 hi * 9^(K-t-J) := by
      apply sum_le_sum
      intro d hd
      have jd := (mem_filter.mp hd).2
      have pm : 0<(10:ℕ)^(K-t-J) := Nat.pow_pos (by decide)
      have pd : 0<(10:ℕ)^J*10^(K-t-J) := Nat.mul_pos (Nat.pow_pos (by decide)) pm
      have le : (10:ℕ)^J*10^(K-t-J)≤d*10^(K-t-J) := Nat.mul_le_mul_right _ jd
      have q : (n/d)/10^(K-t-J) ≤ hi := by
        apply LE.le.trans _ pHi
        rw [Nat.div_div_eq_div_mul,←head,show (10:ℕ)^(K-t)=10^J*10^(K-t-J) by rw [←pow_add,show J+(K-t-J)=K-t by omega]]
        exact Nat.div_le_div_left le pd
      exact (digitProd_suffix_bound _ _).trans
        (Nat.mul_le_mul_right _ (digitRangeBound_spec (Nat.zero_le _) q))
    _ = B.card*(digitRangeBound 0 hi*9^(K-t-J)) := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

theorem prefix_tau_grid_band {n L K t J w li p hi S tau : ℕ}
    (ts : 1≤t) (rl : t+(J-1)+w≤L) (rt : t+J≤L) (kl:L≤K)
    (lower : 10^(K-1)≤n) (head:n/10^(K-t)=p) (pLo:li≤p) (pHi:p≤hi)
    (count:n.divisors.card≤tau) (raw:rawScoreW w p J (n%10^w)≤S)
    (gate:S*9^(L-(t+(J-1)+w)) + tau*(digitRangeBound 0 hi*9^(L-t-J)) <
      li*10^(L-t)) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  have s := raw_sum_bound_w (w:=w) ts (rl.trans kl) lower head
  have s' := s.trans (Nat.mul_le_mul_right _ raw)
  have big := divisor_tail_prefix_tau (rt.trans kl) head pHi count
  have split :
      (∑ d ∈ n.divisors with d<10^J, digitProd (n/d)) +
        (∑ d ∈ n.divisors with 10^J≤d, digitProd (n/d)) =
      ∑ d ∈ n.divisors, digitProd (n/d) := by
    simpa only [not_lt] using
      (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d<10^J)
        (fun d => digitProd (n/d)))
  have G : (∑ d ∈ n.divisors,digitProd (n/d)) ≤
      (S*9^(L-(t+(J-1)+w)) + tau*(digitRangeBound 0 hi*9^(L-t-J)))*9^(K-L) := by
    rw [←split]
    apply (Nat.add_le_add s' big).trans
    rw [show K-(t+(J-1)+w)=L-(t+(J-1)+w)+(K-L) by omega,
      show K-t-J=L-t-J+(K-L) by omega, pow_add,pow_add]
    simp only [add_mul,Nat.mul_assoc,le_refl]

  have G' := Nat.mul_lt_mul_of_pos_right gate
    (Nat.pow_pos (by decide : 0<(9:ℕ)) : 0<9^(K-L))
  have up : (li*10^(L-t))*9^(K-L) ≤ n := by
    have pow := Nat.pow_le_pow_left (by decide : (9:ℕ)≤10) (K-L)
    apply (Nat.mul_le_mul_left _ pow).trans
    rw [Nat.mul_assoc,←pow_add,show L-t+(K-L)=K-t by omega]
    exact (Nat.mul_le_mul_right _ pLo).trans (by rw [←head]; exact Nat.div_mul_le_self _ _)
  exact G.trans_lt (G'.trans_le up)

theorem packed_fastRaw {l h J k w cut B:ℕ} (hl:k≤cut) (hw:2≤10^w) (hb:1<B)
    (z:ℕ→ℕ) (carry:fastRaw l h J k w cut (fun _=>1)*sumRangeNat z (10^w)<B) :
    (fastRaw l h J k w cut (fun i=>B^(10^w-1-i))*zpack (10^w) B z)/B^(10^w-1)%B =
      fastRaw l h J k w cut z := by
  let H := histogramCoeff l h J k w cut
  have carry' : (∑ i∈range (10^w),H i)*(∑ j∈range (10^w),z j)<B := by
    simpa only [fastRaw_linear hl, sumRangeNat_eq,mul_one,H] using carry
  rw [fastRaw_linear hl,fastRaw_linear hl]
  simpa only [hpack,sumRangeNat_eq,H] using dot_eq_unpack hw hb H z carry'


def groupHigh (J k lo hi:ℕ) : ℕ :=
  fastRaw lo hi J k 2 (k+1) (fun i=>bandBase^(99-i))
def groupMass (J k lo hi:ℕ) : ℕ :=
  fastRaw lo hi J k 2 (k+1) (fun _=>1)

def groupGate (L U J k lo hi x : ℕ) : Bool :=
  decide (groupMass J k lo hi*lowMass x<bandBase) &&
  decide (bandValue (groupHigh J k lo hi) (lowPack x)*9^(L-(J+4))+
    (bandTau U hi x)*(digitRangeBound 0 hi*9^(L-3-J))<lo*10^(L-3))

theorem groupGate_sound {L U J k lo hi p n K:ℕ}
    (hL:J+4≤L) (hJ:k+2≤J) (hP:3≤K) (hLK:L≤K) (hK:K≤U)
    (lower:10^(K-1)≤n) (head:n/10^(K-3)=p) (lP:lo≤p) (hP':p≤hi)
    (gate:groupGate L U J k lo hi (n%100)=true) :
    (∑ d∈n.divisors,digitProd (n/d))<n := by
  let x := n%100
  change groupGate L U J k lo hi x=true at gate
  simp only [groupGate,Bool.and_eq_true,decide_eq_true_eq] at gate
  have C := packed_fastRaw (l:=lo) (h:=hi) (J:=J) (k:=k) (w:=2) (cut:=k+1) (B:=bandBase)
    (by omega) (by decide) (by decide) (lowCap x) gate.1
  have hb : bandValue (groupHigh J k lo hi) (lowPack x) = fastRaw lo hi J k 2 (k+1) (lowCap x) := C
  have Npos : n≠0 := ((Nat.pow_pos (by decide : (0:ℕ)<10)).trans_le lower).ne'
  have nUB : n≤bandUpper U hi := by
    have bpos : 0<(10:ℕ)^(K-3) := Nat.pow_pos (by decide)
    have b1 := (Nat.div_lt_iff_lt_mul bpos).mp (show n/10^(K-3)<hi+1 by omega)
    exact b1.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have b2 : (x%4==2)=true → n%4=2 := by
    intro hh
    have h := beq_iff_eq.mp hh
    rwa [Nat.mod_mod_of_dvd _ (by decide:4∣100)] at h
  have b5 : (x%5!=0)=true → ¬5∣n := by
    intro hh hd
    have h : x%5=n%5 := Nat.mod_mod_of_dvd _ (by decide:5∣100)
    rw [h,Nat.mod_eq_zero_of_dvd hd] at hh
    contradiction
  have tc : n.divisors.card≤bandTau U hi x :=
    gridTau_bound Npos nUB b2 b5 (chooseTau_gate _ _ _)
  have cap : rawScoreW 2 p J (n%10^2)≤fastRaw lo hi J k 2 (k+1) (lowCap x) :=
    raw_le_grouped lP hP' hJ (by omega) (lowCap x) (fun u _=>compactSuffixCap_upper 2 x u)
  apply prefix_tau_grid_band (L:=L) (t:=3) (ts:=by decide) (rl:=by omega) (rt:=by omega)
    hLK lower head lP hP' tc cap
  rw [←hb,show 3+(J-1)+2=J+4 by omega]
  exact gate.2

end RecordDigitBoundGrouped

namespace RecordDigitBoundGrouped
open Finset RecordDigitBound

def suffixBits : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| suffixBits xs

theorem suffixBits_spec (xs:List ℕ) (x:ℕ) :
    (suffixBits xs).testBit x=true ↔ x∈xs := by
  induction xs with
  | nil => simp [suffixBits]
  | cons q qs ih =>
    simp only [suffixBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

structure VerifiedRow (L U J:ℕ) where
  lo:ℕ
  hi:ℕ
  k:ℕ
  xs:List ℕ
  mask:ℕ
  mask_eq : mask=suffixBits xs
  k_le : k+2≤J
  ok : ∀ x∈xs, groupGate L U J k lo hi x=true

def liveMask {L U J:ℕ} (p:ℕ) (r:VerifiedRow L U J) : ℕ :=
  if r.lo≤p ∧ p≤r.hi then r.mask else 0

def maskUnion {L U J:ℕ} (p:ℕ) : List (VerifiedRow L U J) → ℕ
  | []=>0
  | r::rs=>liveMask p r ||| maskUnion p rs

theorem covered_by_verified {L U J p x:ℕ} {rs:List (VerifiedRow L U J)}
    (h:(maskUnion p rs).testBit x=true) :
    ∃ r∈rs, r.lo≤p ∧ p≤r.hi ∧ groupGate L U J r.k r.lo r.hi x=true := by
  induction rs with
  | nil => simp [maskUnion] at h
  | cons r rs ih =>
    simp only [maskUnion,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with first|second
    · by_cases bounds:r.lo≤p ∧ p≤r.hi
      · have inS : x∈r.xs := (suffixBits_spec _ _).mp (by simpa only [liveMask,if_pos bounds,r.mask_eq] using first)
        exact ⟨r,List.mem_cons_self,bounds.1,bounds.2,r.ok x inS⟩
      · simp [liveMask,bounds] at first
    · obtain ⟨q,qMem,a,b,c⟩ := ih second
      exact ⟨q,List.mem_cons_of_mem _ qMem,a,b,c⟩

theorem threeDigitHeadRange {n K:ℕ} (hK:3≤K) (lower:10^(K-1)≤n) (upper:n<10^K) :
    100≤n/10^(K-3) ∧ n/10^(K-3)<1000 := by
  have pos : 0<(10:ℕ)^(K-3) := Nat.pow_pos (by decide)
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    simpa only [show (100:ℕ)=10^2 by decide,←pow_add,show 2+(K-3)=K-1 by omega] using lower
  · apply (Nat.div_lt_iff_lt_mul pos).mpr
    simpa only [show (1000:ℕ)=10^3 by decide,←pow_add,show 3+(K-3)=K by omega] using upper

theorem maskBand_complete {L U J K n:ℕ} (rs:List (VerifiedRow L U J))
    (hL:J+4≤L) (hK:3≤K) (hk1:L≤K) (hk2:K≤U) (lower:10^(K-1)≤n) (upper:n<10^K)
    (proof : ∀ p, 100≤p → p<1000 → maskUnion p rs=2^100-1) :
    (∑ d∈n.divisors,digitProd (n/d))<n := by
  let p := n/10^(K-3)
  let x := n%100
  have hp : 100≤p ∧ p<1000 := threeDigitHeadRange hK lower upper
  have hx : x<100 := Nat.mod_lt _ (by decide)
  have bits : (maskUnion p rs).testBit x=true := by
    rw [proof p hp.1 hp.2,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hx
  obtain ⟨r,_,lP,hP,gate⟩ := covered_by_verified bits
  exact groupGate_sound hL r.k_le hK hk1 hk2 lower rfl lP hP gate

end RecordDigitBoundGrouped

namespace RecordDigitBoundGrouped
open Finset RecordDigitBound

def windowMask {L U J:ℕ} (a b:ℕ) : List (VerifiedRow L U J) → ℕ
  | []=>0
  | r::rs=>(if r.lo≤a ∧ b≤r.hi then r.mask else 0) ||| windowMask a b rs

theorem window_implies {L U J a b p x:ℕ} {rs:List (VerifiedRow L U J)}
    (ap:a≤p) (bp:p≤b) (h:(windowMask a b rs).testBit x=true) :
    (maskUnion p rs).testBit x=true := by
  induction rs with
  | nil => simp [windowMask] at h
  | cons r rs ih =>
    simp only [windowMask,maskUnion,Nat.testBit_or,Bool.or_eq_true] at h ⊢
    rcases h with first|second
    · by_cases inner:r.lo≤a ∧ b≤r.hi
      · left
        have out : r.lo≤p ∧ p≤r.hi := ⟨inner.1.trans ap,bp.trans inner.2⟩
        simpa only [inner,if_pos,liveMask,out] using first
      · simp [inner] at first
    · exact Or.inr (ih second)

theorem maskWindowBand_complete {L U J K n:ℕ} (rs:List (VerifiedRow L U J))
    (hL:J+4≤L) (hK:3≤K) (hk1:L≤K) (hk2:K≤U) (lower:10^(K-1)≤n) (upper:n<10^K)
    (proof : ∀ p, 100≤p → p<1000 → ∃ a b, a≤p ∧ p≤b ∧ windowMask a b rs=2^100-1) :
    (∑ d∈n.divisors,digitProd (n/d))<n := by
  let p := n/10^(K-3)
  let x := n%100
  have hp : 100≤p ∧ p<1000 := threeDigitHeadRange hK lower upper
  have hx : x<100 := Nat.mod_lt _ (by decide)
  obtain ⟨a,b,ap,bp,M⟩ := proof p hp.1 hp.2
  have bits : (windowMask a b rs).testBit x=true := by
    rw [M,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hx
  obtain ⟨r,_,lP,hP,gate⟩ := covered_by_verified (window_implies ap bp bits)
  exact groupGate_sound hL r.k_le hK hk1 hk2 lower rfl lP hP gate

end RecordDigitBoundGrouped



namespace RecordDigitBoundGrouped
open RecordDigitBound Finset

def fastRawW2Block (l h J k:ℕ) (z block:ℕ→ℕ) (zz:ℕ) : ℕ :=
  let cq := coarseHead l h k
  let low := sumRangeNat (fun j =>
    sumIcoNat (10^j) (10^(j+1)) (fun d=>lowHead l h (k+2) d*z (d%100))) (k+1)
  let co := sumIcoNat (10^k) (10^(k+1)) (fun e=>cq e*block (e%10))
  (low+co)*9^(J-(k+2)) + (sumIcoNat (10^k) (10^(k+1)) cq*geomMix (J-(k+2)))*zz

theorem fastRawW2Block_eq {l h J k:ℕ} (z block:ℕ→ℕ) (zz:ℕ)
    (row:∀ i<10, sumIcoNat (i*10) ((i+1)*10) z=block i)
    (total:sumRangeNat z 100=zz) :
    fastRaw l h J k 2 (k+1) z = fastRawW2Block l h J k z block zz := by
  let lo := fun j => sumIcoNat (10^j) (10^(j+1)) (fun d=>lowHead l h (k+2) d*z (d%100))
  let co := fun j => sumIcoNat (10^k) (10^(k+1)) (fun e =>
    let c := 10^(j-k)
    let i := e%(10^(2-(j-k)))
    coarseHead l h k e * sumIcoNat (i*c) ((i+1)*c) z) * 9^(k+2-1-j)
  let f := fun j=>if j < k+1 then lo j else co j
  have a : sumRangeNat f (k+1)=sumRangeNat lo (k+1) := by
    rw [sumRangeNat_eq,sumRangeNat_eq]
    apply sum_congr rfl
    intro j hj
    exact if_pos (mem_range.mp hj)
  have b : f (k+1)=sumIcoNat (10^k) (10^(k+1)) (fun e=>coarseHead l h k e*block (e%10)) := by
    unfold f co
    simp only [lt_irrefl,if_false,show k+1-k=1 by omega,show k+2-1-(k+1)=0 by omega,
      Nat.pow_zero,Nat.mul_one]
    congr 1
    funext e
    change coarseHead l h k e * sumIcoNat ((e%10)*10) ((e%10+1)*10) z = _
    rw [row _ (Nat.mod_lt _ (by decide))]
  unfold fastRaw fastRawW2Block
  change sumRangeNat f (k+2)*9^(J-(k+2)) + 
    (sumIcoNat (10^k) (10^(k+1)) (coarseHead l h k)*geomMix (J-(k+2)))*sumRangeNat z 100 = _
  rw [sumRangeNat,a,b,total]

private def geom10Const : ℕ := 247330401473104534073910328949589787135432212823713292932131147727574017497823485001861547675485672718646057327274421536380934392337062524657754814669690513748208495502557185
private def geom100Const : ℕ := 211861736197293416859728814488505096871488098116763274714221684747861514767498115360903936764200839493964917632259702367449920116697002940313401924997276649621150138011435756449126340481257538204031242141415507056662832833323047434890081171221226158828552221963539288738941915974368282763682555412458294342459760327813431805117007009415351417718578899610593182414641603189184800657554819803770470276064768117249527575550048887590375843516514597810214742345804563414217601064310683120204177873177837830033554780266667431158314704834166132706783745667087374868477306694864669882832488301958334899711073633805461434119111202129011286168353423074397848975187632400268566483040923326543680808561670488607668130601545135155502483014515793209671315009632595854051615062638081805939423342200323577598439296411839198285367934852896489227125663577673139201051603479842222696523273681367164531349009399878707545196056363149007711978803537934227404577796497114223319947584089316103166249397214047636676309952312403405138514008494465525465954734625241808197592765225924717574064929538248348140347209569015545910810799720774214561307261037699613861674452135024082620739217468510769219244017908695146932943591900617899913598822599310915477493578392286401382481793146134966252622994968198607990982212172476317080496178174101831310406996650250976787566187761989790418979881381865582507788801853601149520990856989702340539441146650910788622175666577041007311478889489685142595177738492361078549648558661255023606015366959579916109475493078544577738703051802452058890112800938146034397882446886477884954839775156666286481996619453787318819581973958575379987749473964785436833400125705851392990925766285087924959699203864022357213692665172755065544307582054914697105798820700632529457853640082355934199740492581053143109988922407143113574517883610353529848422772515263138999225324270943525099567339663551806014174936658528436225

theorem blockReversedBasis {i:ℕ} (hi:i<10) :
    sumIcoNat (i*10) ((i+1)*10) (fun u=>bandBase^(99-u))=
      geom10Const*bandBase^(90-i*10) := by
  have sm : sumRangeNat (fun j=>bandBase^(9-j)) 10=geom10Const := by decide +kernel
  unfold sumIcoNat
  rw [show (i+1)*10-i*10=10 by omega,sumRangeNat_eq,←sm,sumRangeNat_eq,Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  have jlt := mem_range.mp hj
  change bandBase^(99-(i*10+j))=bandBase^(9-j)*bandBase^(90-i*10)
  rw [show 99-(i*10+j)=9-j+(90-i*10) by omega,pow_add]

def groupHighFast (J k l h:ℕ) : ℕ :=
  fastRawW2Block l h J k (fun u=>bandBase^(99-u))
    (fun i=>geom10Const*bandBase^(90-i*10)) geom100Const

def groupMassFast (J k l h:ℕ) : ℕ :=
  fastRawW2Block l h J k (fun _=>1) (fun _=>10) 100

theorem groupHigh_eq_fast (J k l h:ℕ) :
    groupHigh J k l h=groupHighFast J k l h := by
  unfold groupHigh groupHighFast
  exact fastRawW2Block_eq _ _ _ (fun _ hi=>blockReversedBasis hi) (by decide +kernel)

theorem groupMass_eq_fast (J k l h:ℕ) :
    groupMass J k l h=groupMassFast J k l h := by
  unfold groupMass groupMassFast
  apply fastRawW2Block_eq
  · intro i hi
    rw [sumIcoNat,show (i+1)*10-i*10=10 by omega]
    decide
  · decide

end RecordDigitBoundGrouped


namespace RecordDigitBound
def knownZVec : List ℕ := [685843666046994696559121245369038577355271871908760179859353684496117182841455404528186943211642610399705836646528934229298225404342104190959092187073587207464669164377035125807867740753839330362086391889,
3328702324253202655398664614858089730646131580707464273767699491599869451791171681438916307786604570234224244733774613464744414750710343042743313779241922535194856156051939342924640233550336286354303361744896000,
2984922051415310313262048848657055616781330222077243705893425879253493166888133073170361758733784292419090643905244381160570428496956785830142478901634216594395703852075525379966461339212852092076279397120819200,
2589176305532065079182647171806302152349491032352306516482271514205340073627890119417445413576898886621354410871147906345473105063330196253336099976152248085614034249717398727342268420602510078665059748282368000,
2242252301715254507190495752865098824131708537061844617023458172030296320864954238328379410430426523325039729003941779424911982660640871633167459327513783063344913086511514931243497761315348860208247067126169600,
1849341787136423907414358792324334156533141045618277693203881916795499909462645629683734208467484205098024487170054549941797175388236418125131239001266244967559334408426857660128307564318790416017981048619008000,
1499820167490572318255136650380080244690587305657958649947273209026475319938132227900416081782519122393229947625737290764055261647868247420770714519204230080760420641886032946459344905281953648470961154152448000,
1109567441418382088456380917592881637913142582258120868088755512334876437307549743286450884977655591523177380998311181324454373194843902577507644452942522403530230255044257218220301543110103266221622266691584000,
757105093230128317974297742932386595009171757550487949923433182062001635353950460124132507864790720873176991650179417992044058763349655730505254136404838329512151702292175757392799911169075579095908048353689600,
370011323957716653295672684470684542894655560565764382947857736967588723434765032659981146640475022236169811950664296904081610969083028192195613581633973823927330351608782555633724258008323280916021979906048000,
14447405807493724065546892347836587620959812655653189795944678726651369235711783561961875994324094537788542655891935047056253624333744568586459135411721511641670635660856871675012133146528862235658893467729920,
2958871592729681931331773871783785412159675398166592819050115226729209199844843570769530690436984797158138634111422013494052295630648263055855691218284726961444906602079943877352359162649497963978890273328464000,
2641762545504270413536319101784620682750235052113607762513428478175798826713165253950449382342923688782653980204776445624064806278142205336616589114913389553700069742439591575003431298388009075569517812278329600,
2301354605036041809843276305311069903225736351144451361221371772610905399874234367864461790374667274197730509022207238138250349473760743138888746998543816591182225248561510919246585320755468930546566486468592000,
1981249498679417115080253778595813317606632242827259070064046350780771168266933379000212875295113416973314416033076193498915057672848300202262141120586974437615829630156095862538229656975405724307539825313497600,
1643905349150254398108496284486796958767262965077568649599299341003428443033721038366261384564774861777351492190913914047377384667786490953108950480472212982109068876817764973321795046128875737374846235296400000,
1320854123126348058476641934736349171741700995253170295165144000509084683126442062178888937953557215396209719185810714817817891170961062324692292338951945923003376390096836636867127592840665775760552810326393600,
986290530910354973334042453018870702795592164319608538602752520296339450807474352916143796175927041541381733373436903565509857167881177271909934792674408289541909635553979602226512321295961623829696265379120000,
660496762936015083785208864268076100125405497133408120988565432980237519971148058281225642114692333611304235067577324678899529583487607706378419160681436601984122265836382627388362574075367643605002233993446400,
328793609042568389114630981243144227297434661785152727239413105291537741128244309348563890563946280047655294374686103019227685378173342501960374319680235158796051102723058172000801527717417601932953537476560000,
890065864425338704055375999431004478640820583545961650418187957614402890925741693914792684574363658626467323476627182493877291259633821774123829606853223177122980091500692480265636435058523489220731863040,
2589040861206815278748692667261274477682539485968128273656053272500255826722668908479026966772759165600167937006917250498292742841719325606123138381304279243936044145932790352484439531472513694438316338780832000,
2324455387286790516825540109090748714128125204129796474960024619747512134186645907400110868543091873122973030939240703754036322907455956202065103069249341448397123923369800961065157070297496683050095633586291200,
2013758645082973630843399804552656906764530997518835961949039790003688180707740268006509854054240677062035097004674909569369732971553505191064290741718689643151499149821836170779424029480712929172378401722336000,
1746575704893407517316504264241180634273451230277288593322859188328505299209677013870512853011184963130729593118293223681849099121548986539474976982308316180892722143172310821211301949173893558183196059100185600,
1438343499751332060836247911666665400411036024434925893071713288155676909559612784775679101407258194496815000450116605598737987741139192378130005399904221473579516449426811270379609929403263640764255462383158528,
1168734037801652949068127660686101128764731954726656487144984039869081975527011394114938891575323961287905050673400629862933723341328747622515720459504817969475859364848058983230408610539998398793616614125504000,
863013620402327858211703967199339342695801556274505508552268040119609825483573515640270919447493920031849323025117048087760674949730407364606922777470528027648582447205806741108096124194006281062949470190176000,
590758925057417003137924463147435385179562362176564392268066799144031123603878248606909786800526363737599893555656429020599553754085961264279357833901355792089866202762822502907751174011097014541597001002649600,
287751470104993819062439729549452805112704716706609350037228665567836946315591124275052548507374306716577875168151769534176070672922184265773062017605394625163097116489694087496650943726733508857742325444512000,
12842134230954048025087718585406718644863193460053208390206586236755167747704283298166979776036353404967785219059296884173067920325801058547886333897047801957415342715262385088007779445379047389294483210731520,
2219134882835642857898837562113493923627531122399087962690090329158794186215876636631837498463350645359765639190502655241963113704045014515050012851373110753576813318380252163323373495715784673330189014050800000,
1982900735940455238379026436467078712209080517772015778045636904385321779194338407675327604219412940505143947046926977514206402663098338692527752809640134240198789694364771386318309313923729527136252234991993600,
1726162685129998890629809003726805791788817902245220519798127355508526521105150736043506179090091140252081243864653746865470309163734046926305086350201749385531844607300820099448270053790691765007501291419600000,
1487128532430434393052962096697978666531354960007568747919595264330382933136729736222506956148332292935681509525954306239351641235116731903113372828880957147265761694340650913671780271072186119127947323099481600,
1232907061765629745449629810380896344534321778262187125742045521152794501953799670205917237508719194922890251766162366610061726001159341447269740706872593309105846032543418747389977802524935912899014544148400000,
991573565097349201705323744703095915711559079250401937181470037082558792548414162105887723448265125931372078554369855602174464730814086103843618351970678249990343118238936493634937394784133563361372821588281600,
739711627611750137574732925437064355761668192108654623227706342766654248719576152000048128242316803229334265048405065048610103463618398313047010251256337054222511979878628219358678202140400672645169406449552000,
495756331127380253656586542518812756127890034743008423147289424617413663472471578840296234242894544386405355012547976189950227690349199114314238969024038215736482719281361586496973266899423963004968296977894400,
246709331167419249010248477855761382971450818636040542764503491304841442431371624788482154540306068487908314028759159912117569661301714701987974950215369578955716356429455369171088001032208656252858164307824000,
590621622426323696495521189984412754756745100192152528071540634706027841723204490491549755753731281693494037102921103498387169893499776262199247680326087559136405794696498945808956670738789454784275415040,
1849304151312122133828814039684438036768900063114800475416045564977385916759929127225855535126993155324452090107593478351602103159774644811993881339354284283650860054045359358975692757502598746505023306216768000,
1664139216871514360444899133353044359905283817790451121381286194925368959148350727592202510938518576104074252974184530921009429565243060950300843499315693448616497035910238218376035634895121092883905053078963200,
1438340984633975621290438137231573542650571205326050645744632319537739319126796498213131007743947826950402748549634197763632822465212570419811876436286012350245212133761321765346985430368850853940726054166464000,
1250849825268824756344159050578166083866194491516499396807122751981905994247453183594815984679584070858656042958408837919107234624030330042008196133758820224461129016466610349527440626412935813672114303508121600,
1027470623779460236143767302543359146768443697721478082137462945360723035524875078888444413606009851602217256787021730715641935280709414275247452186078561323655580500934326060583465284335021234255879730825792000,
837647908112546668095116063662354475261995395315494748879938537252673083550681232052914470129079524617313655594107893774137778480502821257965582702616487275479983377533260062705559570924582027896973871351680000,
616434717104563971507034583885752649082925093848531836921653299575749584855797717660289690307732962846600394336730520582620673353703605305239746031736530236881556756871812083305539797566106431011700229764288000,
424513869847640518060674920898449906854210630174969711078550601222093942367046548947861568461712138637837327535965069671658994044650424482395028210019749023475144510759203359756020994237407813545686126666649600,
205491616252271036156663574159279050955437436718655759331243735027714281845733063643651457088700144013789282927424432109127522864828201631455612282292576731397572366997850655785464344099265643433579233926976000,
11236862624513961152979726640593077615105462013344414211818457887912655496627871425696946059776287293554765799141906617511677717671320318588328353290232218395791062728711959615429287166983504924170459204337664,
1479473419788601409758790517255382703930368303584669284136921162353719953222221988814496830181230995540300761302198991317976084495403994335152145147039180120984696982575657030514164350491777499044297889137296000,
1324039612220675120410789530306478595775943470248705691975978616450373776168205866333335701313684824510914954710237644034738004478254106334554154240987664172392070449047757108899611206089317632761307785375417600,
1150745024680907442290561636473160546189365851700435246472300336930522099960302398353698189852186510935210636187721242375195688292497917793184272361858861827795698088269748900473422296131070982158073333106608000,
993057730753280394651434222795561017074018414867466165770494030351366887349682021066091956074443706867954825609802142565032460645638443042514392063263156851221449550567075095009117840082086697725764073606105600,
821908786780836250459403546083875127604835575094043002700523258168870717034032593736213729820415238738020243452035067241832602236969127120794409543084331585244166946529245869629951916536096505535334217206992000,
662092936650025656147242847601342045607216063576410870479210637839720053784022083933213065016739216525287910836321116840789064063472368982079373122538302573982022902113825712684830884794009279868028946278649600,
493157806596536856384696098066222001294690728344486900515077999135510391229351191216112513901459948244993489994077337646429153809535440046526703798662397241906801838865559277064132015136407358365433988927984000,
331015899318184836449276896411984714429037622622226952327790561940812433222330006222157544512126561644980840615919495509797026227930380306740480211047166810307173232503200703456395640430670679216906195948262400,
164449477314696466104472322465587866251368952954409236589302182938300778382537948192703826267555772122000345917854141152150845324619882315857348552675155520131321355552466567988273813942876868220745776355088000,
793619098151626132374819519981986023160429219741952220290358395140848697754012204836872380721571430017819377879823619748149829311425735211021451406334955965046157387492767845313573182888050701731144663040,
1109567441418083060395877730014146548236753133833952631944275726909973651619513129301127640179476647945729595823364855277065426511690925742919599127293949703438524819157883857924003834330766679118383089012704000,
1003672552742620808870210090213715020934761795288547270244811396769571105292354412911090681741753166364953126744068455414889770878145813777639961105699638840108414269301380358391762126207034241504575300506355200,
863149064727932702074534229482502655813074360623197297724567854516086804828889888333774220501639267658127311866453949555131394833910144828351164889035887563209721099640530845939964140371274663876205948694432000,
755123063845996119473420710338243846682571349837759697874027364233916281861517531214406660435390788686253236964470325980290381852985963223315414903643014662721706734437963966085507775538965353465485406591257600,
616472349100846948069624940554800545757394783656252369035365212238072889408294708653802202461012712498964370767426338481825425410547781540542556610744211146968777209714860759118545788757556087860923261685600000,
506762436737852563152684507789344863095268729745039780972348178864406515720047424111639220768043597314903678688471642530891163812624907431471403440919133342690323609328451116590384139538416798720011685306176000,
369855813805959175669080460498155177436994210729784098093532768009216187250992811500858856675613123543251187358674309841453206476966126933245842657897443866525804815960019517024646957840533889550003075886880000,
258167701674932533805952590298087631873632611755120963064810574754933777975605620046456761209309297035206580214631889936393072231513575783495046846973957262787555657514262459675044328673546679857529383622809600,
123407338377121896052281070771896444110115055009810015563823333038339184309563589138785800013416660689290823736804903711790245523881618155816794827026156439975620989895609245703319177264332892716729925357280000,
9631603877642564756395631695297908079074423073387354547170230017286880639729429544902791113267893452285600049158676172273665281343436302851456648892843522733149439096224305778240339854517228496470276424990720,
739736709894562336325854207585090661378122074495678179135708514396579049893996321099684435734439634858603243527069603345539945631822769814008270607428982609184993107286931922119477899596996163292307818339632000,
665328296400003996141013319929267157253525261127022786199889977810887390194264242633551613124128340986356340649601787456854816258354972205968714542876718960231363116054818354452996443963125149833414840603641600,
575327364231909415626011046904038336784926158039249674047034446304481830221871345151822667018847723971748254360506073888090850432100236807685299122924832781388694913529699565063247531545312815753603500382096000,
498936764504297649811939410295710845306696883140675619186024636608186653138675676202076710773344154652797533203915320354663048566440003501496902488206240037175320401247474858988784803958803933409003677273689600,
411035911421324839599090741578790829414393136885983944127197462688737784816046646002569333695789135725219671847641059610303587802019714550409748729304250118898834265964107456891681687822576885246526697339097472,
332611720336517988360068519725684369742296645066089093391002660363138185842789725900129717992179964093777809812023236500944430775527216494246566432259285230950932272412418352026314632301289364090748293138617600,
246578903298773009602426378731760660215641853528356671757545459640857367185768090116942781663692167283622705517503419826129188536404224611321782258499537071190181906016898781269419653593221785229033512242256000,
166375796681612889482477788879735760333970839641269232752831524800690322033894225817599888791202102708609449286169221283033925540069459414317131619515624254800737880556115017555242784047753197818618184503270400,
82189623461693366847149459401180798510647447067454205923868726770122043945697214182392119353350621922270720326425679595147991314284999728698835754313704698654092580087892534042720583822526100504763471218352000,
494787216566443292619582673146123394102799201309987869793721372620149516865812720009204103471849649581782894739099336646988247103704062425783017001341849880062373857317944561012251155656680921134834647040,
369905978371041612255830685156034774514660343307619119400067837899542423481693536811671279539110619610352009198606417152528733816117312591354707236738894602543924873731044250303206474398876652397425283328640000,
343205888614101001024815241305259492090104653742097053065525551702635510128928968262363042032752946596656664298509465284230822161704078343515244425723635279441358096690720632146607925008835622407850614583347200,
287731404278841236626134546145625261177992333020183375480934777059876785311215647498118954311249563922158664688795798364602805285346711464322430005346114321986618900163038008875236495062813612808056578326400000,
259447348823145047921056994621275262954680907046247768777129479635276729083416633198568106053757401865953538762074515992998303844600593343796051169758762531591744279714991679895031644361756265142816811979673600,
205474062328582709242926271068418610591878795645777919971767427829369002969191141829324294516358389621578834577916538859392700082793007864157581978826756889377948011894781017407324537227375383090074123113600000,
175676307048746316397977712896220051665295767711836438661329175006809754911361279653981099655051164559546348043075524311466750458516177334341995252919654630415823108694808698299949914593176861396609415395072000,
123301992790745894480087892912230012427407488024311735350970159200618173559321563673400231898707614675470655072694785772719389107426632721573685792593592786578799777223622232943482697009450405564721704921472000,
91822317322993622023622843549265930382011207248925748944870582579886010908044101910329401736213419355778701225288983260313904839990835305297324072228135618716561183261626842967427557714700174646822301896089600,
41147484524399113146504915381722927390033484043023562324330670074294965779138580256181351840269142463673503118932590203809306591296219018683981188688137296144228711498689603654804081252615027135898634927744000,
8026332913463302548104262550830649832072630323252294986203987537691066827590243618826490469631723230061339549129270991186373905874651205185610533525691347078427148941396448561486141511104502014359706314424320,
523257189867189623614287551731808936279392912769131955976014593046804037863239727200944748460927082795394020114189170383204026009119211045988874309769203951310023392373908261053618994801817941968000,
6467172680226056738171200893805870130809348089416017406817957908395653453388852637868049536730150423783595204231513327476248564853142046886700548903651993177924388678309844412814773820387120836574892849465600,
135444325773057626258236596889678752942507484361438493753565073181749776474202092961357191318492259206107758128569726011197000726954473001726796833847088480247396482761448578505573040797530590969257781104000,
4815798256062438055438949609410533039372954096254950999125605334179284831534094149995320074413800938826351653062715878701899399290604656648144327761783040829864352892472156693066639758329623092833588924633600,
37624648593406853147665539344028744438004207987286306609381898571175343453256746912767156955863382522961893307810099385523256371662283905729046486636451102558275080395906895918409448834965415663167592208000,
3331750173519330431828523646587777471884248780166927129906116959124092009742568654497580743586601010974917057687744601073451543464520299812094689685708798402080865907945821304709123398914042675000014055545600,
168213764472255344163188603525673736009943445480614952175010515059522489047919462503911816335607912690054539018954630751053405444689740784801528482336068996351358715383185919707337467088716416688000,
1635364872978104978957731560290072945126250337204700513455175156401278673073106090443073780088331558227982063047299107337744720585424531596589337511665812202496617867670782038120374581900725976012424301798400,
105345586824543094661750283003901734576794625470567138458542320073659737425940379190637704645253486540673177615910520425931660327007792735479860184134583684091074388990511539523410118901656041327996417616000]
def knownMVec : List ℕ := [1161,900,1620,900,2630,1240,1620,900,2630,900,1224,900,2630,900,1620,1240,2630,900,1620,900,1486,900,1620,900,2630,1393,1620,900,2630,900,1224,900,2630,900,1620,1240,2630,900,1620,900,1486,900,1620,900,2630,1240,1620,900,2630,900,1105,900,2630,900,1620,1240,2630,900,1620,900,1486,900,1620,900,2630,1240,1620,900,2630,900,1224,900,2630,900,1620,1393,2630,900,1620,900,1486,900,1620,900,2630,1240,1620,900,2630,900,1224,900,2630,900,1620,1240,2630,900,1620,900]

def inflateDecimalWeights (inBits outBits:ℕ) : ℕ → ℕ → ℕ
  | 0,z => z % 2^inBits
  | h+1,z =>
    let block := (2:ℕ)^h
    let depth := inBits*block
    inflateDecimalWeights inBits outBits h (z % 2^depth) +
      (inflateDecimalWeights inBits outBits h (z >>> depth) <<< (outBits*block))
def knownZ (x:ℕ) := inflateDecimalWeights 7 64 7 (knownZVec.getD x 0)
def knownM (x:ℕ) := knownMVec.getD x 0
private def decimalKnownAt (x : ℕ) : Bool :=
  decide (lowPack x=knownZ x) && decide (lowMass x=knownM x)

private def decimalKnownSlice : ℕ → ℕ → Bool
  | _, 0 => true
  | s, n+1 => decimalKnownAt s && decimalKnownSlice (s+1) n

private theorem decimalKnownSlice_sound {s n x : ℕ}
    (ok : decimalKnownSlice s n = true) (lo : s ≤ x) (hi : x < s+n) : decimalKnownAt x = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [decimalKnownSlice, Bool.and_eq_true] at ok
    by_cases e : x=s
    · subst x; exact ok.1
    · exact ih ok.2 (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk0 : decimalKnownSlice 0 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk4 : decimalKnownSlice 4 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk8 : decimalKnownSlice 8 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk12 : decimalKnownSlice 12 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk16 : decimalKnownSlice 16 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk20 : decimalKnownSlice 20 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk24 : decimalKnownSlice 24 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk28 : decimalKnownSlice 28 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk32 : decimalKnownSlice 32 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk36 : decimalKnownSlice 36 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk40 : decimalKnownSlice 40 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk44 : decimalKnownSlice 44 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk48 : decimalKnownSlice 48 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk52 : decimalKnownSlice 52 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk56 : decimalKnownSlice 56 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk60 : decimalKnownSlice 60 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk64 : decimalKnownSlice 64 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk68 : decimalKnownSlice 68 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk72 : decimalKnownSlice 72 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk76 : decimalKnownSlice 76 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk80 : decimalKnownSlice 80 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk84 : decimalKnownSlice 84 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk88 : decimalKnownSlice 88 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk92 : decimalKnownSlice 92 4=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem decimalChunk96 : decimalKnownSlice 96 4=true := by decide +kernel

private theorem decimalKnownBelow {x:ℕ} (hx:x<100) : decimalKnownAt x=true := by
  by_cases b12 : x < 48
  ·
    by_cases b6 : x < 24
    ·
      by_cases b3 : x < 12
      ·
        by_cases b1 : x < 4
        ·
          exact decimalKnownSlice_sound decimalChunk0 (by omega) (by omega)
        ·
          by_cases b2 : x < 8
          ·
            exact decimalKnownSlice_sound decimalChunk4 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk8 (by omega) (by omega)
      ·
        by_cases b4 : x < 16
        ·
          exact decimalKnownSlice_sound decimalChunk12 (by omega) (by omega)
        ·
          by_cases b5 : x < 20
          ·
            exact decimalKnownSlice_sound decimalChunk16 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk20 (by omega) (by omega)
    ·
      by_cases b9 : x < 36
      ·
        by_cases b7 : x < 28
        ·
          exact decimalKnownSlice_sound decimalChunk24 (by omega) (by omega)
        ·
          by_cases b8 : x < 32
          ·
            exact decimalKnownSlice_sound decimalChunk28 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk32 (by omega) (by omega)
      ·
        by_cases b10 : x < 40
        ·
          exact decimalKnownSlice_sound decimalChunk36 (by omega) (by omega)
        ·
          by_cases b11 : x < 44
          ·
            exact decimalKnownSlice_sound decimalChunk40 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk44 (by omega) (by omega)
  ·
    by_cases b18 : x < 72
    ·
      by_cases b15 : x < 60
      ·
        by_cases b13 : x < 52
        ·
          exact decimalKnownSlice_sound decimalChunk48 (by omega) (by omega)
        ·
          by_cases b14 : x < 56
          ·
            exact decimalKnownSlice_sound decimalChunk52 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk56 (by omega) (by omega)
      ·
        by_cases b16 : x < 64
        ·
          exact decimalKnownSlice_sound decimalChunk60 (by omega) (by omega)
        ·
          by_cases b17 : x < 68
          ·
            exact decimalKnownSlice_sound decimalChunk64 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk68 (by omega) (by omega)
    ·
      by_cases b21 : x < 84
      ·
        by_cases b19 : x < 76
        ·
          exact decimalKnownSlice_sound decimalChunk72 (by omega) (by omega)
        ·
          by_cases b20 : x < 80
          ·
            exact decimalKnownSlice_sound decimalChunk76 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk80 (by omega) (by omega)
      ·
        by_cases b23 : x < 92
        ·
          by_cases b22 : x < 88
          ·
            exact decimalKnownSlice_sound decimalChunk84 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk88 (by omega) (by omega)
        ·
          by_cases b24 : x < 96
          ·
            exact decimalKnownSlice_sound decimalChunk92 (by omega) (by omega)
          ·
            exact decimalKnownSlice_sound decimalChunk96 (by omega) (by omega)

theorem zSpec {x:ℕ} (h:x<100) : lowPack x=knownZ x := by
  have pair := decimalKnownBelow h
  simp only [decimalKnownAt, Bool.and_eq_true, decide_eq_true_eq] at pair
  exact pair.1

theorem mSpec {x:ℕ} (h:x<100) : lowMass x=knownM x := by
  have pair := decimalKnownBelow h
  simp only [decimalKnownAt, Bool.and_eq_true, decide_eq_true_eq] at pair
  exact pair.2

end RecordDigitBound

namespace RecordDigitBoundGrouped
open RecordDigitBound Finset LTS_A093811Padded

def literalGate (L U J lo hi H M x:ℕ) : Bool :=
  decide (M*knownM x<bandBase) &&
  decide (bandValue H (knownZ x)*9^(L-(J+4))+
    bandTau U hi x*(digitRangeBound 0 hi*9^(L-3-J))<lo*10^(L-3))

theorem literalGate_sound {L U J k lo hi H M x:ℕ}
    (hH:groupHigh J k lo hi=H) (hM:groupMass J k lo hi=M)
    (hx:x<100) (c:literalGate L U J lo hi H M x=true) :
    groupGate L U J k lo hi x=true := by
  rw [groupGate,hH,hM,zSpec hx,mSpec hx]
  exact c


def mkVerifiedLiteralRow {L U J k lo hi H M:ℕ}
    (xs:List ℕ) (mask:ℕ) (maskP:mask=suffixBits xs) (small:k+2≤J)
    (hp:groupHigh J k lo hi=H) (mp:groupMass J k lo hi=M)
    (ck:xs.all (fun x=>decide (x < 100) && literalGate L U J lo hi H M x)=true) :
    VerifiedRow L U J where
  lo:=lo
  hi:=hi
  k:=k
  xs:=xs
  mask:=mask
  mask_eq:=maskP
  k_le:=small
  ok:=by
    intro x hx
    have p := List.all_eq_true.mp ck x hx
    simp only [Bool.and_eq_true] at p
    exact literalGate_sound hp mp (of_decide_eq_true p.1) p.2


end RecordDigitBoundGrouped
-- Draft, not yet compiled. Append after shared compact emitter common section. Verified numerical grouping under exact integer replay: 167 p-groups / 1760 mask entries / zero misses across widths 9–11. This file shares the dot product once and compares against the literal min of exact per-width integer thresholds.

namespace RecordDigitBoundGrouped
open RecordDigitBound Finset LTS_A093811Padded

structure VerifiedThreeRow where
  lo : ℕ
  hi : ℕ
  k : ℕ
  xs : List ℕ
  mask : ℕ
  mask_eq : mask = suffixBits xs
  k_le : k+2 ≤ 4
  ok : ∀ K, 9≤K → K≤11 → ∀ x∈xs, groupGate K K 4 k lo hi x=true

def VerifiedThreeRow.atWidth (r:VerifiedThreeRow) (K:ℕ) (h1:9≤K) (h2:K≤11) : VerifiedRow K K 4 where
  lo:=r.lo
  hi:=r.hi
  k:=r.k
  xs:=r.xs
  mask:=r.mask
  mask_eq:=r.mask_eq
  k_le:=r.k_le
  ok:=r.ok K h1 h2

def threeWindowMask (a b:ℕ) : List VerifiedThreeRow → ℕ
  | []=>0
  | r::rs=>(if r.lo≤a ∧ b≤r.hi then r.mask else 0) ||| threeWindowMask a b rs

theorem threeWindow_atWidth (a b K:ℕ) (h1:9≤K) (h2:K≤11) (rows:List VerifiedThreeRow) :
    windowMask a b (rows.map (fun r=>r.atWidth K h1 h2))=threeWindowMask a b rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    let mask := if r.lo≤a ∧ b≤r.hi then r.mask else 0
    change mask ||| windowMask a b (rs.map (fun q=>q.atWidth K h1 h2)) =
      mask ||| threeWindowMask a b rs
    rw [ih]

theorem threeBand_complete {K n:ℕ} (rs:List VerifiedThreeRow)
    (h1:9≤K) (h2:K≤11) (lb:10^(K-1)≤n) (ub:n<10^K)
    (cv:∀p,100≤p→p<1000→∃ a b,a≤p ∧ p≤b ∧ threeWindowMask a b rs=2^100-1) :
    (∑ d∈n.divisors,digitProd (n/d))<n := by
  apply maskWindowBand_complete (rs.map (fun r=>r.atWidth K h1 h2)) (by omega) (by omega)
    (le_refl K) (le_refl K) lb ub
  intro p p0 p1
  obtain ⟨a,b,ap,pb,mask⟩ := cv p p0 p1
  exact ⟨a,b,ap,pb,by rw [threeWindow_atWidth,mask]⟩

def literalThreshold (K J lo hi x:ℕ) : ℕ × ℕ :=
  let t := bandTau K hi x*(digitRangeBound 0 hi*9^(K-3-J))
  let goal := lo*10^(K-3)
  (goal-t, (goal-(t+1))/9^(K-(J+4)))

def literalThreeGate (J lo hi H M x:ℕ) : Bool :=
  let g9 := literalThreshold 9 J lo hi x
  let g10 := literalThreshold 10 J lo hi x
  let g11 := literalThreshold 11 J lo hi x
  decide (M*knownM x<bandBase) &&
    decide (0 < min g9.1 (min g10.1 g11.1)) &&
    decide (bandValue H (knownZ x) ≤ min g9.2 (min g10.2 g11.2))

theorem literalThree_gate_each {K J lo hi H M x:ℕ}
    (h1:9≤K) (h2:K≤11) (h:literalThreeGate J lo hi H M x=true) :
    literalGate K K J lo hi H M x=true := by
  simp only [literalThreeGate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨carry,tcut⟩,scut⟩ := h
  have width_cases : K=9 ∨ K=10 ∨ K=11 := by omega
  have tsub : 0 < (literalThreshold K J lo hi x).1 := by
    rcases width_cases with rfl|rfl|rfl
    · exact tcut.trans_le (min_le_left _ _)
    · exact tcut.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact tcut.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have over : bandValue H (knownZ x) ≤ (literalThreshold K J lo hi x).2 := by
    rcases width_cases with rfl|rfl|rfl
    · exact scut.trans (min_le_left _ _)
    · exact scut.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact scut.trans ((min_le_right _ _).trans (min_le_right _ _))
  change 0 < lo*10^(K-3)-bandTau K hi x*(digitRangeBound 0 hi*9^(K-3-J)) at tsub
  change bandValue H (knownZ x) ≤
    (lo*10^(K-3)-(bandTau K hi x*(digitRangeBound 0 hi*9^(K-3-J))+1))/9^(K-(J+4)) at over
  simp only [literalGate,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨carry,?_⟩
  have m := (Nat.le_div_iff_mul_le
    (Nat.pow_pos (by decide : (0:ℕ)<9) : 0<(9:ℕ)^(K-(J+4)))).mp over
  omega

def mkVerifiedThreeRow {k lo hi H M :ℕ}
    (xs:List ℕ) (mask:ℕ) (maskP:mask=suffixBits xs) (small:k+2≤4)
    (hp:groupHigh 4 k lo hi=H) (mp:groupMass 4 k lo hi=M)
    (ck:xs.all (fun x=>decide (x < 100) && literalThreeGate 4 lo hi H M x)=true) :
    VerifiedThreeRow where
  lo:=lo
  hi:=hi
  k:=k
  xs:=xs
  mask:=mask
  mask_eq:=maskP
  k_le:=small
  ok:=by
    intro K h1 h2 x hx
    have p := List.all_eq_true.mp ck x hx
    simp only [Bool.and_eq_true] at p
    exact literalGate_sound hp mp (of_decide_eq_true p.1) (literalThree_gate_each h1 h2 p.2)

end RecordDigitBoundGrouped

namespace RecordDigitBoundGrouped.Band9_11
open RecordDigitBoundGrouped RecordDigitBound Finset LTS_A093811Padded
private structure CensusRow where
  l : ℕ
  h : ℕ
  k : ℕ
  w : ℕ
  m : ℕ
  xs : List ℕ
  mask : ℕ

private def censusOK (r : CensusRow) : Bool :=
  decide (r.mask = suffixBits r.xs) && decide (r.k+2≤4) &&
  decide (groupHighFast 4 r.k r.l r.h=r.w) &&
  decide (groupMassFast 4 r.k r.l r.h=r.m) &&
  r.xs.all (fun x => decide (x<100) && literalThreeGate 4 r.l r.h r.w r.m x)

private def liftCensus (r : CensusRow) (ok : censusOK r=true) : VerifiedThreeRow := by
  simp only [censusOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hw : groupHigh 4 r.k r.l r.h = r.w := (groupHigh_eq_fast _ _ _ _).trans ok.1.1.2
  have hm : groupMass 4 r.k r.l r.h = r.m := (groupMass_eq_fast _ _ _ _).trans ok.1.2
  exact mkVerifiedThreeRow (k:=r.k) (lo:=r.l) (hi:=r.h) (H:=r.w) (M:=r.m) r.xs r.mask ok.1.1.1.1 ok.1.1.1.2 hw hm ok.2

private def certifyCensus (rs : List CensusRow) (ok : rs.all censusOK = true) : List (VerifiedThreeRow) :=
  match rs with
  | [] => []
  | r::ss =>
    have pair : censusOK r = true ∧ ss.all censusOK = true := by simpa only [List.all_cons,Bool.and_eq_true] using ok
    liftCensus r pair.1 :: certifyCensus ss pair.2

private theorem appendCensus {as bs : List CensusRow}
    (h1 : as.all censusOK = true) (h2 : bs.all censusOK = true) :
    (as++bs).all censusOK = true := by simp only [List.all_append,h1,h2,Bool.true_and]
private def censusMask (a b : ℕ) : List CensusRow → ℕ
  | [] => 0
  | r::ss => (if r.l≤a ∧ b≤r.h then r.mask else 0) ||| censusMask a b ss

private theorem certifyCensusMask (a b : ℕ) (rs : List CensusRow) (ok : rs.all censusOK = true) :
    threeWindowMask a b (certifyCensus rs ok) = censusMask a b rs := by
  induction rs with
  | nil => rfl
  | cons r ss ih =>
    simp only [certifyCensus,threeWindowMask,liftCensus,mkVerifiedThreeRow,censusMask]
    rw [ih]
private def r0 : CensusRow := ⟨100,199,1,inflateDecimalWeights 16 64 7 3876613209624520575197345937592008540937174592869340065151098293707957791211617803585510406213979592478424545330786832473303384671846854077291580496752862536043238513630108527948743947792117584025331436664601107272715289791032084365864872706050422282949440507481715636614247267834357251913961380728683329551764103279471948961496346283836889632788580675551063696375494371924829057613661539136493344434545253151436221081900920785395133284814246029283822243827639109456728206524946118,997603,[0,1,3,7,9,11,13,17,19,21,23,27,29,31,33,39,41,43,47,49,51,53,57,59,61,63,71,73,81,83,91,93],12391501469227921444101040779⟩
private def r39 : CensusRow := ⟨150,199,1,inflateDecimalWeights 16 64 7 3772809902674106463243999289968232593118141360545207639352361341857562990380616717004625823454096116968899670019066249054921762384463101657548644983757229134778733085119574244156735056153741856915487665848851932714775529688852349083528965010429331258218838510575156860923728316958354007203730946508819371308850201850258747094601115294111980245514855907148831518934514360192676113514030389343232406464545185041931367109955131875293532151685132085652324201999121770621830892515825197,951037,[2,5,6,10,14,15,18,20,22,25,26,30,35,37,40,42,45,46,50,55,60,62,65,66,67,69,70,75,77,79,80,82,85,87,89,90,95,97,99],833952884611452872610446361700⟩
private def r40 : CensusRow := ⟨150,174,1,inflateDecimalWeights 16 64 7 3000526639236549979491845326510859395611583539522325835930448898738054111566216666411474245589243497392881094826237991931884834383892584191516003318380523251333632304871469112092196285739814668303578795039919918027571047454485657153875495387977260473750139457121415552045720151422407711677230594170715545231520723738062886315520341882804057662589098509958705354395130669835889264043793747145461930021190295458743863496041407242319195922839953648120996015622298646502684547498054219,766524,[34,38,54,58,74,78,86],77692373682416469774696448⟩
private def r53 : CensusRow := ⟨163,174,2,inflateDecimalWeights 16 64 7 2558853744132773843126859967588939074788864482708712803034064300097550063406679602652193687297890139313371417146186910188709305352457962528239660320337396997822413749165613748447800198214762236922558720905932242347923435676203676060123344110598957654884768390420047167296182497605590622804307248284843564467996883808199467835848127437135525585125744465158261202852987294169329091352489711953195463154767096381762641658078399623123985458006352171553631876115342177307612227668348761,664591,[4,8,12,16,24,32,36,44,48,52,72,84,94,98],336739038221108554448823718160⟩
private def r57 : CensusRow := ⟨169,174,1,inflateDecimalWeights 16 64 7 2587348769588624286406950603419358517446658419494829273781114550473810103507836869090319318447081071483586321208677758110230481283842706578016825017181414030788244091245333480294828031710183244105941430645138832525208376456276829498026364666856107209524178708426902915374012983165800835690821350244281086629157077568900419949031076860884439568479284402668168136338901817100762738788780963430583609036611604010337146112717825410166742815685573714227737899588516338727384999263539349,649509,[28,64,68,92],4951760470736170352927309824⟩
private def r59 : CensusRow := ⟨172,174,1,inflateDecimalWeights 16 64 7 2473850904979665536267410749645452153413271497039985833656151733569204504867333125981441446575148700053272369359172773479476288963016429160516580319142114441351472953769454065393962987850468339045341174684401732529839166125437272641395123080699632006262889078290684583091750616250792500063514525628830261480368735577340669025870657739545142310226461823073534872336616909628370017260738977706444729126918716614386794412087758644841640630534745854021733078769676515265040073400127470,578170,[56,76,88,96],79537723082021466170630078464⟩
private def r60 : CensusRow := ⟨175,199,1,inflateDecimalWeights 16 64 7 3662222065857652213254486194787347106224515247527461744945247663149891302216873304665587919438221021484240287180416201041202691320930837433590020155731563541253325987400237175652108115606870558672123000687133331735430191956706736584707261034437019749019255449943254494997154967946411383745587164537614168271291381609439703666712453165376992754085124581822869635743483770426842913594385219088118439122701154369312813161840600062932848006669442111803616656258811950705236124869268883,906468,[34,38,54,74,86],77390141939282436329308160⟩
private def r61 : CensusRow := ⟨175,187,1,inflateDecimalWeights 16 64 7 3132214440543927514443069155517867810812185750414117337770574410877580931517581251754023294627933351706394528769983260786997317707097161414516950272552644262231180377972466745368849354179504878280685059412460608301995393787086202682454645427877628570177862144010395275097027974134640923079324213861070476853261360217663075129430513986139362081025188074961170989816890010109837964699536100474014592369096329256714532885523815987807874270769006865870998514870412192574337710389924630,774980,[8,12,24,58,78,94,98],336719992917366568806023958784⟩
private def r62 : CensusRow := ⟨175,181,2,inflateDecimalWeights 16 64 7 2783489605419512603220306927855266301403625377708245638378896109338001447944714811904606700445060388713832858530737062535639629555014552530009392559306312490562787545570008324423424030305404374563809807860752893919736883608106763027403457790832412522417801156516195696913397112602545245040032330981665283312119709784380453189662873478765637632433827532211561122070455769642066401105463448830063299965343555507208987247669037901960736402321813783063022112694210471954346084009906286,654156,[4,16,28,32,36,44,48,52,56,64,68,72,84,92],4971108006293347623210385424⟩
private def r63 : CensusRow := ⟨175,176,1,inflateDecimalWeights 16 64 7 2581152132470690789598634668320332317996266359576042686655746468933597713400251214754958412485555060930905554457870921178356983887930836239346321555728834086299738066756125592755726243144087876731424299476089220860502452947341710120443474840181686202458594047861417102798324917500479645936217945752091002593957424135733170533858830017547252522493449441111560900713461485276832474789910441658003236771451116997363731777979532617305092070799193181303701892555511489602028603597459488,600648,[76,88,96],79537723081949408576592150528⟩
private def r64 : CensusRow := ⟨177,177,1,inflateDecimalWeights 16 64 7 2583918771760293288653778961314316870865309159207191196535326418098143881146973096052112327243400107659836938781422499485179790629534175155025258847666832936043735606950972526287416031255043585504410835582673081634081634295846208787063899026436079930945060973216084655855085435137537525785255387827448584773475063691128255304619498951632212100431845549033099179660745764301369209745480017845171995585908064516779218452971856029567724623697434315754877750817906582323221388270768119,593344,[76,88,96],79537723081949408576592150528⟩
private def r65 : CensusRow := ⟨178,178,2,inflateDecimalWeights 16 64 7 2435389743727776657062473080572675901477678220426296340922406389749192886143491736561537847989828665318758724197783110643017981249249102218551815056769302079254763954020785649795967068697746683735360029556601793465093442330026889070300943852782077144911429111025705308171135254883395127754023634232313928895750674812299650967724517561621611664596960919517477074692277207604731350176373444393833349984834473152264552750464300862230518640725038501215641572728122902152331974637588173,543058,[76,88,96],79537723081949408576592150528⟩
private def r66 : CensusRow := ⟨179,179,2,inflateDecimalWeights 16 64 7 2522963006354245376920374840905643305028957341329468097225520755407962699516875010300399713664811336206223240679554893884694856223065742567803294301319391649438778656261300501721262812839228787182664712060862373479880634623414544794497581326335921893976725009936887768144516025184136092234336442790717499605616507012655761466384526224484507370397056969230918950516872709954437114092970197474126182187378978097246387142457748733325885446271605264387630571533131987061456749650120571,556106,[76,88,96],79537723081949408576592150528⟩
private def r67 : CensusRow := ⟨180,180,1,inflateDecimalWeights 15 64 7 4268860515042907405899116450658690843804517421415014908858577736622512111237735164248688440324433474401097681801210162136845395677750250677577350484486274085643531060508948232807150133490533321439447772780847185475692363819885027633330338499861799644310662726966797866933316295753604586491284304046850858868355777119248455759837194754739308574684204967904408505448041974872952396014026743601891802905914083639951893239665386323152744087327526330436948,446131,[76,88,96],79537723081949408576592150528⟩
private def r68 : CensusRow := ⟨181,181,1,inflateDecimalWeights 15 64 7 4294741255923726254847029564442907504269633911640844084479778665220871098695177561467457341528278140368949724881166049775573234801461440216834329066526003416024070050614359556453330365450117605138266045315290678842203919189831585906193526063861423761020686980553691842767479913813736461581359534189676583583129321910383263599269085373120410662114644209462967357514213165932129387034303556389045758325264724727977078357341984619886683487632568968056217,460168,[76,88,96],79537723081949408576592150528⟩
private def r69 : CensusRow := ⟨182,187,1,inflateDecimalWeights 16 64 7 2919127370225080410882598423497907554169614433740832224916208589253286384518057691946501896364278777532048155762837718786605866311685378730749241632181107797260463439635972589425262160701085356502266231232106231023112045061402573897409968970511909847129074770516048428600566917415976088027380027516217633346021919091135290159864882247450228044637164261116589341437187148981429128602816680504368562951939174059470788133188571361639083609104867466395663471684609364302878206156542122,620307,[4,16,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96],84508831088242756199802535952⟩
private def r70 : CensusRow := ⟨188,199,2,inflateDecimalWeights 16 64 7 3274824571964692397572704754700910587802169811319699737238726825229048803610630344848902916971290248932735279055671669712408287758249156715547070639505892146660459840228914856245718838621473978576766730261244720288475941126125983396442339884539550129942711365214761104521666110355050907642836156668785954065478401380406206611516395851850687944147525477999259404539307194415303206828006054970326791534592044102662568831597287294639693397210302596194937676242105983105438242812793599,782684,[4,8,12,24,28,32,44,58,64,78,84,94,98],336739335748927164543278256400⟩
private def r71 : CensusRow := ⟨188,193,1,inflateDecimalWeights 16 64 7 2966739830609530642991241695710813354048845453852063914437198408688700203098709402075061054782813227331920863839343099851345400192385942617858310094884029732908699275415648908030476726678160625115789070549050225656043807226887391079290225971975078182712980089146433910197213749448882211725868322959943096094612742887378808902784772516412892428220293008798681819747794866421905203358717123259420435548514202518100925654202140708772681163239810638281702892985196916081008393215808196,715156,[16,36,48,52,56,68,72],5017591230786359590912⟩
private def r72 : CensusRow := ⟨188,190,1,inflateDecimalWeights 16 64 7 2772023822417777913322081690713576586881658338677279711774369445830961558719518549012817628288259719463003090546953729673173743605099326712633365205113617257156069586123757639958985151581332625186300024360557810870708715263742448123795577397807261820678681665146762337715255351401178292381777592280336727120846132299374806534072447606279007219329721568942423918174279733253848168350303239640399673627873367672808187715381447953181543895577326167740861172802957911880627534388597157,651122,[76,88,92],5261320724826592082644697088⟩
private def r73 : CensusRow := ⟨188,189,1,inflateDecimalWeights 16 64 7 2721818300372690666637067100949440659294724395977349571862431226927440767004608963331724143730328120277478344599250285870828230658885402771134570728271891604179420447909299627574944866103829288123290385396591168022361918853730836292102801138894842511768227404017099988536538133106856841048142469048454840150985376185298297346768462307798446119922751968166858323829206944145264419106977480632467390213389521459558395838971274943389511471316154810262889154605201311367529682844389750,627450,[96],79228162514264337593543950336⟩
private def r74 : CensusRow := ⟨190,190,1,inflateDecimalWeights 16 64 7 2471604235380405041532742672956536943354241380867901088647760604547937010196659329663505107320557393329350515218221677101302212841599318057058590184700720766514035474390345220557356165690693201329425497661152342138843323831893776710414433384426161152882950467762091261868053802378778395865628533042642584903820587503723060462463037569721232356784326305128482021493453525962110511755501629484322225186807242470423017782790810955446834386198734329751210909992156064272691246321766622,533122,[96],79228162514264337593543950336⟩
private def r75 : CensusRow := ⟨191,193,1,inflateDecimalWeights 16 64 7 2737761569774978759553193640703223126974887836504301905536920076379675036876068111064873770948143881081761541974812154005509455692059210515130920198394025610924506213725879820142507355075219463924244671860098967574484998046299946827210292811217295146199592777748836207543653102163871774134078134202335456848695791262142715307294608440999407696778108689660357294540710036207153912696672763662543927741714359527655960147532220563192660122486702817407318612288794304378818213851763221,626016,[76,88,92,96],84489483239090929676188647424⟩
private def r76 : CensusRow := ⟨194,199,1,inflateDecimalWeights 16 64 7 3236153590270315730523400259249871551600135652086702479061916520543164947998321730985985780317703257348088250367667695124424578693659476211220426267888707037578336860024492554712399023409643900655090094572637979830666220000468803680702621697950999918029764747722071426924376855513655325341822878334013716115990616322181621248945416655180413322153362047264285601761625034755090180881881796860891572330890658813482602703233221868045068560184425285517435826696207726739384170487747440,759410,[16,36,48,52,72],4722371268012968837120⟩
private def r77 : CensusRow := ⟨194,196,1,inflateDecimalWeights 16 64 7 2956427196143661736537862353372940457138052325667255659647440947993456269955547505860682418972478915118143469882749927763206243679062427139225174561307960379219316718329612031196490942940357859007073826066450609087172373948124715821534519664171118734934048531820957312843390535813742750412111438424552867283965947538839023049409037923059264354634832590744874549595220613461980904719668451284508980331771764907754701073088141506933390210930337871733982317267205144005552331608363665,677260,[56,68,76,88,92],5261321020046554856035450880⟩
private def r78 : CensusRow := ⟨194,195,1,inflateDecimalWeights 16 64 7 2834916189635353194042007580141156827720182164662856697459451666206904446406196527231104230074117541932073654127759230360412095396945601743375305262902370801929623543270983561622140149577724503379117630448623689433043201597525964957483486965047336341186951740000370303849574098648468545242566780284428281555775766710533971811258638736544802987175122213782224531180182636949116425379712133892576690013041280889463888114109198684518119136825964170095261890871324633588519641024893541,645491,[96],79228162514264337593543950336⟩
private def r79 : CensusRow := ⟨196,196,1,inflateDecimalWeights 16 64 7 2874334384764576066300248337931915034353065259580909759629899096071003640118841310611535567179834539575631289721755320471568588519397951277734245012064445117704396502276095833445214943835012325436733449743189043370295876216356126364500351771325055902741121087398525769093472148144542132471730651487915143894534534576312231937994699177249150259621702191352206353654775522913183159108282174576951190585134703940792200218747171894086377991247006967352478901585092531549266024010289688,636693,[96],79228162514264337593543950336⟩
private def r80 : CensusRow := ⟨197,199,1,inflateDecimalWeights 16 64 7 3168986744596518363965352428434487114776055325288783106320291369553173646406155070243190983293568048703319298955239039844485220221880492840462884097624024789518394486883208113297516342656931414986879369255498207637782234767592370298892192280680886760829341728017196821090719202221213710862249512423665757945399839079129944146188932982182492665566212698146338427673129814886029904554381039899682873656090467329451512866791790920257977134362281334160153526365923135537839829285081869,725939,[56,68,92],4951760452361483872987250688⟩
private def r81 : CensusRow := ⟨197,197,2,inflateDecimalWeights 16 64 7 2588094306719839304703612722456097768413834317913899894332306060483471708191956380634389110330372799335064402314030107129115132301374023910374786174350484552093687764704711411772921025571821973479829012868165766962057921730785781729329141334031216584535430674913077220010614123928973473852314474391985424448322408445860712730392963915868759606700445319256276868334744462800357299153406484688802206161518236024317686421210737500550117486725252518886670145823110881503832584053985419,577504,[76,88,96],79537723081949408576592150528⟩
private def r82 : CensusRow := ⟨198,198,2,inflateDecimalWeights 16 64 7 2818157791063475566437334377905259805651639461990598899828475830313168788916270335917001877991725293603391587210439131491750597664825663364358593089344192975013535711960944287298653102805404540769584742321374534642377635812844410720272830742152593919536866751440455512603643323227078509777974873471055890436168361123372581179918002678681568450762114978210084551193270757645071294651985475282246761515067279413871082107564673716631039020983234521703777181582892348002463569533603127,589692,[76,88,96],79537723081949408576592150528⟩
private def r83 : CensusRow := ⟨199,199,2,inflateDecimalWeights 16 64 7 2819582617927808472282702594780825887299840569465664610336749616339456870362001364824783835435143613230622085678241150109967477999348028620341365990104179496818561766841944847451661177592879196672193783989092902471345646738423382187356794338635022367684896096705829549816834800920125863052914802624471135887883501734328897233460905515894008078184900365697158445062481405841389729362519219359568216265469352507864084899551486129297412418731860631282055231738231621266333206406695621,604506,[76,88,96],79537723081949408576592150528⟩
private def r84 : CensusRow := ⟨200,299,1,inflateDecimalWeights 17 64 7 3770349882398381622529534079978214489920560955908389681303975396191374391336899779354814516573090962154746734542974460381638972842053491342435744252418152969229986399496000187821664114693740394642012534877136650273079652587699264160025813206224141540954379936387638563365967754040407285335589685987789835562579089286252985989621191944142264565254802446155737995988375854072038685392125582793018314484009220808182021396586578359795482364600656565856451301519054845167131180249765547214096229734652233695398207820,1441657,[0,1,2,3,5,6,7,9,10,11,13,15,17,18,19,20,21,23,25,26,27,29,30,31,33,35,37,39,40,41,42,43,45,47,49,50,51,53,55,57,59,60,61,63,65,67,69,70,71,73,77,79,81,83,87,89,90,91,93,99],648229211682363613152047705839⟩
private def r85 : CensusRow := ⟨200,249,1,inflateDecimalWeights 16 64 7 4521075617737443668931230640036706786570493352810830993873120175132173674503568851453058570987045135302456841395961926813550618564336514814181818276221604057362494958016618277763593048364709505520601060359237604200548477031281605214569572945482187223940048981301300650034642334001376909465602232466695835354479081794797137619695325096773732480133384324698804637327114441499837662388292127131643632432514139175093597838246786817696320226933615001829941371501752839057140751658719373,1085133,[14,22,34,38,46,54,58,62,66,74,75,78,80,82,85,86,94,95,97,98],534912557457623032144836182016⟩
private def r86 : CensusRow := ⟨200,224,1,inflateDecimalWeights 16 64 7 3929057087393847453492230608244180504429885646105890036579326394846245922973520391451983643396463227286932740604389639151722239151461738077448923795342729308747589489008211720494981079460979926061173599698937539237357225268418379164358798973474801475192216942782741123142875089424106859931104471071128754520063387895880527395516312637775028468852348501097349278699677449966245409903352961417512718565259582808992277110466311959260705483154884211654403348429157405496462561729712770,855265,[12,24],16781312⟩
private def r87 : CensusRow := ⟨200,212,1,inflateDecimalWeights 16 64 7 3616863058639336847985439313052879838716565653386977880449726890397769126368043729423520114913071363473868277236282977213487165861055604096200867109698726280640254458675343065581307319986788908483530238289860888937362644265654958692657284826719282896069628917069330479291269836909444485289752836572365018248555510872248859161395868707603104544238965927383686702164401207886627232350024748540127909468295052588902946756773683420806994178194499323658369658001929548176114033005104875,713055,[4,8,16,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96],84508831088242756199802536208⟩
private def r88 : CensusRow := ⟨213,224,1,inflateDecimalWeights 15 64 7 4944728220885985423608877840712311074550260151590019366467481357396234315665796092991864762702271838998269327329923344672327230115832825817744438090388018796389858357924510314665604692794877301143159951683089160268984551572197139999256218678271217012466083337612140607603586509495002864285644333688699621045144105499758162789648247153033498145278057871184750574967820561923278468462951225719061124586009178181976136858629534286547395451294933150896417,764858,[4,8,16,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96],84508831088242756199802536208⟩
private def r89 : CensusRow := ⟨225,249,1,inflateDecimalWeights 16 64 7 3875188374490422527888184832599878381046986127477602615388860582902125855002646997372214145499144374291287835176825446941182086322810581764051984205119482120079719190193590514621353650003614256832373319568912841439869790919024801260966868925902947320502675318183217412771412543574403387631553808368314215759373511738415124266919537462876186125808173722698283589569063655055943091475705109350857655572227864542211733930903916681932354564190837101286908894500590823539956464765966281,1023026,[24],16777216⟩
private def r90 : CensusRow := ⟨225,237,2,inflateDecimalWeights 16 64 7 3163264229488916686518225945420555228303816146601259864588297796223289381145027339119604918048797367841036053182861957563516019796927366611641142767842454895684673081023159618854143489206349775797742953289374553267201716142916459201876405736585642803333330046083890466694653408964670309563413793130372693809514892414534614748161773042756223432788817445856094966886025945074522618981114853587489711252158696419509737387661292308011845333672678544319620373641652033971542546076078959,824849,[4,8,12,16,28,32,36,44,48,52,56,64,68,72,76,84,92,96],84199346078421411131077759248⟩
private def r91 : CensusRow := ⟨225,231,1,inflateDecimalWeights 16 64 7 2855880304671351931769452589117413785599067340415018360012564904489175445624641129988917296938486567348469279906954444918814505286449053781744282026545889892964290354722334992120836466680168878254474480271169594630617436862222699966755951577311540767201180850492704296134428800108195263340951257501661803020679111687569859739423827634088819062179965310835705883917741075002367495062896478170328776093853776436281051074899381144378597946492325154343355756039529429542137616191197864,748509,[88],309485009821345068724781056⟩
private def r92 : CensusRow := ⟨232,234,1,inflateDecimalWeights 16 64 7 2891069299045348760021289057072233843977222017495109117741555150054262113185138880400937276144962896899558535806742346435541785961063601550030081304783909495599946205062045861865737973717311348490621754109087935528308303945179425881760175276532567112154245263503794232719779767865313825406639146322309663429480519807779645042514539664191778975826026459753459425620653992172056571801943586855506909584879846909367942669773579659614813242872886090750866666561994271822901825016304186,716161,[88],309485009821345068724781056⟩
private def r93 : CensusRow := ⟨235,237,1,inflateDecimalWeights 16 64 7 3082528883122447114715850008986285982296146292715665493183450486144642105429135505806320038645597369412344824798008926278565179969843352384155025168566766979027364273462473174083513125732031577789585549696651456937421863026795975781425280550231648962310275365775504670544332892140610990587610948121220418961126665326604850395627695726786764010085625599556474971579161017960129879366747423882991391101091858777686827925250400638081233123759843139577842097111243020927074383664911206,762406,[88],309485009821345068724781056⟩
private def r94 : CensusRow := ⟨238,249,2,inflateDecimalWeights 16 64 7 3555635527055663019179649160988479448250406458101794102897369094671374028932273556228765605933112011408450104899567894130441955481646199722576182635679290651290943232262334351647503775592480803778098320889401291188777558078886123652002527907415725335829941425858794148390940673748254232367386056220864760104335479477759645615798621444282271044925796514138408598683620600305192334691379204760694693091373371791949020320470802417255059161919936123649563814650621724623448250356340018,882093,[4,8,12,16,28,32,36,44,48,52,56,64,68,72,76,84,92,96],84199346078421411131077759248⟩
private def r95 : CensusRow := ⟨238,240,1,inflateDecimalWeights 16 64 7 3276656998566082660450607012686181820501279465457867790538288829238359697628565645958336698666419448050609902248723254355525792518135721494038505824415396655481683321385070445366037270461773708081849552773921808519597444124099046107110882837102019799614159711635450568433847306628492520278073082610791512770331309548802734641627548309349076820426732565902746895261143548177139447869052525402132315476846224923985753651153948554658367351362200902781712458392883560760423759763477528,802958,[88],309485009821345068724781056⟩
private def r96 : CensusRow := ⟨241,243,1,inflateDecimalWeights 15 64 7 5025153081801282791907154373179120463558717996524851092035421231771273743058418763544844371093709807867066815261838362518455647041186050441068970676622615012595455453402800282701458200460600296625059353002621330335792436066324925084728807288931603080589469125599429924921303700751477460965292679187534277871730896657064617522739039271153910645526365591142820495016350627425073444247122628324587652880968845520315404242034284167975181603643590185488397,623714,[88],309485009821345068724781056⟩
private def r97 : CensusRow := ⟨244,249,1,inflateDecimalWeights 16 64 7 3297824882775183783064433247183304495040410724324557183517580216079085477842520444495971871557537963792372412452249092897346215579885437544830200220949343030903196981996313736252173832702113611431557796448796376654661010110975225107647299468991495267220992143226914535054055472665350701313442559469910470514027317773823181604582112863830304525301428272150808319979273648810671232680041453104682802001358166964876231754707951645746707028055706939490337130693619188310168454718427990,784485,[88],309485009821345068724781056⟩
private def r98 : CensusRow := ⟨250,299,1,inflateDecimalWeights 17 64 7 3468477676706660193687913115405087641177133828499595667840172051745442863871792937118131402214820546061424376133275398470855459664140799422003831133049375244698104228988334434156275887325581893750580458599041393878767068213217182927102726025544311376182173178545847358014615198495035742808903412819767373354135265618704790908045625465544951529967870384507873792500531774574904664930352286556136231394955801683828864318074014602860045649666546998537640689149360476241854703102403234081798510132168270336074588195,1358254,[14,22,34,38,46,54,62,66,74,75,78,80,82,85,86,95,97],198192866771711366996122681344⟩
private def r99 : CensusRow := ⟨250,274,1,inflateDecimalWeights 17 64 7 2785050898552786897406259717546557447891958032995027017463058047948572857003092110427128463897513171942194133720397196064477971560555519448121220503971152045673480949016217746869105212191787587542786094632062418088406858591567512595788145101220930401469436777857905005639855112014225532028849282158269669589171035210528922822355852781671588522050700359771522216062180255612474522900379458473565116695976674713988980953524210953718107355664417585454818890120762541634262082836442709151570287015488681208223636166,1110947,[8,12,24,58,94,98],336719690685911665148730282240⟩
private def r100 : CensusRow := ⟨250,262,1,inflateDecimalWeights 17 64 7 2329189418285600055875214084556390634773032862686300790794609536657886152267770377322355190031213745465649799290174360533100585916989468575038507354256604483418226733788595014900517562312695263164405371268836844199076232963000058206793546890702649797237239544322777146390347973156598334134375945742910479918047651482409856483837421111001348291606151615329800418640530563394419179973124159163352069985601073346296848656760989105454290755466363355965230544514069061217087238434015208214388306689285502997203916549,935008,[4,16,28,32,36,44,48,52,56,64,68,72,76,84,92,96],84199346078421411131077754896⟩
private def r101 : CensusRow := ⟨250,256,1,inflateDecimalWeights 16 64 7 3170863614041763943310980156715559166131601451288390630752414193947697208144755995788231759207115935324051231884464871590159247910436598570115510285521281198604720910578948929921021196666741665520383566721153587554667670215351180659369871394890742753476464834251546147153471126394667035043173904086787986026295121409606766952429716408490139457263584288197748278535312747842451833134605154979563202832188377845685475174974497402749457236251347036405015114545815713193371901566915506,799886,[88],309485009821345068724781056⟩
private def r102 : CensusRow := ⟨257,262,1,inflateDecimalWeights 17 64 7 2152022254831199445216029130989256358872332041472022769202109217147907366569193674946915388208840315602320101749573892594400648892480248178092358720122830548870751249089657048595419754189611740079180704133870977674314099631683393756348728577417668656085291907456435284011846413245788426093795086238456837212366777766153956763664683137300740456105294562954819081575496734784263508971586624576454305738676156142536455184582702114107166302393333186799828409951212200317482993848067132779836603998902977375282533971,874134,[88],309485009821345068724781056⟩
private def r103 : CensusRow := ⟨263,274,2,inflateDecimalWeights 17 64 7 2457377561058698660944442278066816133102233575526957050765692627232661173199213516542286599259285884632317891730431758218939862667174857710496118986382104943767130317327127723075749849420972585599568716435712119930142770544889642949386860561304010064159199828583963071164495998315263084654679656208347493276260296681270671692750604655635532353905894324410406045606283204106853511213344452640976968750528353861670151739262702795096909543364130146333344884733992030189503448010794115072560548755906712645130655629,955053,[4,16,28,32,36,44,48,52,56,64,68,72,76,84,92,96],84199346078421411131077754896⟩
private def r104 : CensusRow := ⟨263,265,1,inflateDecimalWeights 16 64 7 3421891217933746527111122477148623804045110310600802046654356016563538295963775616094536414222125810316630489489473491278032496128317576837192825137076839528860600594611788862928229072125193139864395901879327871473873102754609508641231738868724825841080032497416442897011662242108388683113366670273177575697886902994540770343685787184124272954093377791571512368343162987158486053394426169599532206050928060017092906878607150278796123719314606398305902470668376905027297647380403762,805737,[88],309485009821345068724781056⟩
private def r105 : CensusRow := ⟨266,268,1,inflateDecimalWeights 17 64 7 2263841125336845073650062513087979571079039729074901569806316533941036120567848867868912008674453436360648637665617296367885203486595588628919453909538326257442558691830887249487790321010344508912855120081326517999651129460501989328614176497829248977556836245784851894582700407688861140566070441982494068348684651266801933397275575413052773812412848858483528318560564779560921085965195994991765168873583015429941789992863282112890086433284590202799813994935100459688309406459533633445240292648533463706164401935,846953,[88],309485009821345068724781056⟩
private def r106 : CensusRow := ⟨269,271,1,inflateDecimalWeights 17 64 7 2395455145798433927374308138784830631137346055914687606493326498475509419007018755314705788477856345050223011566851712387884989252641739639161134772790784617805255380875587757682465414630758253110292450377660332175676793810717988982312636078924789246421253300742540726207333311759449160072648951700383464347622405878127968476418548836279006107044156671493071274244745146530270937291890852520967415172175744244610352406335768941585936708369717735242165737329850555575158755052953121729980901655076783566172723238,902960,[88],309485009821345068724781056⟩
private def r107 : CensusRow := ⟨272,274,1,inflateDecimalWeights 16 64 7 3807222328998802392295396298318419840964754036152264172507323327442391173006125269733167298150590953470630164117155988557102679428556483543778565900498146088248414997984685742381557353756056439328974295106582555375478859474412605849554918462782650146393360227307957818267782326013995888492535011785787760901311678167592397062682275575231753827011371158057495546060630595813879398924873728979006520074314931933988332576948124703364858266507915426823767183305823470171146658488849935,776965,[88],309485009821345068724781056⟩
private def r108 : CensusRow := ⟨275,299,1,inflateDecimalWeights 17 64 7 3330012078084531561085346234219123474089692895167555614711591354864786818141655851429774460557244881017816318318155140566682422645208703815790267444342818694298839684803687157085727817585092890829319953505975275763360305101807100855602899564064715015389155182500128941745097581563278392248548156374567469240612070541235519872651701369744049575755469568330405730495977074592959288465660879104281168909595272311578934735901592583190988011015787371930569771894169729712755642152226617883372846862577120899418431201,1277958,[12,24,58,94,98],336719690685911665148730281984⟩
private def r109 : CensusRow := ⟨275,287,1,inflateDecimalWeights 17 64 7 2826805635169398449678468948924983592290483741274408368279863839974737113948645594609249747165905001463246407974076638874996965424455332311231035868497664281884830024832520811840821571853508345158782546129032400199380529654236454037214377712435977912982053981894624705763223423545732167702738981351077796082828402261912223927999585065619496201452919079803433143418822057243303712215587677538129430214828374670932434579538428891845580858139191097014306708846175287262884243647933210572740760230351105487525125308,1073748,[4,8,16,28,32,36,44,48,52,64,72,84,92],4971107711073384849819631888⟩
private def r110 : CensusRow := ⟨275,281,1,inflateDecimalWeights 17 64 7 2672429393227333275814820785550335610245831939313329224354417577405888468583795727673949349781958204824824914965057756377881173375585610238656838007334122063118912928893538189488817406810327002534414299159203188593865396381466280190887387144739632279436637694057114890231560402243460083837446361992760598349004278581474260383014262545838234352128521597036428299852511598498221823110863163092693115581572999986174776685094958794480871086396177629250321155757064558374363330215855605264754686471756979902649866661,968764,[56,68,76],75853083688687714172928⟩
private def r111 : CensusRow := ⟨275,278,1,inflateDecimalWeights 17 64 7 2502969059432741997276802573162127869117161405898443347259842386303578892330092890274160323741368772889668520843408605012634072943771173985309399847629400786011400671594271803671820645520421820311355176599739704466787044133503274638154658099085336260425299403287747871149923975988491674713907225989564097180493163308473349349763372563907366788903790743523748492424396774699759827908267491656410332708157943970997863938199864004411761128294636266796005070205674738641044815924525526363310857870631039562988787793,888783,[88,96],79537647524085682662268731392⟩
private def r112 : CensusRow := ⟨279,281,1,inflateDecimalWeights 17 64 7 2439359969459650919073854171877066732725977946356682082377602571356799868891501103424869690045876000193524889690288680640405189281230366979225806367944967221316585968666557600443615197498127732494505634023522026019214598815819272561048900425674957065107603696037962138841880651537029219999547885540371553278261688780358781170931213594161089301612735619990154571440619446592061012461262163726475958917998714509534771394682567765218567429558288703951531432225114942958919634763776967743332648386549133973028083996,927263,[88,96],79537647524085682662268731392⟩
private def r113 : CensusRow := ⟨282,287,1,inflateDecimalWeights 17 64 7 2545540780474540621206811525940218263586511830507265684849873783119767929697339648674696445977936324130548153271956174551189692401739431876814766479279325012755451613787755450597027304606378963959127230112546980167771283009382887342127899945430562825029774042796432507901666173532672689927109562963248097203293217202761378736891461195826098971891037609246229049662230622958756748362993976274568046445267858665344997317510265071260648784682184569808020184620443975569858131436632288459912722605292504496544553257,879828,[56,68,76,88,96],79537723377169371349982904320⟩
private def r114 : CensusRow := ⟨288,299,1,inflateDecimalWeights 17 64 7 2974387699014654607137474132651479226150091316945487374921531947204401141557903701048843123904051096888641945141701898184651624480359697835084699806453281477986360866944970563345525779422385658498034254463018225190888123627062598609983391739139754881984340104067657576231009336342981219551948137098492669542526028166341978153217276373846667755573662302450093385705700270809709072177855047440763085597535752611293505572666764138167974147578240185761350796056179940149866474782260799104769447732259084767746595912,1114510,[4,8,16,28,32,36,44,48,52,56,64,72,84,92],4971107711145442443857559824⟩
private def r115 : CensusRow := ⟨288,293,1,inflateDecimalWeights 17 64 7 2549487470449062483253548003943098458471718471615915273877898760156175489102286963742496011984963818669507896528231689578828289800382715981036667546216312056470615503188645943155944604173461756883329985891025219123281812479846092509006827003315507665044685450942481538193374531695497764895437225436772718843249392542074136898964767885118249175351524172800148291979868938139051408636127605705618560720458144622880438774530538148549476260437267900361459148825536430897370115923786865102556668200670514833064467080,948975,[68,76,88,96],79537723377097313755944976384⟩
private def r116 : CensusRow := ⟨294,299,1,inflateDecimalWeights 17 64 7 2875913717385873685193412592926057504836352268260852213011511720432053454286117583397625987860783852588014086523130796605558953887364998390541383132325306927406978532357800911700086953764207146849329532848376521252221866489965637317988999674763964686508301731790090646584228696276969516008522272304036746583543213179072862997955098956103604256161394134028000257965814269823432444968596143818223211381908546663497101272714381548789596237475595648995583524423416048766654932596641046604851417934723886555913657187,1047672,[68,76,96],79228238367275968687220195328⟩
private def r117 : CensusRow := ⟨294,296,1,inflateDecimalWeights 17 64 7 2669376221643712701884435885540979814723676756267583754507321662375243265383532992446614558007161796483618348782918392193370569404636055081582523565309219922910621269554096643981935552078641786702084056400760476329636010337508376587357481683341724609334535502174759131925536571581153592515167749988680310315190461977448124169067291605661110967025469234054676651787308197337486407412855227374172560007505025563426725076897991565610100345670656415396355978644516874737578205053213426285292126888354175448036809397,937986,[88],309485009821345068724781056⟩
private def r118 : CensusRow := ⟨297,297,1,inflateDecimalWeights 17 64 7 2678449636736928982322447707954001444607960889393623838769057255279696751583955930994278136489747333872388627392615684677957202985990429963919112781176360053395997202930903966156095520494670650398726214085066035534178524323011807928908048785597275720095925616588334188148072677706775919993583517822645850745915276782629390402388853312147669137743420576495672792590894330720558581083898354436779643023923493787011571152720074394859579558686964037791566237511378220876528811447765115875671478950457388009227031724,928665,[88],309485009821345068724781056⟩
private def r119 : CensusRow := ⟨298,298,2,inflateDecimalWeights 17 64 7 2485413698911074126604793293277525070725545305899614670321062923486117559871289759451591872853421036208260780927904527353551075576865978671342547500040897812148232626205635530956186825244238040645921761441592154725047412084087046915614729758622160482128187670394359416419028048057761874925482864097106167065948074793964133657220705112470939708974523990400496266997571263420637375196759211146704458217554230025466714807881182276141406577309098586094955888136726981054006863372139029438987047496558620162533233110,828305,[88],309485009821345068724781056⟩
private def r120 : CensusRow := ⟨299,299,2,inflateDecimalWeights 17 64 7 2595111300675097806885347068063850641701489470120159406768434526154452405829698437530456836054862955016902530063301565274421792678387458164801106888538941986995253006722287606562201629092712012469812158243677449697966896632621796328596422679079945522090014441056237375567862059197186053882984052395970552411997985447873939952468934834750406794166421030879174370126240632448677675721722336540700808799499537524675529120905920711006776116973928718975127397938963394471439674106380608202723154693973615086553271842,845961,[88],309485009821345068724781056⟩
private def g0 : List CensusRow := [r0,r39,r40]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g0OK : g0.all censusOK = true := by decide +kernel
private def g3 : List CensusRow := [r53,r57,r59]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g3OK : g3.all censusOK = true := by decide +kernel
private def g6 : List CensusRow := [r60,r61,r62]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g6OK : g6.all censusOK = true := by decide +kernel
private def g9 : List CensusRow := [r63,r64,r65]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g9OK : g9.all censusOK = true := by decide +kernel
private def g12 : List CensusRow := [r66,r67,r68]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g12OK : g12.all censusOK = true := by decide +kernel
private def g15 : List CensusRow := [r69,r70,r71]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g15OK : g15.all censusOK = true := by decide +kernel
private def g18 : List CensusRow := [r72,r73,r74]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g18OK : g18.all censusOK = true := by decide +kernel
private def g21 : List CensusRow := [r75,r76,r77]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g21OK : g21.all censusOK = true := by decide +kernel
private def g24 : List CensusRow := [r78,r79,r80]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g24OK : g24.all censusOK = true := by decide +kernel
private def g27 : List CensusRow := [r81,r82,r83]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g27OK : g27.all censusOK = true := by decide +kernel
private def g30 : List CensusRow := [r84,r85,r86]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g30OK : g30.all censusOK = true := by decide +kernel
private def g33 : List CensusRow := [r87,r88,r89]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g33OK : g33.all censusOK = true := by decide +kernel
private def g36 : List CensusRow := [r90,r91,r92]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g36OK : g36.all censusOK = true := by decide +kernel
private def g39 : List CensusRow := [r93,r94,r95]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g39OK : g39.all censusOK = true := by decide +kernel
private def g42 : List CensusRow := [r96,r97,r98]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g42OK : g42.all censusOK = true := by decide +kernel
private def g45 : List CensusRow := [r99,r100,r101]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g45OK : g45.all censusOK = true := by decide +kernel
private def g48 : List CensusRow := [r102,r103,r104]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g48OK : g48.all censusOK = true := by decide +kernel
private def g51 : List CensusRow := [r105,r106,r107]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g51OK : g51.all censusOK = true := by decide +kernel
private def g54 : List CensusRow := [r108,r109,r110]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g54OK : g54.all censusOK = true := by decide +kernel
private def g57 : List CensusRow := [r111,r112,r113]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g57OK : g57.all censusOK = true := by decide +kernel
private def g60 : List CensusRow := [r114,r115,r116]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g60OK : g60.all censusOK = true := by decide +kernel
private def g63 : List CensusRow := [r117,r118,r119]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g63OK : g63.all censusOK = true := by decide +kernel
private def g66 : List CensusRow := [r120]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem g66OK : g66.all censusOK = true := by decide +kernel
private def rawRows : List CensusRow := ((((g0 ++ g3) ++ (g6 ++ (g9 ++ g12))) ++ ((g15 ++ (g18 ++ g21)) ++ (g24 ++ (g27 ++ g30)))) ++ (((g33 ++ (g36 ++ g39)) ++ (g42 ++ (g45 ++ g48))) ++ ((g51 ++ (g54 ++ g57)) ++ (g60 ++ (g63 ++ g66)))))
set_option maxHeartbeats 16000000 in
private theorem allOK : rawRows.all censusOK = true := (appendCensus (appendCensus (appendCensus (appendCensus g0OK g3OK) (appendCensus g6OK (appendCensus g9OK g12OK))) (appendCensus (appendCensus g15OK (appendCensus g18OK g21OK)) (appendCensus g24OK (appendCensus g27OK g30OK)))) (appendCensus (appendCensus (appendCensus g33OK (appendCensus g36OK g39OK)) (appendCensus g42OK (appendCensus g45OK g48OK))) (appendCensus (appendCensus g51OK (appendCensus g54OK g57OK)) (appendCensus g60OK (appendCensus g63OK g66OK)))))
private def rows : List VerifiedThreeRow := certifyCensus rawRows allOK
private theorem cover0 : threeWindowMask 174 174 rows = 2^100-1 := by
  change threeWindowMask 174 174 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover1 : threeWindowMask 175 176 rows = 2^100-1 := by
  change threeWindowMask 175 176 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover2 : threeWindowMask 177 177 rows = 2^100-1 := by
  change threeWindowMask 177 177 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover3 : threeWindowMask 178 178 rows = 2^100-1 := by
  change threeWindowMask 178 178 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover4 : threeWindowMask 179 179 rows = 2^100-1 := by
  change threeWindowMask 179 179 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover5 : threeWindowMask 180 180 rows = 2^100-1 := by
  change threeWindowMask 180 180 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover6 : threeWindowMask 181 181 rows = 2^100-1 := by
  change threeWindowMask 181 181 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover7 : threeWindowMask 182 187 rows = 2^100-1 := by
  change threeWindowMask 182 187 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover8 : threeWindowMask 188 189 rows = 2^100-1 := by
  change threeWindowMask 188 189 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover9 : threeWindowMask 190 190 rows = 2^100-1 := by
  change threeWindowMask 190 190 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover10 : threeWindowMask 191 193 rows = 2^100-1 := by
  change threeWindowMask 191 193 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover11 : threeWindowMask 194 195 rows = 2^100-1 := by
  change threeWindowMask 194 195 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover12 : threeWindowMask 196 196 rows = 2^100-1 := by
  change threeWindowMask 196 196 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover13 : threeWindowMask 197 197 rows = 2^100-1 := by
  change threeWindowMask 197 197 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover14 : threeWindowMask 198 198 rows = 2^100-1 := by
  change threeWindowMask 198 198 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover15 : threeWindowMask 199 199 rows = 2^100-1 := by
  change threeWindowMask 199 199 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover16 : threeWindowMask 200 212 rows = 2^100-1 := by
  change threeWindowMask 200 212 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover17 : threeWindowMask 213 224 rows = 2^100-1 := by
  change threeWindowMask 213 224 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover18 : threeWindowMask 225 231 rows = 2^100-1 := by
  change threeWindowMask 225 231 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover19 : threeWindowMask 232 234 rows = 2^100-1 := by
  change threeWindowMask 232 234 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover20 : threeWindowMask 235 237 rows = 2^100-1 := by
  change threeWindowMask 235 237 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover21 : threeWindowMask 238 240 rows = 2^100-1 := by
  change threeWindowMask 238 240 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover22 : threeWindowMask 241 243 rows = 2^100-1 := by
  change threeWindowMask 241 243 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover23 : threeWindowMask 244 249 rows = 2^100-1 := by
  change threeWindowMask 244 249 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover24 : threeWindowMask 250 256 rows = 2^100-1 := by
  change threeWindowMask 250 256 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover25 : threeWindowMask 257 262 rows = 2^100-1 := by
  change threeWindowMask 257 262 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover26 : threeWindowMask 263 265 rows = 2^100-1 := by
  change threeWindowMask 263 265 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover27 : threeWindowMask 266 268 rows = 2^100-1 := by
  change threeWindowMask 266 268 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover28 : threeWindowMask 269 271 rows = 2^100-1 := by
  change threeWindowMask 269 271 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover29 : threeWindowMask 272 274 rows = 2^100-1 := by
  change threeWindowMask 272 274 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover30 : threeWindowMask 275 278 rows = 2^100-1 := by
  change threeWindowMask 275 278 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover31 : threeWindowMask 279 281 rows = 2^100-1 := by
  change threeWindowMask 279 281 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover32 : threeWindowMask 282 287 rows = 2^100-1 := by
  change threeWindowMask 282 287 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover33 : threeWindowMask 288 293 rows = 2^100-1 := by
  change threeWindowMask 288 293 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover34 : threeWindowMask 294 296 rows = 2^100-1 := by
  change threeWindowMask 294 296 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover35 : threeWindowMask 297 297 rows = 2^100-1 := by
  change threeWindowMask 297 297 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover36 : threeWindowMask 298 298 rows = 2^100-1 := by
  change threeWindowMask 298 298 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem cover37 : threeWindowMask 299 299 rows = 2^100-1 := by
  change threeWindowMask 299 299 (certifyCensus rawRows allOK) = 2^100-1
  rw [certifyCensusMask]
  decide +kernel
private theorem gridCover (p : ℕ) (pl : 174≤p) (pu : p<300) : ∃ l h, l≤p ∧ p≤h ∧ threeWindowMask l h rows=2^100-1 := by
  by_cases cut19 : p < 232
  ·
    by_cases cut9 : p < 190
    ·
      by_cases cut4 : p < 179
      ·
        by_cases cut2 : p < 177
        ·
          by_cases cut1 : p < 175
          ·
            exact ⟨174, 174, by omega, by omega, cover0⟩
          ·
            exact ⟨175, 176, by omega, by omega, cover1⟩
        ·
          by_cases cut3 : p < 178
          ·
            exact ⟨177, 177, by omega, by omega, cover2⟩
          ·
            exact ⟨178, 178, by omega, by omega, cover3⟩
      ·
        by_cases cut6 : p < 181
        ·
          by_cases cut5 : p < 180
          ·
            exact ⟨179, 179, by omega, by omega, cover4⟩
          ·
            exact ⟨180, 180, by omega, by omega, cover5⟩
        ·
          by_cases cut7 : p < 182
          ·
            exact ⟨181, 181, by omega, by omega, cover6⟩
          ·
            by_cases cut8 : p < 188
            ·
              exact ⟨182, 187, by omega, by omega, cover7⟩
            ·
              exact ⟨188, 189, by omega, by omega, cover8⟩
    ·
      by_cases cut14 : p < 198
      ·
        by_cases cut11 : p < 194
        ·
          by_cases cut10 : p < 191
          ·
            exact ⟨190, 190, by omega, by omega, cover9⟩
          ·
            exact ⟨191, 193, by omega, by omega, cover10⟩
        ·
          by_cases cut12 : p < 196
          ·
            exact ⟨194, 195, by omega, by omega, cover11⟩
          ·
            by_cases cut13 : p < 197
            ·
              exact ⟨196, 196, by omega, by omega, cover12⟩
            ·
              exact ⟨197, 197, by omega, by omega, cover13⟩
      ·
        by_cases cut16 : p < 200
        ·
          by_cases cut15 : p < 199
          ·
            exact ⟨198, 198, by omega, by omega, cover14⟩
          ·
            exact ⟨199, 199, by omega, by omega, cover15⟩
        ·
          by_cases cut17 : p < 213
          ·
            exact ⟨200, 212, by omega, by omega, cover16⟩
          ·
            by_cases cut18 : p < 225
            ·
              exact ⟨213, 224, by omega, by omega, cover17⟩
            ·
              exact ⟨225, 231, by omega, by omega, cover18⟩
  ·
    by_cases cut28 : p < 269
    ·
      by_cases cut23 : p < 244
      ·
        by_cases cut21 : p < 238
        ·
          by_cases cut20 : p < 235
          ·
            exact ⟨232, 234, by omega, by omega, cover19⟩
          ·
            exact ⟨235, 237, by omega, by omega, cover20⟩
        ·
          by_cases cut22 : p < 241
          ·
            exact ⟨238, 240, by omega, by omega, cover21⟩
          ·
            exact ⟨241, 243, by omega, by omega, cover22⟩
      ·
        by_cases cut25 : p < 257
        ·
          by_cases cut24 : p < 250
          ·
            exact ⟨244, 249, by omega, by omega, cover23⟩
          ·
            exact ⟨250, 256, by omega, by omega, cover24⟩
        ·
          by_cases cut26 : p < 263
          ·
            exact ⟨257, 262, by omega, by omega, cover25⟩
          ·
            by_cases cut27 : p < 266
            ·
              exact ⟨263, 265, by omega, by omega, cover26⟩
            ·
              exact ⟨266, 268, by omega, by omega, cover27⟩
    ·
      by_cases cut33 : p < 288
      ·
        by_cases cut30 : p < 275
        ·
          by_cases cut29 : p < 272
          ·
            exact ⟨269, 271, by omega, by omega, cover28⟩
          ·
            exact ⟨272, 274, by omega, by omega, cover29⟩
        ·
          by_cases cut31 : p < 279
          ·
            exact ⟨275, 278, by omega, by omega, cover30⟩
          ·
            by_cases cut32 : p < 282
            ·
              exact ⟨279, 281, by omega, by omega, cover31⟩
            ·
              exact ⟨282, 287, by omega, by omega, cover32⟩
      ·
        by_cases cut35 : p < 297
        ·
          by_cases cut34 : p < 294
          ·
            exact ⟨288, 293, by omega, by omega, cover33⟩
          ·
            exact ⟨294, 296, by omega, by omega, cover34⟩
        ·
          by_cases cut36 : p < 298
          ·
            exact ⟨297, 297, by omega, by omega, cover35⟩
          ·
            by_cases cut37 : p < 299
            ·
              exact ⟨298, 298, by omega, by omega, cover36⟩
            ·
              exact ⟨299, 299, by omega, by omega, cover37⟩
private theorem sector {n K : ℕ} (lb : 9 ≤ K) (ub : K ≤ 11) (lower : 10^(K-1) ≤ n) (upper : n < 10^K)
    (pl : 174 ≤ n / 10^(K-3)) (pu : n / 10^(K-3) < 300) : (∑ d ∈ n.divisors, digitProd (n/d)) < n := by
  obtain ⟨l,h,ap,bp,W⟩ := gridCover (n / 10^(K-3)) pl pu
  have bits : (windowMask l h (rows.map (fun r => r.atWidth K lb ub))).testBit (n%100) = true := by
    rw [threeWindow_atWidth,W,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt n (by decide : 0<100))
  obtain ⟨r,_,lP,hP,gate⟩ := covered_by_verified (window_implies ap bp bits)
  exact groupGate_sound (by omega : 4+4≤K) r.k_le (by omega) (le_refl K) (le_refl K) lower rfl lP hP gate
end RecordDigitBoundGrouped.Band9_11

theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro n K lb ub lower upper down up
  have head := RecordDigitBoundGrouped.threeDigitHeadRange (show 3≤K by omega) lower upper
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBoundGrouped.Band9_11.sector lb ub lower upper down up
