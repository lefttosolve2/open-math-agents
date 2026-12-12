import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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


-- Draft not kernel checked yet. Appends to grouped-band semantic source. Avoid concurrent heavy run.

namespace RecordDigitBoundGrouped
open Finset RecordDigitBound LTS_A093811Padded

theorem digitSumBelow_mono {a b:ℕ} (h:a≤b) : digitSumBelow a≤digitSumBelow b := by
  rw [←digitSumBelow_eq,←digitSumBelow_eq]
  exact sum_le_sum_of_subset (Icc_subset_Icc_right h)

def finiteLowCap (w x:ℕ) : ℕ→ℕ := compactSuffixCap w x
def finiteLowMass (w x:ℕ) : ℕ := sumRangeNat (finiteLowCap w x) (10^w)
def finiteLowPack (w x:ℕ) : ℕ := zpack (10^w) bandBase (finiteLowCap w x)
def finiteValue (w H Z:ℕ) : ℕ := (H*Z)/bandBase^(10^w-1)%bandBase
def finiteHigh (J k w cut lo hi:ℕ) : ℕ :=
  fastRaw lo hi J k w cut (fun i=>bandBase^(10^w-1-i))
def finiteMass (J k w cut lo hi:ℕ) : ℕ :=
  fastRaw lo hi J k w cut (fun _=>1)

def finiteGroupGate (K t J k w cut lo hi x:ℕ) : Bool :=
  decide (finiteMass J k w cut lo hi*finiteLowMass w x<bandBase) &&
  decide (finiteValue w (finiteHigh J k w cut lo hi) (finiteLowPack w x)*9^(K-(t+(J-1)+w))+
         digitSumBelow (((hi+1)*10^(K-t)-1)/10^J)<lo*10^(K-t))

theorem finiteGroupGate_sound {K t J k w cut lo hi p n:ℕ}  
    (ts:1≤t) (wp:1≤w) (room:t+(J-1)+w≤K) (hw:k+w≤J) (hl:k≤cut)
    (lower:10^(K-1)≤n) (head:n/10^(K-t)=p) (lP:lo≤p) (hP:p≤hi)
    (gate:finiteGroupGate K t J k w cut lo hi (n%10^w)=true) :
    (∑ d∈n.divisors,digitProd (n/d))<n := by
  let x := n%10^w
  change finiteGroupGate K t J k w cut lo hi x=true at gate
  simp only [finiteGroupGate,Bool.and_eq_true,decide_eq_true_eq] at gate
  have mw : 2≤(10:ℕ)^w := (by decide : (2:ℕ)≤10^1).trans (Nat.pow_le_pow_right (by decide) wp)
  have C := packed_fastRaw (l:=lo) (h:=hi) (J:=J) (k:=k) (w:=w) (cut:=cut) (B:=bandBase)
    hl mw (by decide) (finiteLowCap w x) gate.1
  have hb : finiteValue w (finiteHigh J k w cut lo hi) (finiteLowPack w x) =
      fastRaw lo hi J k w cut (finiteLowCap w x) := C
  have cap : rawScoreW w p J (n%10^w)≤fastRaw lo hi J k w cut (finiteLowCap w x) :=
    raw_le_grouped lP hP hw hl _ (fun u _=>compactSuffixCap_upper w x u)
  apply h1_gridDigitSum_gate ts room lower head cap
  rw [←hb]
  have sub : (((p+1)*10^(K-t)-1)/10^J) ≤ (((hi+1)*10^(K-t)-1)/10^J) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hP 1)) _)
  exact ((Nat.add_le_add_left (digitSumBelow_mono sub) _).trans_lt gate.2).trans_le
    (Nat.mul_le_mul_right _ lP)

end RecordDigitBoundGrouped


namespace RecordDigitBound
def knownSmallZVec : List ℕ := [21567440137,619280625680,590139115040,483452260400,447364892480,344949018704,307191425120,206426902640,164417202560,70598537360]
def knownSmallMVec : List ℕ := [37,20,50,20,50,29,50,20,50,20]
def knownSmallZ (x:ℕ) : ℕ := inflateDecimalWeights 4 64 4 (knownSmallZVec.getD x 0)
def knownSmallM (x:ℕ) : ℕ := knownSmallMVec.getD x 0
private theorem short_Z_eq_0 : RecordDigitBoundGrouped.finiteLowPack 1 0=knownSmallZ 0 := by decide +kernel
private theorem short_M_eq_0 : RecordDigitBoundGrouped.finiteLowMass 1 0=knownSmallM 0 := by decide +kernel
private theorem short_Z_eq_1 : RecordDigitBoundGrouped.finiteLowPack 1 1=knownSmallZ 1 := by decide +kernel
private theorem short_M_eq_1 : RecordDigitBoundGrouped.finiteLowMass 1 1=knownSmallM 1 := by decide +kernel
private theorem short_Z_eq_2 : RecordDigitBoundGrouped.finiteLowPack 1 2=knownSmallZ 2 := by decide +kernel
private theorem short_M_eq_2 : RecordDigitBoundGrouped.finiteLowMass 1 2=knownSmallM 2 := by decide +kernel
private theorem short_Z_eq_3 : RecordDigitBoundGrouped.finiteLowPack 1 3=knownSmallZ 3 := by decide +kernel
private theorem short_M_eq_3 : RecordDigitBoundGrouped.finiteLowMass 1 3=knownSmallM 3 := by decide +kernel
private theorem short_Z_eq_4 : RecordDigitBoundGrouped.finiteLowPack 1 4=knownSmallZ 4 := by decide +kernel
private theorem short_M_eq_4 : RecordDigitBoundGrouped.finiteLowMass 1 4=knownSmallM 4 := by decide +kernel
private theorem short_Z_eq_5 : RecordDigitBoundGrouped.finiteLowPack 1 5=knownSmallZ 5 := by decide +kernel
private theorem short_M_eq_5 : RecordDigitBoundGrouped.finiteLowMass 1 5=knownSmallM 5 := by decide +kernel
private theorem short_Z_eq_6 : RecordDigitBoundGrouped.finiteLowPack 1 6=knownSmallZ 6 := by decide +kernel
private theorem short_M_eq_6 : RecordDigitBoundGrouped.finiteLowMass 1 6=knownSmallM 6 := by decide +kernel
private theorem short_Z_eq_7 : RecordDigitBoundGrouped.finiteLowPack 1 7=knownSmallZ 7 := by decide +kernel
private theorem short_M_eq_7 : RecordDigitBoundGrouped.finiteLowMass 1 7=knownSmallM 7 := by decide +kernel
private theorem short_Z_eq_8 : RecordDigitBoundGrouped.finiteLowPack 1 8=knownSmallZ 8 := by decide +kernel
private theorem short_M_eq_8 : RecordDigitBoundGrouped.finiteLowMass 1 8=knownSmallM 8 := by decide +kernel
private theorem short_Z_eq_9 : RecordDigitBoundGrouped.finiteLowPack 1 9=knownSmallZ 9 := by decide +kernel
private theorem short_M_eq_9 : RecordDigitBoundGrouped.finiteLowMass 1 9=knownSmallM 9 := by decide +kernel
theorem knownSmallZ_spec {x:ℕ} (h:x<10) : RecordDigitBoundGrouped.finiteLowPack 1 x=knownSmallZ x := by
  interval_cases x
  · exact short_Z_eq_0
  · exact short_Z_eq_1
  · exact short_Z_eq_2
  · exact short_Z_eq_3
  · exact short_Z_eq_4
  · exact short_Z_eq_5
  · exact short_Z_eq_6
  · exact short_Z_eq_7
  · exact short_Z_eq_8
  · exact short_Z_eq_9
theorem knownSmallM_spec {x:ℕ} (h:x<10) : RecordDigitBoundGrouped.finiteLowMass 1 x=knownSmallM x := by
  interval_cases x
  · exact short_M_eq_0
  · exact short_M_eq_1
  · exact short_M_eq_2
  · exact short_M_eq_3
  · exact short_M_eq_4
  · exact short_M_eq_5
  · exact short_M_eq_6
  · exact short_M_eq_7
  · exact short_M_eq_8
  · exact short_M_eq_9
end RecordDigitBound



namespace RecordDigitBoundPure
structure PrefixMaskRow (Claim : Nat → Nat → Prop) where
  lo : Nat
  hi : Nat
  mask : Nat
  sound : ∀ {p x : Nat}, lo ≤ p → p ≤ hi → mask.testBit x = true → Claim p x

def oneCell {Claim : Nat→Nat→Prop} (p x:Nat) (h:Claim p x) : PrefixMaskRow Claim where
  lo:=p
  hi:=p
  mask:=2^x
  sound:=by
    intro P X l r m
    have ep : P=p := Nat.le_antisymm r l
    rw [Nat.testBit_two_pow] at m
    have ex : x=X := of_decide_eq_true m
    simpa only [ep,←ex] using h

def prefixWindowMask {Claim:Nat→Nat→Prop} (a b:Nat) : List (PrefixMaskRow Claim) → Nat
  | []=>0
  | r::rs=>(if r.lo≤a ∧ b≤r.hi then r.mask else 0) ||| prefixWindowMask a b rs

theorem prefixWindowSound {Claim:Nat→Nat→Prop} (rs:List (PrefixMaskRow Claim))
    {a b p x:Nat} (l:a≤p) (u:p≤b)
    (c:(prefixWindowMask a b rs).testBit x=true) : Claim p x := by
  induction rs with
  | nil => simp [prefixWindowMask] at c
  | cons r rs ih =>
    simp only [prefixWindowMask,Nat.testBit_or,Bool.or_eq_true] at c
    rcases c with first | rest
    · by_cases inside:r.lo≤a ∧ b≤r.hi
      · exact r.sound (Nat.le_trans inside.1 l) (Nat.le_trans u inside.2) (by simpa [inside] using first)
      · simp [inside] at first
    · exact ih rest

theorem prefixMaskComplete {Claim:Nat→Nat→Prop} (rs:List (PrefixMaskRow Claim))
    {plo phi M p x:Nat} (hp0:plo≤p) (hp1:p<phi) (hx:x<M)
    (check:∀ p, plo≤p→p<phi→∃ a b, a≤p ∧ p≤b ∧ prefixWindowMask a b rs=2^M-1) :
    Claim p x := by
  obtain ⟨a,b,l,u,e⟩ := check p hp0 hp1
  apply prefixWindowSound rs l u
  rw [e,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hx

private def controlRows : List (PrefixMaskRow (fun p x=>p=7 ∧ x<2)) :=
  [oneCell 7 0 (by decide),oneCell 7 1 (by decide)]

end RecordDigitBoundPure

-- Separate pure metadata so Boolean coverage checks have no free proof variables in the anticipated platform shard.
namespace RecordDigitBoundPure

structure PrefixMaskData where
  lo : Nat
  hi : Nat
  mask : Nat

def PrefixMaskRow.toData {Q:Nat→Nat→Prop} (r:PrefixMaskRow Q) : PrefixMaskData :=
  ⟨r.lo,r.hi,r.mask⟩

def dataWindowMask (a b:Nat) : List PrefixMaskData → Nat
  | []=>0
  | r::rs=>(if r.lo≤a ∧ b≤r.hi then r.mask else 0) ||| dataWindowMask a b rs

theorem prefixWindowMask_eq_toData {Q:Nat→Nat→Prop} (a b:Nat) (rows:List (PrefixMaskRow Q)) :
    prefixWindowMask a b rows=dataWindowMask a b (rows.map PrefixMaskRow.toData) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    let m := if r.lo≤a ∧ b≤r.hi then r.mask else 0
    change m ||| prefixWindowMask a b rs = m ||| dataWindowMask a b (rs.map PrefixMaskRow.toData)
    rw [ih]

theorem prefixMaskCompleteOfData {Claim:Nat→Nat→Prop} (rows:List (PrefixMaskRow Claim))
    (data:List PrefixMaskData) (e:rows.map PrefixMaskRow.toData=data)
    {plo phi M p x:Nat} (hp0:plo≤p) (hp1:p<phi) (hx:x<M)
    (check:∀ p, plo≤p→p<phi→∃ a b, a≤p ∧ p≤b ∧ dataWindowMask a b data=2^M-1) :
    Claim p x := by
  apply prefixMaskComplete rows hp0 hp1 hx
  intro q l u
  obtain ⟨a,b,aq,bq,C⟩ := check q l u
  refine ⟨a,b,aq,bq,?_⟩
  rwa [prefixWindowMask_eq_toData,e]

end RecordDigitBoundPure

-- Uncompiled integration draft after grouped baseline, small semantics, small suffix table, and checked pure prefix seam. This adds a common row type for exact finite main and residual regions.

namespace RecordDigitBoundGrouped
open RecordDigitBound RecordDigitBoundPure Finset LTS_A093811Padded

def SmallClaim (K t w p x:ℕ) : Prop :=
  ∀ n:ℕ, 10^(K-1)≤n → n<10^K → n/10^(K-t)=p → n%10^w=x →
    (∑ d∈n.divisors,digitProd (n/d))<n

abbrev VerifiedSmall (K t w:ℕ) := PrefixMaskRow (SmallClaim K t w)

def knownFiniteLowPack (w x:ℕ) : ℕ := if w=1 then knownSmallZ x else knownZ x
def knownFiniteLowMass (w x:ℕ) : ℕ := if w=1 then knownSmallM x else knownM x

theorem finiteLowPack_eq {w x:ℕ} (hw:w=1 ∨ w=2) (hx:x<10^w) :
    finiteLowPack w x=knownFiniteLowPack w x := by
  rcases hw with rfl|rfl
  · rw [knownFiniteLowPack,if_pos rfl]
    exact knownSmallZ_spec hx
  · rw [knownFiniteLowPack,if_neg (by decide)]
    change lowPack x=knownZ x
    exact zSpec hx

theorem finiteLowMass_eq {w x:ℕ} (hw:w=1 ∨ w=2) (hx:x<10^w) :
    finiteLowMass w x=knownFiniteLowMass w x := by
  rcases hw with rfl|rfl
  · rw [knownFiniteLowMass,if_pos rfl]
    exact knownSmallM_spec hx
  · rw [knownFiniteLowMass,if_neg (by decide)]
    change lowMass x=knownM x
    exact mSpec hx

def smallLiteralGate (K t J w lo hi H M x:ℕ) : Bool :=
  decide (M*knownFiniteLowMass w x<bandBase) &&
  decide (finiteValue w H (knownFiniteLowPack w x)*9^(K-(t+(J-1)+w))+
         digitSumBelow (((hi+1)*10^(K-t)-1)/10^J)<lo*10^(K-t))

def mkVerifiedSmallLiteral {K t J k w cut lo hi H M:ℕ}
    (xs:List ℕ) (mask:ℕ) (maskP:mask=suffixBits xs)
    (ts:1≤t) (wp:1≤w) (room:t+(J-1)+w≤K) (hk:k+w≤J) (hl:k≤cut)
    (small:w=1 ∨ w=2)
    (hH:finiteHigh J k w cut lo hi=H) (hM:finiteMass J k w cut lo hi=M)
    (ck:xs.all (fun x=>decide (x<10^w) && smallLiteralGate K t J w lo hi H M x)=true) :
    VerifiedSmall K t w where
  lo:=lo
  hi:=hi
  mask:=mask
  sound:=by
    intro p x l u bit n lower _ head tail
    rw [maskP] at bit
    have mem : x∈xs := (suffixBits_spec xs x).1 bit
    have p := List.all_eq_true.mp ck x mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at p
    have G : finiteGroupGate K t J k w cut lo hi x=true := by
      rw [finiteGroupGate,hH,hM,finiteLowPack_eq small p.1,finiteLowMass_eq small p.1]
      exact p.2
    exact finiteGroupGate_sound ts wp room hk hl lower head l u (by simpa only [tail] using G)

def residualRow {K t w p x:ℕ} (h:SmallClaim K t w p x) : VerifiedSmall K t w :=
  oneCell p x h

theorem smallCoverComplete {K w n:ℕ} (hK:3≤K)
    (lo:10^(K-1)≤n) (hi:n<10^K) (rows:List (VerifiedSmall K 3 w))
    (cover : ∀ p,100≤p→p<1000→∃ a b,a≤p ∧ p≤b ∧ prefixWindowMask a b rows=2^(10^w)-1) :
    (∑ d∈n.divisors,digitProd (n/d))<n := by
  let p:=n/10^(K-3)
  let x:=n%10^w
  have hp : 100≤p ∧ p<1000 := threeDigitHeadRange hK lo hi
  have hx : x<10^w := Nat.mod_lt _ (Nat.pow_pos (by decide))
  exact (prefixMaskComplete rows hp.1 hp.2 hx cover) n lo hi rfl rfl

end RecordDigitBoundGrouped




namespace RecordDigitBoundGrouped.SmallBand8_300_999
open RecordDigitBound RecordDigitBoundGrouped Finset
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
  r.xs.all (fun x => decide (x<100) && smallLiteralGate 8 3 4 2 r.l r.h r.w r.m x)

private def liftCensus (r : CensusRow) (ok : censusOK r=true) : VerifiedSmall 8 3 2 := by
  simp only [censusOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hw : groupHigh 4 r.k r.l r.h = r.w := (groupHigh_eq_fast _ _ _ _).trans ok.1.1.2
  have hm : groupMass 4 r.k r.l r.h = r.m := (groupMass_eq_fast _ _ _ _).trans ok.1.2
  exact mkVerifiedSmallLiteral (K:=8) (t:=3) (J:=4) (k:=r.k) (w:=2) (cut:=r.k+1) (lo:=r.l) (hi:=r.h) (H:=r.w) (M:=r.m) r.xs r.mask ok.1.1.1.1 (by decide) (by decide) (by decide) ok.1.1.1.2 (by omega) (by decide) hw hm ok.2

private def certifyCensus (rs : List CensusRow) (ok : rs.all censusOK = true) : List (VerifiedSmall 8 3 2) :=
  match rs with
  | [] => []
  | r::ss =>
    have pair : censusOK r = true ∧ ss.all censusOK = true := by simpa only [List.all_cons,Bool.and_eq_true] using ok
    liftCensus r pair.1 :: certifyCensus ss pair.2

private theorem appendCensus {as bs : List CensusRow}
    (h1 : as.all censusOK = true) (h2 : bs.all censusOK = true) :
    (as++bs).all censusOK = true := by simp only [List.all_append,h1,h2,Bool.true_and]
private def r42 : CensusRow := ⟨400,499,1,inflateDecimalWeights 18 64 7 3675375303325603358262504624904087003891562909394215309778977345398875420087301537937525843836226287275990831167901074655896361621443610224606392564895110171847826948650688965068380666488118717292964180963181885652716468616683428557899695613846808156278591259262581706120319977865317854238914478173400381690286766179673894866731436299847175799527733509223824783382783970510814549683468581772777854822271471857530767752982537843138754542597575577131855244582782273678664676375131651555295163086327624441452446358080787103963561462132166112329,2203454,[0,1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,40,41,42,43,45,46,47,49,50,51,53,54,55,57,59,60,61,62,63,65,66,67,69,70,71,73,75,77,79,80,81,82,83,85,87,89,90,91,93,95,97,99],846344386080698808745114660591⟩
private def r43 : CensusRow := ⟨400,449,1,inflateDecimalWeights 17 64 7 4887061986208804474840768671063962295991148039793257937288960417237842577749128109391801518664165429607359129177031667946718432039918353064146468862197812841833279177690505275299431648921644487768128412417232460547443601353662645532308143031439446440430198780145181395825207169925241310932806043730701086429932664373056983116588646016416506253619864185170289160670232044324308942452085618317741911810613295001668581996290348934583131198867760426207175044994527195442070321647994489331672955925462593885586073194,1703373,[58,74,78,86,94,98],336797383059287836551769227264⟩
private def r44 : CensusRow := ⟨400,424,1,inflateDecimalWeights 16 64 7 7023617001264615600388801552225863418867880264044570591840169577321267995171871487071503357713726675605559837043451463434850969929365156483029834450986144815706411546011768929934986679582098256786089496224059374278972671661533017475994788130355979694919503455941231923369004873758384268636789403315390041038918192690322420537996251596122492145397248236357756036755084769467041694546701023163607362372770688543535574017418720128033182611044780193120899703974443693791869572865137761,1326971,[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96],84508831088242756199819317520⟩
private def r45 : CensusRow := ⟨425,449,2,inflateDecimalWeights 17 64 7 3347168660300954155132456676627700047448766323364124722111436760043681107033499092378025569811885778293499821677455466655673976275089815384121361910855801438688136910886267973887367395805845584578622402857539135378828665710645387378496382857068033581891615826256009428257150186480729412597068953025251719872706865937354054369942971736130959007404928319582242276473609837891165592484810387608713650376867875467331437093102174854573411458400913676298956878859218419494352326038731042615674511347658202643995435154,1438919,[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,92,96],84199346078421411131094536464⟩
private def r46 : CensusRow := ⟨425,437,1,inflateDecimalWeights 17 64 7 3729311680414734620228883236973302562808329010915548783799063451693566535223475817406184557942122873586073857868238122600972286974788947418749411774935323712735465397597654235290773629782492440890371866005224708025892160538770406087934425687949224513338845407989597139783582950650927041999309377610979180600693080597979245211164569031488619522567235560603800481020844977771425516730081021175079209752782896941930931045401029688014741024831973977578458987177696436144900547209954213559315369042793031016193728272,1275584,[88],309485009821345068724781056⟩
private def r47 : CensusRow := ⟨438,449,1,inflateDecimalWeights 17 64 7 3799978031808987135650429926844598940542409128726307731075630504110889227865465079461907160550734686705189737799195598432831296850043117364285484376292861338979243310839364902208530578380793456522615577112808229008310105352375729584718732345818356316921567505518293920871038022691798892164169071506530631463675230205816248796906584314576233434047427144887308256474711097613862676216280207319350502107522294916808925021599053257445050955961010600139866528471788046903667019457241144345070827947335843357921649266,1434031,[88],309485009821345068724781056⟩
private def r48 : CensusRow := ⟨450,499,1,inflateDecimalWeights 18 64 7 3345583923132946861174704639884994993106121959787436850741917792706387652033091568358537396427871694823508638351557365821937177428894542077492817743290298916373594680750561358836845525218911516489305344540388419060435160431743412730344610175546505123570306958230799715005197015793489572744993544928619549169521817362062669690532459147908539148552491532214679601332493045539302232411699440222090127158177257395421955471691914803071555803114973226925839898697133249325577270605886082688780120508261091687528743904897800196759615569577825022514,2042485,[58,74,78,86,94],19884733002230486177593425920⟩
private def r49 : CensusRow := ⟨450,474,2,inflateDecimalWeights 18 64 7 2473872109955291960570758983237035303311621310972811736627986069883692596757158320356797195652419233706244218322328895798535620669287489245973629624530630944091376201755514772907692867380443828198413377643960025078485398241530636671262793010716545089888191068078151442617282780150030903550022270372972157846521124891164265852185065645028652636019484433875151130582572281304708928987447276964547880307920957356601325645485687170192683811893462070597557964716357724518155264514725175668248468483875043029428633449523724998918151144052011574461,1547517,[4,8,12,16,24,28,32,36,44,48,52,56,64,72,84,92,98],321883757768202792818050142480⟩
private def r50 : CensusRow := ⟨450,462,1,inflateDecimalWeights 18 64 7 2365367503049762113718727109526147164032632667993409124866664679727164764348507867118130828629002496044184313239766882880293020368149131373830308883448736928142305667276627869582058461341260382083010617418780455988881415533171654778955558643035979027192615775557575837536655404443325127197466338905852718146570889133911731381308510322540415213025754652836568195168428925624665683151720803956600817868421130412475839939790829121797362089267404339384937545089055061981167221863766677224798369304711955954119247427669283384009549627960187691908,1383230,[68,76,96],79228238367275968687220195328⟩
private def r51 : CensusRow := ⟨450,456,1,inflateDecimalWeights 17 64 7 3374203418955202581674849372776484211097469477984234806916180397156179279014784145363655811913493464195443544567347468059239411815708614265078289256489907724380418125736765009561064468078859115970241908600866715209030141496660893642259521820592002008953623992194941514500408390690772995659111200020765565332124694325796359525629324268344246667449320773785070221518172696982723425172238884299205780374950970165115821411611782638859071866758457447069229040474385909411001212703731141498282927056413181199298470055,1195423,[88],309485009821345068724781056⟩
private def r52 : CensusRow := ⟨457,462,1,inflateDecimalWeights 18 64 7 2246533584236540433776346288477945414691763036564985650873543802785115169093795608479460394912491405539875449252651940943809152076639409358211048779520139458712784650642407991570808167803418629220545817245716497246954357547788093232871403869003486934376587282638496135754465968245178176445816022830201229079742488992791312144846602975114222967175189844570207996028694691208210960170459216333021715606068459681354147211710867549919732932701737466648710806790563153180063237450860488707701045842550763054477259870852441370364409812382613512935,1323187,[88],309485009821345068724781056⟩
private def r53 : CensusRow := ⟨463,474,1,inflateDecimalWeights 18 64 7 2449069131141179750054451448884049780421361115133685597733157752762645183430382955315498432991580943923240697923170863564768284301049800955324779763451868918789134109073577849212699944348148702164465792098299777137548727096654032623656641258485331599622900150346107484515534072860706599616530907944213438320248582860230909327161684497345863971337046939041199962594029955864313461900275020105670476050482501025857285659351105432366189305156745672511659952995913601446790947282894019957519467341013987395105893824449322044487933430342828435362,1517790,[68],295147905179352825856⟩
private def r54 : CensusRow := ⟨463,468,1,inflateDecimalWeights 18 64 7 2204841786059158182949222064087664518102655646241241919078672596238243875142007976161530410443091967595567247580637568688184584346375032241179229233657121541220024011647808838757226753624592161475529433504757572131545697628775823129796770262243503526619830829309021914250429457365983353836715574638155139257662300224670325804121320987021820307951012106320010026302071060834985432556173903936659179903614360985971770971477109999381092878666909516755360836392996387938555194912327552653658550407056604819913625507558404773426454112356652295418,1350619,[76,88,96],79537723081949408576592150528⟩
private def r55 : CensusRow := ⟨469,474,1,inflateDecimalWeights 18 64 7 2393195384910192492283377897703129233139530210448303000920848706824982823582690985570516329692815542249074633750305222801902238094239531156615148336661402956997641497650662956254196981516118428434227226833953792390033677892902609054145599052350233851825021450704363406878992729667141725087913643915296859383865066478457956471320128523877432489306883584062174069210949877021372275455347632678057205635885122949223420934133080874826161954802650703200199759289527639938448522679578259965386884781562170221743189114000604102673707435833728181973,1431779,[76,96],79228238072128063507867369472⟩
private def r56 : CensusRow := ⟨469,471,1,inflateDecimalWeights 18 64 7 2284718550729482007949673132608866696109334957413683140257643049999495902486961042884688644151518485004793610481166473039531935405571616524411835959324275292730301581684381864442291834855893053197987966554522222401935339410698902972354867622705324774862572987054870213471687589335188129763856387374366900349251458810767467715668642235690189800163001529308285500777159949172264971699677403806759850155835855935304842612454830574199392056746270177207053353916512931284436350314623279467434578344118671265499348640955788869484630073808505284055,1343496,[88],309485009821345068724781056⟩
private def r57 : CensusRow := ⟨472,474,1,inflateDecimalWeights 17 64 7 3704007621667956422914702565320663860935798966534519197337111953397909991715495824673646235021267753787554613831490355689391713708625649461047132755149586872722983257871010453806406873179476881767631143731631016344584509861804133566680138309396503178946261484547439080130315444935011106141259740497504173679435191571291606800833597888265968429016090943257518511370695034459258917400347917856200020663143144167304901350966182462090237453740743891007743490204637568109354694666422388197197471963560661923886540334,1301229,[88],309485009821345068724781056⟩
private def r58 : CensusRow := ⟨475,499,2,inflateDecimalWeights 18 64 7 3080115078093701932737004675360168493780731574049029972640158042106013166396009719406767229129551568430253308915117519871499522413514857400934945351663474372561896476269345987727549576502169247698556090588915407060065184452030058120828522337405534747920127181957087607198113742304905817836573780075841862711622297508632237341621930195985780911770610711171195156047516330449236651884963582881952198336637251490582983620717743352237839213124383890759239491504626464441571216531483374289837001436974490448668527424462625041674604934188944862365,1782245,[4,8,12,16,24,28,32,36,44,52,72,98],316912654779428354508934156560⟩
private def r59 : CensusRow := ⟨475,487,2,inflateDecimalWeights 18 64 7 2609631229674011208841156841289345651206403682307958971202504211976872434286240610909004051022119411340497306724685154213777078184916636154851269095550908219254797809117746735253052809802403549581670187509101017648347240841159148050889250459874018646058419264385773267619756429459355989858365728948668394676819439444877153524015134017127608981913690173879727693097296205332454106061437599147175034255668338019002057727102100973759771134018006332788312400501636286941055267419367388598171246110085746823941456186784764434243984286931648522313,1506223,[48,56,64,68,76,84,92,96],84199341356050406996336181248⟩
private def r60 : CensusRow := ⟨475,476,1,inflateDecimalWeights 18 64 7 2417961495613678794511594502877479125264479657890660972433802573765146147890241656570396039102782907057117927326087674421833623755119905551607698581084250818606788405094470773647495600020705637933671197724867691224491741410575492183267910170958819098913707817276569376195503744030622932588323120202602022017330728261093715487791522331130013668936033615810463199162196256986860885100012587867633021260649897843994937903603075048875138385029828241180501645326586595016139760448941182848137092243566835440231691792262629908255212259299186452569,1378806,[88],309485009821345068724781056⟩
private def r61 : CensusRow := ⟨477,477,1,inflateDecimalWeights 18 64 7 2419618047338541290687207775042452784152389717731295765606286353587452957024306499791121308153098890595343104164279790155815331439944124946348476967737076836247990317804550562677233665889873843590887502984579378920722277517355205026707457890458719931693294013692549613903746361678794127067117636425621343514874914806985940418085276653302489506293155411940761416872330786956430748821254070489684630199556851880797659958363978102302721173489771579084576026413370163240529949325764573364797963601197485829537215959234336788388551981957849032709,1373133,[88],309485009821345068724781056⟩
private def r62 : CensusRow := ⟨478,478,2,inflateDecimalWeights 18 64 7 2210588588387736909467213050089185760335315704497035813830337444348636638873606867228419939969447861429013172573415579768332688003558956809002070402810808918244862644027500777085642995465408298625812664902657178387444594029714488197680720609925906957243083396715044013943017965069188030740624832332540956569265519307307778509624066166451809560337302006615750966617802366223801334800446681073823412554614830590063515198468652600877484638969784863137889543764340294142289884957610751846692615666199317344519185119012400236560874563939277217884,1163176,[88],309485009821345068724781056⟩
private def r63 : CensusRow := ⟨479,479,2,inflateDecimalWeights 18 64 7 2276568086992151058078240584762410200856313620041701716485648244298586044899953518061367429992788502720774073997191859133741903403723804844341102399340192671411702572402667071697747677726278424512635640045603924356185774359075728601949948713826638985893101433182047964376386773293741438174555756243103205452121783268125181061703286442185503007336690453081987176862169437803417618159794423411507083139964289284215978316925616706802152751961258360857386973238997990143115723659636286441390931935873435456511022017774295751705129710916417101729,1187622,[88],309485009821345068724781056⟩
private def r64 : CensusRow := ⟨480,480,1,inflateDecimalWeights 16 64 7 6087080195811211846048558840225061258132744093470164114219911770077697102909885896932608125589266602214452508909009640125753696737087065008695834214373719734361300752685476641939916747018367162119812529383030435411542137336241990250846830766865207527107346840050665610869480298783552297660813163007077320958985151631917415401724896618092478968849417199915090280724889940472746964744270880341222088508589481780504485572363257205420519341186036213614449379199041167389294497480647409,959399,[88],309485009821345068724781056⟩
private def r65 : CensusRow := ⟨481,481,1,inflateDecimalWeights 16 64 7 6142276384152091973292965747985558754178353134715496450580824934157624514786332274064932992873596696695935633229251006126786203719995500641801468581146159188044250284246782129327336357556802578800840496453645241966347143303484833608574818665135093956180383187530357540542006914899271225055955690225937891493609213489399267719720696862809221573933902346609437156327589926915128370654997331020499020077662696884326598120763966836664753847256352123559096712053076772662805923057771438,997388,[88],309485009821345068724781056⟩
private def r66 : CensusRow := ⟨482,487,1,inflateDecimalWeights 18 64 7 2603068690389467183117819656054109382507493356150108395222648169382136796481041119492915535636193835122353971513186230848968439459975353348149897276798799858531155800365901352025107166639445357152151337220169364616898209647239182659673328413685744890461592289951072074097195763094672034520882681379007143623917761538835678109976884568715232162117585347900330584246530709789762407015255360114173087555777764614051511848390821646900244945695356145899322589783580567559594109187538098485162139003884834943058958851012331126663668580850408105852,1319977,[88],309485009821345068724781056⟩
private def r67 : CensusRow := ⟨488,499,1,inflateDecimalWeights 18 64 7 2850896852843962016276500166330435841072443269572514245143009693584344284922115621765934723423835751261537074737093074451647474218286676202385689054522345451212268935409849370234606706189136335076056674926813301876429482240800806591325015126961256029982793149296504943345747441766099823249982781407589163333906244865396498379587957768816825687741011165512958176692104160051298642979064969811531292994834762971599854622664321352187013835343343484710134522675476190556704111594852667967760999435891898675244021713704914986739064649307827219452,1656991,[48,56,64,68,84,92],4971103283922343488468811776⟩
private def r68 : CensusRow := ⟨488,493,1,inflateDecimalWeights 18 64 7 2558145647338708903320780133286705021777832630981363635553603358209200618678391124674514168427478508007328713510546883561698160172729138715725183747620607501088846367488213170302592597149047852159753251984663933574352756687830680301462229638836368068757552638446161327816130915158364331136259121314427311987972736171110876803320877021927740578873840843018068371447198663783056698870636330455012839347734629425675714781167518658814666679327099985279209520895098897162173439526094120193819543205640614018809354033060282573337432767287178570205,1475458,[76,88,96],79537723081949408576592150528⟩
private def r69 : CensusRow := ⟨494,499,1,inflateDecimalWeights 18 64 7 2795295661472638110982358681252836857326115913292120892840149953711278411125576326890179469577166689250384489355448836983007270904519407112071075438086919692426830153370883668794767747665270278472399494415566903310749444433940346442609027678522097547749792097955615065823461140555293457386511459907212088361441481403024131967929014406294496030742293552967633863433386739677227344318960533578049546448247005528603534522268455896445425796606103504341995707074050389300078795551888030253332279900054266656403124184434846333244206429532848662993,1540237,[76,96],79228238072128063507867369472⟩
private def r70 : CensusRow := ⟨494,496,1,inflateDecimalWeights 18 64 7 2615327595599434246859162877133868499319011972186645178785743212152253035092860215258805565572662591041022606076315786278699416495882307332220167283170314319064118373130313416635644563250420975943049279315003773662736881767412609197951825896404957571807368419650432262600851386193428979264258858677033449155234633797797928709676458848892600249774857860945583657317111939024397734630091897922571088920570443996749999955246825682179186980838463431788108294322020754437101354628193114329549797999829878325325390547372192886489740162127689164956,1363465,[88],309485009821345068724781056⟩
private def r71 : CensusRow := ⟨497,499,1,inflateDecimalWeights 18 64 7 2602871930550311262268320012307812923760395822034169120653271785085907590685160218342500006839860707171280701697682687935247999616170626693740264710013061540897636849826587918857939725636675278885775675744029058510685105455481567884141637532317167292934118778201568609871421319091486677467736573624675625146879777225305308682116557835309369744448878531949641770232084935546119964775863606149085291478630212646264919828990818722284205857257524067515837679718410499393998958457561624853812761389330987888403470457177108513378827884579977698723,1470591,[88],309485009821345068724781056⟩
private def r72 : CensusRow := ⟨500,599,1,inflateDecimalWeights 19 64 7 2816643220322792024952695263976679388366043168047471888888593574978428979463310034480893150057376713820773632184060366211890498205999779931182551907836631019182457440922902592225784064775555239615776784662647589133870178996253650521891047777413518254032601468115628817750632673705692548031934599211834778160088550377533299544439051168279182049911021097847470050717900125859356641748979077121609852852138917470325361391114666813096564737944516340083720517235503648810463425505957148953579238610003453037900705803987163401485966326561896706886804503700824724011866829373117,2634197,[0,1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,40,41,42,43,45,46,47,49,50,51,53,54,55,57,59,60,61,62,63,65,66,67,69,70,71,73,75,77,79,80,81,82,83,85,87,89,90,91,93,95,97,99],846344386080698808745114660591⟩
private def r73 : CensusRow := ⟨500,549,2,inflateDecimalWeights 18 64 7 3090365535383762678018551364356057767738942824099148049983928531969982115172284871404939783300478111437061231242434394055118384558708932996818630302885908019617923200911918247739814278137419582994789429168887736357353417949370424362362460939224477595314384643879444040720663458697116587714149768295627247598160659979795973809753831221401215498666071381612627187630983602681916180628798600548432328655860206928480972521712105689842279460907537294307364068976649585034903306269843587969830812814904619353107658774927454384797566710255461346619,1986648,[8,12,24,58,74,78,86,94,98],336797383059287836551786008832⟩
private def r74 : CensusRow := ⟨500,524,1,inflateDecimalWeights 17 64 7 5094953628031538918685088297466699748475004158583475117438993208758324505693282105160224125238385217564858144054984004418478247397016892875448144015586510953344435407870063228647535186551772600764194875138755661441497989666926663049674240387684534651460902570817390992045797619337459134125853032530840144622707426096072934024591070095982388028039535842110699058731854199290782190502577712444502261192588552042827927167620776912545673879940154092843617879033333768739970162188764913048691324502443526227302033216,1648066,[4,16,28,32,36,44,48,52,56,64,68,72,76,84,92,96],84199346078421411131077754896⟩
private def r75 : CensusRow := ⟨500,512,1,inflateDecimalWeights 16 64 7 7246631824459945429693073145659061264716958689766957262138817115451423634665001462816794777310393015250240733761108380534194386178611671817512630837823585372447262299125599445190553388991057419619119194339748708214405205548185483390116625025572075343555637949851505965899092330507301706825457087864682266739133392844373447897095506891637836098636742372319032932099847100164504470093010560921142191689450641890720016432231367874117973202802337588990186308779765162801551004900597576,1381831,[88],309485009821345068724781056⟩
private def r76 : CensusRow := ⟨513,524,1,inflateDecimalWeights 17 64 7 4579362780988267502587313755483769568145549049144414774943209563150243270697086198469747458555579253995671052086268792324419709790075419686259461677432670495721651159021199189080334260649526526850465589348342430114116076268934418149520125578958069142652021230175726717921247233573413138390481869489484280586646716707947350246450328641030224105917870303814969430911027542105890179536425940836351249840794755579950252524629593715505603512236026850075258325865770743018989085795872657276329250282130204571584439658,1480601,[88],309485009821345068724781056⟩
private def r77 : CensusRow := ⟨525,549,2,inflateDecimalWeights 18 64 7 2781558352879489041377919182028519134048509248501446196085991855286805583790171657134899682177915345658889678236068790686900161034530376825132763112569260715332946934759579214851658571141904740669614023604472569715233664546587868065532820233699895270553221299119006008448209331253325635810434576854589622662958046660934989522607138525287508749867801270735977612495850159677562986883536035243201678321734889177141018009682401516338331267948685154311915076198305616775949496683375960980302744649721185593104739577459216665664721205596097620459,1744893,[4,16,28,32,36,44,48,52,56,64,72,84,92],4971107711145442443857559568⟩
private def r78 : CensusRow := ⟨525,537,1,inflateDecimalWeights 17 64 7 4863317756420031602733823972162192935375450265783930122150988886568797905504808949262943513936047275627368186059496463143849899617401218390260847118843509217843021309697746727726699618770609115876157378011196491841553963274058346353647584472106373806683750493147998303611779546870054023279228525002504596555789137062638954029391285471251932720470076660017256822231362902818882504446929789901175455654545416287089300290671827063622961633163124998652746985473856221780811756325717152370768231915774704978715617647,1618322,[68,76,88,96],79537723377097313755944976384⟩
private def r79 : CensusRow := ⟨538,549,2,inflateDecimalWeights 18 64 7 2670355970136841230789636211867374346314986946975230388212555024988367050498233579183435015212111205000273075263220077330257307792652149759575565167201151738368695090068220627167906494514412495923420116900814769098802159188637424532699774827154264679987633085398198546752873288905494312485375872898620511800224113546554901994010205841590716324862695527992589180940803575776787625193721191575115985295866108634090691589707642641043745694619452786143120844693514676030294200083775900703646347257490352915122411627394104028938920670193472513969,1579812,[68,76,88,96],79537723377097313755944976384⟩
private def r80 : CensusRow := ⟨550,599,2,inflateDecimalWeights 19 64 7 2555269505289569311913223777271549291259640398970175220963566568833720944345380853695694258353884448770094533898875401262285886994372916601227175165707031404244038658182730413108851815884238302590238954501428698437453871229531241566010483501755546542209009207965683861537821379232913950015485631398814560217953119760884219477507430672841168202605750598683641718315355746481301034844504237958716462199962595993969741491033903098689363487836524244919789492692190751990893543871632010647312044280729758842471750604916929939720386027578822022429815780875525259849838669871418,2333055,[4,8,12,24,58,74,86],77390142209498121930543376⟩
private def r81 : CensusRow := ⟨550,574,2,inflateDecimalWeights 18 64 7 3119049905671097382865876824835671073154441061068054423960856309999647660148353937412897012858551867783015341426972814904530892361379149189786817785927015595028816341214855326499915314221579994793789038183567944350721110102747169554841056942933001491298854425845035698805647212726189065987571924877722726032219480088548299518259436195070056032880762750660748781957165247106451169409518063352934861010012558660007459896664487072049736650418660925078743691009625653885974075477299215283560643858738662901521260501939744347596672217701688553229,1845699,[16,28,32,36,44,48,52,56,64,72,78,84,92,94,98],341691100628223780873713025024⟩
private def r82 : CensusRow := ⟨550,562,2,inflateDecimalWeights 18 64 7 2698735783289970970772780108783673175625728858266181679504824178747111565526276390935921650018613026992942197118081214759796739097946798721751558893298037015982837884134905059742669534188071697141214953946780756689373989718756071830293139448007800644772737759560878449305299135561506625962678255274691536273713086944258751943597277042957685281947413746925907388091772815264249557400435876767784780621630825388583414004358777911217715968668011959390863537861365711302131060128604957685726992229597567772051659783819918945719631433041224935322,1573645,[68,76,88,96],79537723377097313755944976384⟩
private def r83 : CensusRow := ⟨563,574,1,inflateDecimalWeights 18 64 7 3103241723771750417740856979182565739447721132408854109334477020384916598689874595577561007474926499781616726283257387408992514292382698174420239549188820688031718619298251874355565359208089372234936276949498454804099657974920298814844904431889019653536279353362952960415049493998583367226994181302337259782229893085970002493293585820382139970235727287382197124500782411593814568785581724189682743960279359971053254887025352235452705475376041488310439255767735109687119650054385559363541408796854680668473560637371811899661579830146597138564,1743372,[68,76,96],79228238367275968687220195328⟩
private def r84 : CensusRow := ⟨563,568,1,inflateDecimalWeights 18 64 7 2890081084911707429278164965538340700880772489073654970744834012339981669767207982143211271010482006272108789284681470366079920862962295072750891089571908610147325844670414867932356977580549440309322331939022052226758433215300485615893771345255705739064358647015864629690266429576255451315140298815892047741208436284860559254129327688881076017883309940628829146992423912530211286486895636433240399163239613351607464760339889876949429555347772245152836906042447586068592510239125769106491859933069068609867731755139023940949625906904984464380,1538776,[88],309485009821345068724781056⟩
private def r85 : CensusRow := ⟨569,574,1,inflateDecimalWeights 18 64 7 2821419998879843956593100628348068930231071593654290182512015656698164006680700849407013059806666389090759734252824728094940858080443823431358203880702315761209717628016095901761381652989048698699695451116174975904661406057568968101232767103372168439418918588894696088173272220243841200361578536639186162256968348656297935536288554863783593806492702523557626814062070908135206175327404776628442042112237220879482024734481044572869238572244808594211581909678493924197073223085464552086015239995832809256512754563348623056324485346917770866632,1684162,[88],309485009821345068724781056⟩
private def r86 : CensusRow := ⟨575,599,2,inflateDecimalWeights 19 64 7 2282148852218715094207732241278985809513401751701087501995434325557482770967745193747530756388311342028788378120436681837243142318959484975183763033452896354324877536010761990255800899805215025033284129478819493466874430354940672721605779931544911190424167270998160553428129920395897409756348811965541657446368183466730595872699904891380739272428886201590440860982922766616495883929836958023320162640229859877680728895807692258591864802492589548908609262283202427528075716460090952680622493481229792380962584518085208465216131427851238670724551293638113610293800191669374,2046514,[16,28,32,36,44,52,64,72,78,84,92,94,98],341691100628151441804698386432⟩
private def r87 : CensusRow := ⟨575,587,2,inflateDecimalWeights 18 64 7 2856886238423450130173362229602508634785134774387422670065446690520546073494222092131306416460411084596563153288324580790611289755596553997722930949141587344898166313483803119713399711699939076159249915391451268309439035409170219773666728920878409097204656919238772128992856433944699366137212289852205212979173570053117578433472759263589836265745519404054425473477939140763737241041607604167168921563173009846501206647072711538992866936379568222125357931042568039754874783204094972010204268827026145389156218110316408825701236494103891684867,1677210,[48,56,68,76,96],79228238367348307756234833920⟩
private def r88 : CensusRow := ⟨575,578,1,inflateDecimalWeights 18 64 7 2887385854499069968734824673281067962233704010123483277871742535198034255153301855285161151260550041673078070987262952076403001899939473555760446327339969762847408958293001375462274119379339209684100347187712879316828645973343385032662118350085737184850048425020538854209515258316909042963095298215115295394360137006869165817953976151392302153547181398337115403133127386226555629653571241081985794472206887018038101557458801009535238589277192717712963675138450437472810763394795575133841153385404367420234885669620359651843281058062263922838,1641330,[88],309485009821345068724781056⟩
private def r89 : CensusRow := ⟨579,581,1,inflateDecimalWeights 18 64 7 2988257680783113392173802597757507685126763678010962080726462358487337738610733185459375508472076997787265479340809747364214894707244693687243569808389037888504514132711209609973118696794664221620796389071696406010931142283327206749427430991585233578856671079806472796796750677997916575651712852144538815613879036779618273358279380082162329752848768339080148624690590614625805856100330802435064341211994474945322774475058183244959281717662889381061807529983218141319360670427515486320098531144303556443152297630270139448369875210157527675076,1648180,[88],309485009821345068724781056⟩
private def r90 : CensusRow := ⟨582,587,1,inflateDecimalWeights 18 64 7 3092619663565353606414401539558563832501042009436798343997645554182352783987343738698199281397292045628985755761376830157062662130804715632411230961458153845662566006240013698681365977350702798088736250232195990808406991833060651064782709298819597554872653200291530747491025860326258187560444677754787287740410345573923884424773548106711315863876330818799539608615220158930664535942358375572783260394574693362660070121134787527162374317581814879991605996284221651708527659974931815143391119086551461502111777174638710473868836630134478091305,1655907,[88],309485009821345068724781056⟩
private def r91 : CensusRow := ⟨588,599,1,inflateDecimalWeights 19 64 7 2336565867455047641016224056814545350346936970423189883715216326522148618594698031358734849847609505847695975222714368427386807644132826350437407165211715949294880273075044883213476103883023064562387395901951837156618570709406546297599421573513511095230592670373277908664753361612004053882066468869163848322970997652623948163114125728484211622685393371721861865969684710147093711963284720984244284948310039713869138854377219666505536937854864616556429232653460535634240466859612015245827293916616484691639818203803602377589884504777360531628379869108640103606100015724327,2083543,[48],281474976710656⟩
private def r92 : CensusRow := ⟨588,593,1,inflateDecimalWeights 19 64 7 2111977671177951072651659963831050830072045218253971463786125690886068802172673788934041401042924282425315708434500733011443718878472479986711729916802596122074498199388714444847473898785469578883450635393127626404993935052708220861445219900621603638784576150243370036297848570921280316417971683530184630938144975120562111647515759176097519527016839877238645629915750611821386583093541051273175967219405680922418314337058628884825185589136343724258445074265018283746276828564557505271456189306763615389834225920390307362706207259597940655393577314923421073431385042072929,1831206,[56,68,76],75853083688687714172928⟩
private def r93 : CensusRow := ⟨588,590,1,inflateDecimalWeights 19 64 7 2059633864793696215901431456257794295572420354700694623288603412831528712359686148321411087937123657905057521560540821525939055634529414012677001022283072656635126535822365229940257498255767026371618060555162320555087307551479524089842172192740113032608121652554134437823448186484883959089072385743872427729046563424977783693678278572256072602172929471142102800800134005920654139088660959007985984882833435110748481089351648244103390586626385072695140505912549341123292690744843181852383840733230160782872879369421906470998630896264538378029357501477883998109159909766158,1722381,[96],79228162514264337593543950336⟩
private def r94 : CensusRow := ⟨588,588,1,inflateDecimalWeights 18 64 7 3104642395395274467096022003562822561687627107130197671421912380993585190953808362482560299313243259059959013896940113336983262535294578401162554272392217216692058554035980919010816104393342863282543651794242991491215525392342994790264945281755464817782020726015028037000069022602871830769263732596782434369033608374021195407296772215001193797114016620914307307816625052668043265770878214476243207529957977122230736110543968508265615729054689902850843262791110325948031153150326237400854086029161050095777239029844789417902139658265393902443,1615757,[88],309485009821345068724781056⟩
private def r95 : CensusRow := ⟨589,589,1,inflateDecimalWeights 19 64 7 2016791409401786074146713608498020562666390409020787107936642114378311150757185426526232071980294030514333061694708633492281409697145072223380947724329288148931398625894455116956393595774920903062433455831182553650032495978956500868888049998985560145607458772945321273714232842619318053947621978803641820336213479963936746649488323827885035026400458106176545613007740841568082419161845920330720402226014947933348854012684566768415084351663481941537789954593366220866893994897104338913312964923642807429094983915515565114097239646403883579440985529369381671812723413889985,1672273,[88],309485009821345068724781056⟩
private def r96 : CensusRow := ⟨590,590,1,inflateDecimalWeights 17 64 7 5014432751743606004913323521455384286277959241737035107636300782601497966673944122456682739638509091577889765377583818358894585103114863172965218948531306345932686853512504519590025697889236451020136604312354341458431633833372788921717193914320377384461542288276536934312338638995558636107850800357511927559032890287814987136417276575469937939346489575185723087113247459269764579083825779676573248580391666637976751541331418676785694805091256144987666298591601783886551303977292852046804877659795378535631958955,1399578,[88],309485009821345068724781056⟩
private def r97 : CensusRow := ⟨591,593,1,inflateDecimalWeights 17 64 7 5183752459915610146244816187630982039021470343274219454165151701423788980117391889832904687921793707950404790711537666892844852572168821383623546176443863686782559802732823473095898235676794871133485252180480222177740579485995993401754526000795365927220984967229402795318345217796450186901815202305552411251866759872870994240081008632979894843260245979622633509900227920117182355599444101892569099154495990854317573983796762779643382664761852267524950401423642033897725108337720861962868126733534188204518028551,1620192,[88,96],79537647524085682662268731392⟩
private def r98 : CensusRow := ⟨594,599,2,inflateDecimalWeights 19 64 7 2128226966142629026562225905371848575207582208850739641622447103130859751833756610962237241562192142118323976004901751793363798267644572151100716098865048271049803362397191064999296662459467054219288469192588802653108016762956864254742746472996369556848523858300542549763416040267562897308046756155591659976466842919291898358182976872580413866141783871754139372965546231964377817228913989804491048281063882864120920241365973281843574193424730147520920387758050569521030344898393640018138386564152035282841496550895195955515748013202099079402004884090253502456482256396814,1685845,[56,68,76,96],79228238367348026281258123264⟩
private def r99 : CensusRow := ⟨594,595,1,inflateDecimalWeights 18 64 7 3345508886356174436609604074752484435681956283874268741681989652719372923077551808470549865836022512006526653983717522819070128594542673270459847956421415548643914215603390171635623493379919076396084018287552831570478769387431486621680912368670804276102526161859387795891041639950759758773736287961282299921631601403314865073320248663994743702698302496697252613903519102509265790410069598624247946040052348096883920718293270620710839749688917253379570320859514799662428889057259096644242144052601191304955912388149107839609963866203048126077,1687777,[88],309485009821345068724781056⟩
private def r100 : CensusRow := ⟨596,596,2,inflateDecimalWeights 18 64 7 2734200132599145311780777082311501153296771161480243154626430293500615523747076226979617205863452007738107963580622129138883033293982537593117708373624769281628444705236657571056684724943715717269601881936082601555713839858534700254060483863102874568832915195488623008506950775052407841041727365489467136812467593738245537490780296097398656081117905208546471009978003404726854685100208919495895260121601777017936144448896263000561168010816739053938192588594765694167593721154579053629246593243193738690864969565786254123636330020387462848438,1370530,[88],309485009821345068724781056⟩
private def r101 : CensusRow := ⟨597,597,2,inflateDecimalWeights 18 64 7 2873782281657092752423409144929818578840882137085848395832966150809149736693991801769912044844831303221286388272759235941957593957241238292755308460000648566899405156952867903039909610877912259916744907005776521224776284485292453938199447177162288711305554942640699785878181930444614054019657233222462062132554526273848878736440645119180284758006071965723563400795113562679944780606297153561504487767607628859571352548555742701275718303112664178278636185452733216876179925853354446705344607401359809462218841588607573004348579425795432258223,1430670,[88],309485009821345068724781056⟩
private def r102 : CensusRow := ⟨598,598,2,inflateDecimalWeights 19 64 7 1961855604912131256211810665709209415953631804396571697347229725980888066928966024869433573632596944627808223171962517553380596883255021347710163520029580996094576631580043573140332694187420658716143963515980551956527780534052261719612264578631927817950115827072260900194535448294859771069863656648794217884073929054498427736426451822223300243422850104147792951820932901155372141784989779650716500303411889923346662976416738868447868933507428238537302170004206061563815817763844077150024370504061009038421243795592676853883101151516006875390161256655706785284596311791430,1475441,[88],309485009821345068724781056⟩
private def r103 : CensusRow := ⟨599,599,2,inflateDecimalWeights 19 64 7 2033903929778372472527600287978536672912811514091781297090701460298052198298038435525589070935914456780063413285778760801404378099191896952441298047626369122645378267211814036018481532876551665780710492457962602812877839108798007097298036256624747988861351070796077640960592350034395970973484676253925964582115983064280531231006408198944089059944927304358944385531810670149073977182986917276187829092866839833559868252894612842390805975038440691180405153277084053427834850827810350710746839051723660270905496676513900785569683314841949648470406000491701457289651277534177,1527572,[88],309485009821345068724781056⟩
private def g0 : List CensusRow := [r42,r43,r44]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g0OK : g0.all censusOK=true := by decide +kernel
private def g3 : List CensusRow := [r45,r46,r47]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g3OK : g3.all censusOK=true := by decide +kernel
private def g6 : List CensusRow := [r48,r49,r50]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g6OK : g6.all censusOK=true := by decide +kernel
private def g9 : List CensusRow := [r51,r52,r53]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g9OK : g9.all censusOK=true := by decide +kernel
private def g12 : List CensusRow := [r54,r55,r56]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g12OK : g12.all censusOK=true := by decide +kernel
private def g15 : List CensusRow := [r57,r58,r59]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g15OK : g15.all censusOK=true := by decide +kernel
private def g18 : List CensusRow := [r60,r61,r62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g18OK : g18.all censusOK=true := by decide +kernel
private def g21 : List CensusRow := [r63,r64,r65]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g21OK : g21.all censusOK=true := by decide +kernel
private def g24 : List CensusRow := [r66,r67,r68]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g24OK : g24.all censusOK=true := by decide +kernel
private def g27 : List CensusRow := [r69,r70,r71]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g27OK : g27.all censusOK=true := by decide +kernel
private def g30 : List CensusRow := [r72,r73,r74]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g30OK : g30.all censusOK=true := by decide +kernel
private def g33 : List CensusRow := [r75,r76,r77]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g33OK : g33.all censusOK=true := by decide +kernel
private def g36 : List CensusRow := [r78,r79,r80]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g36OK : g36.all censusOK=true := by decide +kernel
private def g39 : List CensusRow := [r81,r82,r83]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g39OK : g39.all censusOK=true := by decide +kernel
private def g42 : List CensusRow := [r84,r85,r86]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g42OK : g42.all censusOK=true := by decide +kernel
private def g45 : List CensusRow := [r87,r88,r89]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g45OK : g45.all censusOK=true := by decide +kernel
private def g48 : List CensusRow := [r90,r91,r92]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g48OK : g48.all censusOK=true := by decide +kernel
private def g51 : List CensusRow := [r93,r94,r95]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g51OK : g51.all censusOK=true := by decide +kernel
private def g54 : List CensusRow := [r96,r97,r98]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g54OK : g54.all censusOK=true := by decide +kernel
private def g57 : List CensusRow := [r99,r100,r101]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g57OK : g57.all censusOK=true := by decide +kernel
private def g60 : List CensusRow := [r102,r103]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem g60OK : g60.all censusOK=true := by decide +kernel
private def rlist : List CensusRow := ((((g0 ++ g3) ++ (g6 ++ (g9 ++ g12))) ++ ((g15 ++ g18) ++ (g21 ++ (g24 ++ g27)))) ++ (((g30 ++ g33) ++ (g36 ++ (g39 ++ g42))) ++ ((g45 ++ (g48 ++ g51)) ++ (g54 ++ (g57 ++ g60)))))
set_option maxHeartbeats 16000000 in
private theorem rc : rlist.all censusOK=true := (appendCensus (appendCensus (appendCensus (appendCensus g0OK g3OK) (appendCensus g6OK (appendCensus g9OK g12OK))) (appendCensus (appendCensus g15OK g18OK) (appendCensus g21OK (appendCensus g24OK g27OK)))) (appendCensus (appendCensus (appendCensus g30OK g33OK) (appendCensus g36OK (appendCensus g39OK g42OK))) (appendCensus (appendCensus g45OK (appendCensus g48OK g51OK)) (appendCensus g54OK (appendCensus g57OK g60OK)))))
private def rs : List (VerifiedSmall 8 3 2) := certifyCensus rlist rc
open RecordDigitBoundPure
private def geo : List PrefixMaskData := [⟨400,499,846344386080698808745114660591⟩,⟨400,449,336797383059287836551769227264⟩,⟨400,424,84508831088242756199819317520⟩,⟨425,449,84199346078421411131094536464⟩,⟨425,437,309485009821345068724781056⟩,⟨438,449,309485009821345068724781056⟩,⟨450,499,19884733002230486177593425920⟩,⟨450,474,321883757768202792818050142480⟩,⟨450,462,79228238367275968687220195328⟩,⟨450,456,309485009821345068724781056⟩,⟨457,462,309485009821345068724781056⟩,⟨463,474,295147905179352825856⟩,⟨463,468,79537723081949408576592150528⟩,⟨469,474,79228238072128063507867369472⟩,⟨469,471,309485009821345068724781056⟩,⟨472,474,309485009821345068724781056⟩,⟨475,499,316912654779428354508934156560⟩,⟨475,487,84199341356050406996336181248⟩,⟨475,476,309485009821345068724781056⟩,⟨477,477,309485009821345068724781056⟩,⟨478,478,309485009821345068724781056⟩,⟨479,479,309485009821345068724781056⟩,⟨480,480,309485009821345068724781056⟩,⟨481,481,309485009821345068724781056⟩,⟨482,487,309485009821345068724781056⟩,⟨488,499,4971103283922343488468811776⟩,⟨488,493,79537723081949408576592150528⟩,⟨494,499,79228238072128063507867369472⟩,⟨494,496,309485009821345068724781056⟩,⟨497,499,309485009821345068724781056⟩,⟨500,599,846344386080698808745114660591⟩,⟨500,549,336797383059287836551786008832⟩,⟨500,524,84199346078421411131077754896⟩,⟨500,512,309485009821345068724781056⟩,⟨513,524,309485009821345068724781056⟩,⟨525,549,4971107711145442443857559568⟩,⟨525,537,79537723377097313755944976384⟩,⟨538,549,79537723377097313755944976384⟩,⟨550,599,77390142209498121930543376⟩,⟨550,574,341691100628223780873713025024⟩,⟨550,562,79537723377097313755944976384⟩,⟨563,574,79228238367275968687220195328⟩,⟨563,568,309485009821345068724781056⟩,⟨569,574,309485009821345068724781056⟩,⟨575,599,341691100628151441804698386432⟩,⟨575,587,79228238367348307756234833920⟩,⟨575,578,309485009821345068724781056⟩,⟨579,581,309485009821345068724781056⟩,⟨582,587,309485009821345068724781056⟩,⟨588,599,281474976710656⟩,⟨588,593,75853083688687714172928⟩,⟨588,590,79228162514264337593543950336⟩,⟨588,588,309485009821345068724781056⟩,⟨589,589,309485009821345068724781056⟩,⟨590,590,309485009821345068724781056⟩,⟨591,593,79537647524085682662268731392⟩,⟨594,599,79228238367348026281258123264⟩,⟨594,595,309485009821345068724781056⟩,⟨596,596,309485009821345068724781056⟩,⟨597,597,309485009821345068724781056⟩,⟨598,598,309485009821345068724781056⟩,⟨599,599,309485009821345068724781056⟩]
private theorem rawGeometry (rs0 : List CensusRow) (ok : rs0.all censusOK=true) : (certifyCensus rs0 ok).map PrefixMaskRow.toData = rs0.map (fun r => (⟨r.l,r.h,r.mask⟩ : PrefixMaskData)) := by
  induction rs0 with
  | nil => rfl
  | cons r ss ih =>
    dsimp only [certifyCensus,List.map]
    exact congrArg (List.cons _) (ih _)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem geoOK : rs.map PrefixMaskRow.toData = geo := by
  unfold rs
  rw [rawGeometry]
  all_goals rfl
private theorem w0 : dataWindowMask 400 424 geo=2^100-1 := by decide +kernel
private theorem w1 : dataWindowMask 425 437 geo=2^100-1 := by decide +kernel
private theorem w2 : dataWindowMask 438 449 geo=2^100-1 := by decide +kernel
private theorem w3 : dataWindowMask 450 456 geo=2^100-1 := by decide +kernel
private theorem w4 : dataWindowMask 457 462 geo=2^100-1 := by decide +kernel
private theorem w5 : dataWindowMask 463 468 geo=2^100-1 := by decide +kernel
private theorem w6 : dataWindowMask 469 471 geo=2^100-1 := by decide +kernel
private theorem w7 : dataWindowMask 472 474 geo=2^100-1 := by decide +kernel
private theorem w8 : dataWindowMask 475 476 geo=2^100-1 := by decide +kernel
private theorem w9 : dataWindowMask 477 477 geo=2^100-1 := by decide +kernel
private theorem w10 : dataWindowMask 478 478 geo=2^100-1 := by decide +kernel
private theorem w11 : dataWindowMask 479 479 geo=2^100-1 := by decide +kernel
private theorem w12 : dataWindowMask 480 480 geo=2^100-1 := by decide +kernel
private theorem w13 : dataWindowMask 481 481 geo=2^100-1 := by decide +kernel
private theorem w14 : dataWindowMask 482 487 geo=2^100-1 := by decide +kernel
private theorem w15 : dataWindowMask 488 493 geo=2^100-1 := by decide +kernel
private theorem w16 : dataWindowMask 494 496 geo=2^100-1 := by decide +kernel
private theorem w17 : dataWindowMask 497 499 geo=2^100-1 := by decide +kernel
private theorem w18 : dataWindowMask 500 512 geo=2^100-1 := by decide +kernel
private theorem w19 : dataWindowMask 513 524 geo=2^100-1 := by decide +kernel
private theorem w20 : dataWindowMask 525 537 geo=2^100-1 := by decide +kernel
private theorem w21 : dataWindowMask 538 549 geo=2^100-1 := by decide +kernel
private theorem w22 : dataWindowMask 550 562 geo=2^100-1 := by decide +kernel
private theorem w23 : dataWindowMask 563 568 geo=2^100-1 := by decide +kernel
private theorem w24 : dataWindowMask 569 574 geo=2^100-1 := by decide +kernel
private theorem w25 : dataWindowMask 575 578 geo=2^100-1 := by decide +kernel
private theorem w26 : dataWindowMask 579 581 geo=2^100-1 := by decide +kernel
private theorem w27 : dataWindowMask 582 587 geo=2^100-1 := by decide +kernel
private theorem w28 : dataWindowMask 588 588 geo=2^100-1 := by decide +kernel
private theorem w29 : dataWindowMask 589 589 geo=2^100-1 := by decide +kernel
private theorem w30 : dataWindowMask 590 590 geo=2^100-1 := by decide +kernel
private theorem w31 : dataWindowMask 591 593 geo=2^100-1 := by decide +kernel
private theorem w32 : dataWindowMask 594 595 geo=2^100-1 := by decide +kernel
private theorem w33 : dataWindowMask 596 596 geo=2^100-1 := by decide +kernel
private theorem w34 : dataWindowMask 597 597 geo=2^100-1 := by decide +kernel
private theorem w35 : dataWindowMask 598 598 geo=2^100-1 := by decide +kernel
private theorem w36 : dataWindowMask 599 599 geo=2^100-1 := by decide +kernel
private theorem cover (p : ℕ) (pl : 400≤p) (pu : p<600) : ∃ l h, l≤p ∧ p≤h ∧ dataWindowMask l h geo=2^100-1 := by
  by_cases c18 : p<500
  ·
    by_cases c9 : p<477
    ·
      by_cases c4 : p<457
      ·
        by_cases c2 : p<438
        ·
          by_cases c1 : p<425
          ·
            exact ⟨400, 424, by omega, by omega,w0⟩
          ·
            exact ⟨425, 437, by omega, by omega,w1⟩
        ·
          by_cases c3 : p<450
          ·
            exact ⟨438, 449, by omega, by omega,w2⟩
          ·
            exact ⟨450, 456, by omega, by omega,w3⟩
      ·
        by_cases c6 : p<469
        ·
          by_cases c5 : p<463
          ·
            exact ⟨457, 462, by omega, by omega,w4⟩
          ·
            exact ⟨463, 468, by omega, by omega,w5⟩
        ·
          by_cases c7 : p<472
          ·
            exact ⟨469, 471, by omega, by omega,w6⟩
          ·
            by_cases c8 : p<475
            ·
              exact ⟨472, 474, by omega, by omega,w7⟩
            ·
              exact ⟨475, 476, by omega, by omega,w8⟩
    ·
      by_cases c13 : p<481
      ·
        by_cases c11 : p<479
        ·
          by_cases c10 : p<478
          ·
            exact ⟨477, 477, by omega, by omega,w9⟩
          ·
            exact ⟨478, 478, by omega, by omega,w10⟩
        ·
          by_cases c12 : p<480
          ·
            exact ⟨479, 479, by omega, by omega,w11⟩
          ·
            exact ⟨480, 480, by omega, by omega,w12⟩
      ·
        by_cases c15 : p<488
        ·
          by_cases c14 : p<482
          ·
            exact ⟨481, 481, by omega, by omega,w13⟩
          ·
            exact ⟨482, 487, by omega, by omega,w14⟩
        ·
          by_cases c16 : p<494
          ·
            exact ⟨488, 493, by omega, by omega,w15⟩
          ·
            by_cases c17 : p<497
            ·
              exact ⟨494, 496, by omega, by omega,w16⟩
            ·
              exact ⟨497, 499, by omega, by omega,w17⟩
  ·
    by_cases c27 : p<582
    ·
      by_cases c22 : p<550
      ·
        by_cases c20 : p<525
        ·
          by_cases c19 : p<513
          ·
            exact ⟨500, 512, by omega, by omega,w18⟩
          ·
            exact ⟨513, 524, by omega, by omega,w19⟩
        ·
          by_cases c21 : p<538
          ·
            exact ⟨525, 537, by omega, by omega,w20⟩
          ·
            exact ⟨538, 549, by omega, by omega,w21⟩
      ·
        by_cases c24 : p<569
        ·
          by_cases c23 : p<563
          ·
            exact ⟨550, 562, by omega, by omega,w22⟩
          ·
            exact ⟨563, 568, by omega, by omega,w23⟩
        ·
          by_cases c25 : p<575
          ·
            exact ⟨569, 574, by omega, by omega,w24⟩
          ·
            by_cases c26 : p<579
            ·
              exact ⟨575, 578, by omega, by omega,w25⟩
            ·
              exact ⟨579, 581, by omega, by omega,w26⟩
    ·
      by_cases c32 : p<594
      ·
        by_cases c29 : p<589
        ·
          by_cases c28 : p<588
          ·
            exact ⟨582, 587, by omega, by omega,w27⟩
          ·
            exact ⟨588, 588, by omega, by omega,w28⟩
        ·
          by_cases c30 : p<590
          ·
            exact ⟨589, 589, by omega, by omega,w29⟩
          ·
            by_cases c31 : p<591
            ·
              exact ⟨590, 590, by omega, by omega,w30⟩
            ·
              exact ⟨591, 593, by omega, by omega,w31⟩
      ·
        by_cases c34 : p<597
        ·
          by_cases c33 : p<596
          ·
            exact ⟨594, 595, by omega, by omega,w32⟩
          ·
            exact ⟨596, 596, by omega, by omega,w33⟩
        ·
          by_cases c35 : p<598
          ·
            exact ⟨597, 597, by omega, by omega,w34⟩
          ·
            by_cases c36 : p<599
            ·
              exact ⟨598, 598, by omega, by omega,w35⟩
            ·
              exact ⟨599, 599, by omega, by omega,w36⟩
private theorem complete {n:ℕ} (lo:40000000≤n) (hi:n<60000000) : (∑ d ∈ n.divisors, digitProd (n/d))<n := by
  have pl : 400≤n/100000 := by omega
  have pu : n/100000<600 := by omega
  have hx : n%100<100 := Nat.mod_lt _ (by decide)
  exact (prefixMaskCompleteOfData rs geo geoOK pl pu hx cover) n (by omega) (by omega) rfl rfl
end RecordDigitBoundGrouped.SmallBand8_300_999

theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro n lo hi
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBoundGrouped.SmallBand8_300_999.complete lo hi
