import OMAReductions.R_oeis_a093811_R2_H1_R1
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
private theorem z_eq_0 : lowPack 0=knownZ 0 := by decide +kernel
private theorem m_eq_0 : lowMass 0=knownM 0 := by decide +kernel
private theorem z_eq_1 : lowPack 1=knownZ 1 := by decide +kernel
private theorem m_eq_1 : lowMass 1=knownM 1 := by decide +kernel
private theorem z_eq_2 : lowPack 2=knownZ 2 := by decide +kernel
private theorem m_eq_2 : lowMass 2=knownM 2 := by decide +kernel
private theorem z_eq_3 : lowPack 3=knownZ 3 := by decide +kernel
private theorem m_eq_3 : lowMass 3=knownM 3 := by decide +kernel
private theorem z_eq_4 : lowPack 4=knownZ 4 := by decide +kernel
private theorem m_eq_4 : lowMass 4=knownM 4 := by decide +kernel
private theorem z_eq_5 : lowPack 5=knownZ 5 := by decide +kernel
private theorem m_eq_5 : lowMass 5=knownM 5 := by decide +kernel
private theorem z_eq_6 : lowPack 6=knownZ 6 := by decide +kernel
private theorem m_eq_6 : lowMass 6=knownM 6 := by decide +kernel
private theorem z_eq_7 : lowPack 7=knownZ 7 := by decide +kernel
private theorem m_eq_7 : lowMass 7=knownM 7 := by decide +kernel
private theorem z_eq_8 : lowPack 8=knownZ 8 := by decide +kernel
private theorem m_eq_8 : lowMass 8=knownM 8 := by decide +kernel
private theorem z_eq_9 : lowPack 9=knownZ 9 := by decide +kernel
private theorem m_eq_9 : lowMass 9=knownM 9 := by decide +kernel
private theorem z_eq_10 : lowPack 10=knownZ 10 := by decide +kernel
private theorem m_eq_10 : lowMass 10=knownM 10 := by decide +kernel
private theorem z_eq_11 : lowPack 11=knownZ 11 := by decide +kernel
private theorem m_eq_11 : lowMass 11=knownM 11 := by decide +kernel
private theorem z_eq_12 : lowPack 12=knownZ 12 := by decide +kernel
private theorem m_eq_12 : lowMass 12=knownM 12 := by decide +kernel
private theorem z_eq_13 : lowPack 13=knownZ 13 := by decide +kernel
private theorem m_eq_13 : lowMass 13=knownM 13 := by decide +kernel
private theorem z_eq_14 : lowPack 14=knownZ 14 := by decide +kernel
private theorem m_eq_14 : lowMass 14=knownM 14 := by decide +kernel
private theorem z_eq_15 : lowPack 15=knownZ 15 := by decide +kernel
private theorem m_eq_15 : lowMass 15=knownM 15 := by decide +kernel
private theorem z_eq_16 : lowPack 16=knownZ 16 := by decide +kernel
private theorem m_eq_16 : lowMass 16=knownM 16 := by decide +kernel
private theorem z_eq_17 : lowPack 17=knownZ 17 := by decide +kernel
private theorem m_eq_17 : lowMass 17=knownM 17 := by decide +kernel
private theorem z_eq_18 : lowPack 18=knownZ 18 := by decide +kernel
private theorem m_eq_18 : lowMass 18=knownM 18 := by decide +kernel
private theorem z_eq_19 : lowPack 19=knownZ 19 := by decide +kernel
private theorem m_eq_19 : lowMass 19=knownM 19 := by decide +kernel
private theorem z_eq_20 : lowPack 20=knownZ 20 := by decide +kernel
private theorem m_eq_20 : lowMass 20=knownM 20 := by decide +kernel
private theorem z_eq_21 : lowPack 21=knownZ 21 := by decide +kernel
private theorem m_eq_21 : lowMass 21=knownM 21 := by decide +kernel
private theorem z_eq_22 : lowPack 22=knownZ 22 := by decide +kernel
private theorem m_eq_22 : lowMass 22=knownM 22 := by decide +kernel
private theorem z_eq_23 : lowPack 23=knownZ 23 := by decide +kernel
private theorem m_eq_23 : lowMass 23=knownM 23 := by decide +kernel
private theorem z_eq_24 : lowPack 24=knownZ 24 := by decide +kernel
private theorem m_eq_24 : lowMass 24=knownM 24 := by decide +kernel
private theorem z_eq_25 : lowPack 25=knownZ 25 := by decide +kernel
private theorem m_eq_25 : lowMass 25=knownM 25 := by decide +kernel
private theorem z_eq_26 : lowPack 26=knownZ 26 := by decide +kernel
private theorem m_eq_26 : lowMass 26=knownM 26 := by decide +kernel
private theorem z_eq_27 : lowPack 27=knownZ 27 := by decide +kernel
private theorem m_eq_27 : lowMass 27=knownM 27 := by decide +kernel
private theorem z_eq_28 : lowPack 28=knownZ 28 := by decide +kernel
private theorem m_eq_28 : lowMass 28=knownM 28 := by decide +kernel
private theorem z_eq_29 : lowPack 29=knownZ 29 := by decide +kernel
private theorem m_eq_29 : lowMass 29=knownM 29 := by decide +kernel
private theorem z_eq_30 : lowPack 30=knownZ 30 := by decide +kernel
private theorem m_eq_30 : lowMass 30=knownM 30 := by decide +kernel
private theorem z_eq_31 : lowPack 31=knownZ 31 := by decide +kernel
private theorem m_eq_31 : lowMass 31=knownM 31 := by decide +kernel
private theorem z_eq_32 : lowPack 32=knownZ 32 := by decide +kernel
private theorem m_eq_32 : lowMass 32=knownM 32 := by decide +kernel
private theorem z_eq_33 : lowPack 33=knownZ 33 := by decide +kernel
private theorem m_eq_33 : lowMass 33=knownM 33 := by decide +kernel
private theorem z_eq_34 : lowPack 34=knownZ 34 := by decide +kernel
private theorem m_eq_34 : lowMass 34=knownM 34 := by decide +kernel
private theorem z_eq_35 : lowPack 35=knownZ 35 := by decide +kernel
private theorem m_eq_35 : lowMass 35=knownM 35 := by decide +kernel
private theorem z_eq_36 : lowPack 36=knownZ 36 := by decide +kernel
private theorem m_eq_36 : lowMass 36=knownM 36 := by decide +kernel
private theorem z_eq_37 : lowPack 37=knownZ 37 := by decide +kernel
private theorem m_eq_37 : lowMass 37=knownM 37 := by decide +kernel
private theorem z_eq_38 : lowPack 38=knownZ 38 := by decide +kernel
private theorem m_eq_38 : lowMass 38=knownM 38 := by decide +kernel
private theorem z_eq_39 : lowPack 39=knownZ 39 := by decide +kernel
private theorem m_eq_39 : lowMass 39=knownM 39 := by decide +kernel
private theorem z_eq_40 : lowPack 40=knownZ 40 := by decide +kernel
private theorem m_eq_40 : lowMass 40=knownM 40 := by decide +kernel
private theorem z_eq_41 : lowPack 41=knownZ 41 := by decide +kernel
private theorem m_eq_41 : lowMass 41=knownM 41 := by decide +kernel
private theorem z_eq_42 : lowPack 42=knownZ 42 := by decide +kernel
private theorem m_eq_42 : lowMass 42=knownM 42 := by decide +kernel
private theorem z_eq_43 : lowPack 43=knownZ 43 := by decide +kernel
private theorem m_eq_43 : lowMass 43=knownM 43 := by decide +kernel
private theorem z_eq_44 : lowPack 44=knownZ 44 := by decide +kernel
private theorem m_eq_44 : lowMass 44=knownM 44 := by decide +kernel
private theorem z_eq_45 : lowPack 45=knownZ 45 := by decide +kernel
private theorem m_eq_45 : lowMass 45=knownM 45 := by decide +kernel
private theorem z_eq_46 : lowPack 46=knownZ 46 := by decide +kernel
private theorem m_eq_46 : lowMass 46=knownM 46 := by decide +kernel
private theorem z_eq_47 : lowPack 47=knownZ 47 := by decide +kernel
private theorem m_eq_47 : lowMass 47=knownM 47 := by decide +kernel
private theorem z_eq_48 : lowPack 48=knownZ 48 := by decide +kernel
private theorem m_eq_48 : lowMass 48=knownM 48 := by decide +kernel
private theorem z_eq_49 : lowPack 49=knownZ 49 := by decide +kernel
private theorem m_eq_49 : lowMass 49=knownM 49 := by decide +kernel
private theorem z_eq_50 : lowPack 50=knownZ 50 := by decide +kernel
private theorem m_eq_50 : lowMass 50=knownM 50 := by decide +kernel
private theorem z_eq_51 : lowPack 51=knownZ 51 := by decide +kernel
private theorem m_eq_51 : lowMass 51=knownM 51 := by decide +kernel
private theorem z_eq_52 : lowPack 52=knownZ 52 := by decide +kernel
private theorem m_eq_52 : lowMass 52=knownM 52 := by decide +kernel
private theorem z_eq_53 : lowPack 53=knownZ 53 := by decide +kernel
private theorem m_eq_53 : lowMass 53=knownM 53 := by decide +kernel
private theorem z_eq_54 : lowPack 54=knownZ 54 := by decide +kernel
private theorem m_eq_54 : lowMass 54=knownM 54 := by decide +kernel
private theorem z_eq_55 : lowPack 55=knownZ 55 := by decide +kernel
private theorem m_eq_55 : lowMass 55=knownM 55 := by decide +kernel
private theorem z_eq_56 : lowPack 56=knownZ 56 := by decide +kernel
private theorem m_eq_56 : lowMass 56=knownM 56 := by decide +kernel
private theorem z_eq_57 : lowPack 57=knownZ 57 := by decide +kernel
private theorem m_eq_57 : lowMass 57=knownM 57 := by decide +kernel
private theorem z_eq_58 : lowPack 58=knownZ 58 := by decide +kernel
private theorem m_eq_58 : lowMass 58=knownM 58 := by decide +kernel
private theorem z_eq_59 : lowPack 59=knownZ 59 := by decide +kernel
private theorem m_eq_59 : lowMass 59=knownM 59 := by decide +kernel
private theorem z_eq_60 : lowPack 60=knownZ 60 := by decide +kernel
private theorem m_eq_60 : lowMass 60=knownM 60 := by decide +kernel
private theorem z_eq_61 : lowPack 61=knownZ 61 := by decide +kernel
private theorem m_eq_61 : lowMass 61=knownM 61 := by decide +kernel
private theorem z_eq_62 : lowPack 62=knownZ 62 := by decide +kernel
private theorem m_eq_62 : lowMass 62=knownM 62 := by decide +kernel
private theorem z_eq_63 : lowPack 63=knownZ 63 := by decide +kernel
private theorem m_eq_63 : lowMass 63=knownM 63 := by decide +kernel
private theorem z_eq_64 : lowPack 64=knownZ 64 := by decide +kernel
private theorem m_eq_64 : lowMass 64=knownM 64 := by decide +kernel
private theorem z_eq_65 : lowPack 65=knownZ 65 := by decide +kernel
private theorem m_eq_65 : lowMass 65=knownM 65 := by decide +kernel
private theorem z_eq_66 : lowPack 66=knownZ 66 := by decide +kernel
private theorem m_eq_66 : lowMass 66=knownM 66 := by decide +kernel
private theorem z_eq_67 : lowPack 67=knownZ 67 := by decide +kernel
private theorem m_eq_67 : lowMass 67=knownM 67 := by decide +kernel
private theorem z_eq_68 : lowPack 68=knownZ 68 := by decide +kernel
private theorem m_eq_68 : lowMass 68=knownM 68 := by decide +kernel
private theorem z_eq_69 : lowPack 69=knownZ 69 := by decide +kernel
private theorem m_eq_69 : lowMass 69=knownM 69 := by decide +kernel
private theorem z_eq_70 : lowPack 70=knownZ 70 := by decide +kernel
private theorem m_eq_70 : lowMass 70=knownM 70 := by decide +kernel
private theorem z_eq_71 : lowPack 71=knownZ 71 := by decide +kernel
private theorem m_eq_71 : lowMass 71=knownM 71 := by decide +kernel
private theorem z_eq_72 : lowPack 72=knownZ 72 := by decide +kernel
private theorem m_eq_72 : lowMass 72=knownM 72 := by decide +kernel
private theorem z_eq_73 : lowPack 73=knownZ 73 := by decide +kernel
private theorem m_eq_73 : lowMass 73=knownM 73 := by decide +kernel
private theorem z_eq_74 : lowPack 74=knownZ 74 := by decide +kernel
private theorem m_eq_74 : lowMass 74=knownM 74 := by decide +kernel
private theorem z_eq_75 : lowPack 75=knownZ 75 := by decide +kernel
private theorem m_eq_75 : lowMass 75=knownM 75 := by decide +kernel
private theorem z_eq_76 : lowPack 76=knownZ 76 := by decide +kernel
private theorem m_eq_76 : lowMass 76=knownM 76 := by decide +kernel
private theorem z_eq_77 : lowPack 77=knownZ 77 := by decide +kernel
private theorem m_eq_77 : lowMass 77=knownM 77 := by decide +kernel
private theorem z_eq_78 : lowPack 78=knownZ 78 := by decide +kernel
private theorem m_eq_78 : lowMass 78=knownM 78 := by decide +kernel
private theorem z_eq_79 : lowPack 79=knownZ 79 := by decide +kernel
private theorem m_eq_79 : lowMass 79=knownM 79 := by decide +kernel
private theorem z_eq_80 : lowPack 80=knownZ 80 := by decide +kernel
private theorem m_eq_80 : lowMass 80=knownM 80 := by decide +kernel
private theorem z_eq_81 : lowPack 81=knownZ 81 := by decide +kernel
private theorem m_eq_81 : lowMass 81=knownM 81 := by decide +kernel
private theorem z_eq_82 : lowPack 82=knownZ 82 := by decide +kernel
private theorem m_eq_82 : lowMass 82=knownM 82 := by decide +kernel
private theorem z_eq_83 : lowPack 83=knownZ 83 := by decide +kernel
private theorem m_eq_83 : lowMass 83=knownM 83 := by decide +kernel
private theorem z_eq_84 : lowPack 84=knownZ 84 := by decide +kernel
private theorem m_eq_84 : lowMass 84=knownM 84 := by decide +kernel
private theorem z_eq_85 : lowPack 85=knownZ 85 := by decide +kernel
private theorem m_eq_85 : lowMass 85=knownM 85 := by decide +kernel
private theorem z_eq_86 : lowPack 86=knownZ 86 := by decide +kernel
private theorem m_eq_86 : lowMass 86=knownM 86 := by decide +kernel
private theorem z_eq_87 : lowPack 87=knownZ 87 := by decide +kernel
private theorem m_eq_87 : lowMass 87=knownM 87 := by decide +kernel
private theorem z_eq_88 : lowPack 88=knownZ 88 := by decide +kernel
private theorem m_eq_88 : lowMass 88=knownM 88 := by decide +kernel
private theorem z_eq_89 : lowPack 89=knownZ 89 := by decide +kernel
private theorem m_eq_89 : lowMass 89=knownM 89 := by decide +kernel
private theorem z_eq_90 : lowPack 90=knownZ 90 := by decide +kernel
private theorem m_eq_90 : lowMass 90=knownM 90 := by decide +kernel
private theorem z_eq_91 : lowPack 91=knownZ 91 := by decide +kernel
private theorem m_eq_91 : lowMass 91=knownM 91 := by decide +kernel
private theorem z_eq_92 : lowPack 92=knownZ 92 := by decide +kernel
private theorem m_eq_92 : lowMass 92=knownM 92 := by decide +kernel
private theorem z_eq_93 : lowPack 93=knownZ 93 := by decide +kernel
private theorem m_eq_93 : lowMass 93=knownM 93 := by decide +kernel
private theorem z_eq_94 : lowPack 94=knownZ 94 := by decide +kernel
private theorem m_eq_94 : lowMass 94=knownM 94 := by decide +kernel
private theorem z_eq_95 : lowPack 95=knownZ 95 := by decide +kernel
private theorem m_eq_95 : lowMass 95=knownM 95 := by decide +kernel
private theorem z_eq_96 : lowPack 96=knownZ 96 := by decide +kernel
private theorem m_eq_96 : lowMass 96=knownM 96 := by decide +kernel
private theorem z_eq_97 : lowPack 97=knownZ 97 := by decide +kernel
private theorem m_eq_97 : lowMass 97=knownM 97 := by decide +kernel
private theorem z_eq_98 : lowPack 98=knownZ 98 := by decide +kernel
private theorem m_eq_98 : lowMass 98=knownM 98 := by decide +kernel
private theorem z_eq_99 : lowPack 99=knownZ 99 := by decide +kernel
private theorem m_eq_99 : lowMass 99=knownM 99 := by decide +kernel
theorem zSpec {x:ℕ} (h:x<100) : lowPack x=knownZ x := by
  interval_cases x
  · exact z_eq_0
  · exact z_eq_1
  · exact z_eq_2
  · exact z_eq_3
  · exact z_eq_4
  · exact z_eq_5
  · exact z_eq_6
  · exact z_eq_7
  · exact z_eq_8
  · exact z_eq_9
  · exact z_eq_10
  · exact z_eq_11
  · exact z_eq_12
  · exact z_eq_13
  · exact z_eq_14
  · exact z_eq_15
  · exact z_eq_16
  · exact z_eq_17
  · exact z_eq_18
  · exact z_eq_19
  · exact z_eq_20
  · exact z_eq_21
  · exact z_eq_22
  · exact z_eq_23
  · exact z_eq_24
  · exact z_eq_25
  · exact z_eq_26
  · exact z_eq_27
  · exact z_eq_28
  · exact z_eq_29
  · exact z_eq_30
  · exact z_eq_31
  · exact z_eq_32
  · exact z_eq_33
  · exact z_eq_34
  · exact z_eq_35
  · exact z_eq_36
  · exact z_eq_37
  · exact z_eq_38
  · exact z_eq_39
  · exact z_eq_40
  · exact z_eq_41
  · exact z_eq_42
  · exact z_eq_43
  · exact z_eq_44
  · exact z_eq_45
  · exact z_eq_46
  · exact z_eq_47
  · exact z_eq_48
  · exact z_eq_49
  · exact z_eq_50
  · exact z_eq_51
  · exact z_eq_52
  · exact z_eq_53
  · exact z_eq_54
  · exact z_eq_55
  · exact z_eq_56
  · exact z_eq_57
  · exact z_eq_58
  · exact z_eq_59
  · exact z_eq_60
  · exact z_eq_61
  · exact z_eq_62
  · exact z_eq_63
  · exact z_eq_64
  · exact z_eq_65
  · exact z_eq_66
  · exact z_eq_67
  · exact z_eq_68
  · exact z_eq_69
  · exact z_eq_70
  · exact z_eq_71
  · exact z_eq_72
  · exact z_eq_73
  · exact z_eq_74
  · exact z_eq_75
  · exact z_eq_76
  · exact z_eq_77
  · exact z_eq_78
  · exact z_eq_79
  · exact z_eq_80
  · exact z_eq_81
  · exact z_eq_82
  · exact z_eq_83
  · exact z_eq_84
  · exact z_eq_85
  · exact z_eq_86
  · exact z_eq_87
  · exact z_eq_88
  · exact z_eq_89
  · exact z_eq_90
  · exact z_eq_91
  · exact z_eq_92
  · exact z_eq_93
  · exact z_eq_94
  · exact z_eq_95
  · exact z_eq_96
  · exact z_eq_97
  · exact z_eq_98
  · exact z_eq_99
theorem mSpec {x:ℕ} (h:x<100) : lowMass x=knownM x := by
  interval_cases x
  · exact m_eq_0
  · exact m_eq_1
  · exact m_eq_2
  · exact m_eq_3
  · exact m_eq_4
  · exact m_eq_5
  · exact m_eq_6
  · exact m_eq_7
  · exact m_eq_8
  · exact m_eq_9
  · exact m_eq_10
  · exact m_eq_11
  · exact m_eq_12
  · exact m_eq_13
  · exact m_eq_14
  · exact m_eq_15
  · exact m_eq_16
  · exact m_eq_17
  · exact m_eq_18
  · exact m_eq_19
  · exact m_eq_20
  · exact m_eq_21
  · exact m_eq_22
  · exact m_eq_23
  · exact m_eq_24
  · exact m_eq_25
  · exact m_eq_26
  · exact m_eq_27
  · exact m_eq_28
  · exact m_eq_29
  · exact m_eq_30
  · exact m_eq_31
  · exact m_eq_32
  · exact m_eq_33
  · exact m_eq_34
  · exact m_eq_35
  · exact m_eq_36
  · exact m_eq_37
  · exact m_eq_38
  · exact m_eq_39
  · exact m_eq_40
  · exact m_eq_41
  · exact m_eq_42
  · exact m_eq_43
  · exact m_eq_44
  · exact m_eq_45
  · exact m_eq_46
  · exact m_eq_47
  · exact m_eq_48
  · exact m_eq_49
  · exact m_eq_50
  · exact m_eq_51
  · exact m_eq_52
  · exact m_eq_53
  · exact m_eq_54
  · exact m_eq_55
  · exact m_eq_56
  · exact m_eq_57
  · exact m_eq_58
  · exact m_eq_59
  · exact m_eq_60
  · exact m_eq_61
  · exact m_eq_62
  · exact m_eq_63
  · exact m_eq_64
  · exact m_eq_65
  · exact m_eq_66
  · exact m_eq_67
  · exact m_eq_68
  · exact m_eq_69
  · exact m_eq_70
  · exact m_eq_71
  · exact m_eq_72
  · exact m_eq_73
  · exact m_eq_74
  · exact m_eq_75
  · exact m_eq_76
  · exact m_eq_77
  · exact m_eq_78
  · exact m_eq_79
  · exact m_eq_80
  · exact m_eq_81
  · exact m_eq_82
  · exact m_eq_83
  · exact m_eq_84
  · exact m_eq_85
  · exact m_eq_86
  · exact m_eq_87
  · exact m_eq_88
  · exact m_eq_89
  · exact m_eq_90
  · exact m_eq_91
  · exact m_eq_92
  · exact m_eq_93
  · exact m_eq_94
  · exact m_eq_95
  · exact m_eq_96
  · exact m_eq_97
  · exact m_eq_98
  · exact m_eq_99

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

namespace A093811TailCoefficients

theorem gap10 (t : ℕ) : 10*(10^t-9^t) ≤ t*10^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hn : 9^t ≤ (10:ℕ)^t := Nat.pow_le_pow_left (by decide) _
    have step : 10*(10^t*10-9^t*9) ≤ 10*(10^t-9^t)*9 + 10*10^t := by omega
    rw [pow_succ, pow_succ]
    calc
      _ ≤ 10*(10^t-9^t)*9 + 10*10^t := step
      _ ≤ (t*10^t)*9 + 10*10^t := Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ ≤ (t*10^t)*10 + 10*10^t := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by decide : (9:ℕ)≤10)) _
      _ = _ := by ring

theorem exp_envelope (t : ℕ) : 8*t*729^t ≤ 10*1000^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    by_cases small : t < 3
    · have cases : t=0 ∨ t=1 ∨ t=2 := by omega
      rcases cases with rfl|rfl|rfl <;> decide
    · have step : 729*(t+1) ≤ 1000*t := by omega
      have h := Nat.mul_le_mul ih step
      have bound : t*(8*(t+1)*729^(t+1)) ≤ t*(10*1000^(t+1)) := calc
        t*(8*(t+1)*729^(t+1)) = (8*t*729^t)*(729*(t+1)) := by rw [pow_succ]; ring
        _ ≤ (10*1000^t)*(1000*t) := h
        _ = t*(10*1000^(t+1)) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left bound (by omega)

theorem middle (t : ℕ) : 8*729^t*(10^t-9^t) ≤ 10000^t := by
  have a := Nat.mul_le_mul_left (8*729^t) (gap10 t)
  have b := Nat.mul_le_mul_right (10^t) (exp_envelope t)
  have bound : 10*(8*729^t*(10^t-9^t)) ≤ 10*10000^t := calc
    10*(8*729^t*(10^t-9^t)) = (8*729^t)*(10*(10^t-9^t)) := by ring
    _ ≤ (8*729^t)*(t*10^t) := a
    _ = (8*t*729^t)*10^t := by ring
    _ ≤ (10*1000^t)*10^t := b
    _ = 10*(1000*10)^t := by rw [mul_pow]; ring
    _ = 10*10000^t := rfl
  exact Nat.le_of_mul_le_mul_left bound (by decide)

theorem tail_coeff (t : ℕ) (pos : 0<t) : 4*7290^t ≤ 3*10000^t := by
  cases t with
  | zero => omega
  | succ t =>
    have ht : 7290^t ≤ (10000:ℕ)^t := Nat.pow_le_pow_left (by decide) _
    rw [pow_succ,pow_succ]
    calc
      _ = 7290^t*(4*7290) := by ring
      _ ≤ 10000^t*(3*10000) := Nat.mul_le_mul ht (by decide)
      _ = _ := by ring

theorem raw_majorant {A E V G : ℕ} (base : A+V<G) (envelope : 6*(A+V)+E<8*G)
    (t : ℕ) : 6561^t*A + (729^t*(10^t-9^t))*E + 7290^t*V < 10000^t*G := by
  cases t with
  | zero => simpa using base
  | succ t =>
    let u := t+1
    have hc : 4*7290^u ≤ 3*10000^u := tail_coeff u (by dsimp [u]; omega)
    have ha : 4*6561^u ≤ 3*10000^u :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (6561:ℕ)≤7290) _)).trans hc
    have a := Nat.mul_le_mul_right (2*A) ha
    have v := Nat.mul_le_mul_right (2*V) hc
    have e := Nat.mul_le_mul_right E (middle u)
    have g := Nat.mul_lt_mul_of_pos_left envelope (show 0<(10000:ℕ)^u from Nat.pow_pos (by decide))
    change 6561^u*A + (729^u*(10^u-9^u))*E + 7290^u*V < 10000^u*G
    have z : 8*(6561^u*A+(729^u*(10^u-9^u))*E+7290^u*V) < 8*(10000^u*G) := calc
      _ = (4*6561^u)*(2*A) + (8*729^u*(10^u-9^u))*E + (4*7290^u)*(2*V) := by ring
      _ ≤ (3*10000^u)*(2*A) + 10000^u*E + (3*10000^u)*(2*V) := Nat.add_le_add (Nat.add_le_add a e) v
      _ = 10000^u*(6*(A+V)+E) := by ring
      _ < 10000^u*(8*G) := g
      _ = 8*(10000^u*G) := by ring
    omega

end A093811TailCoefficients

namespace RecordDigitBoundGrouped.FullTail
open RecordDigitBoundGrouped RecordDigitBound Finset LTS_A093811Tau LTS_A093811Padded A093811TailCoefficients

private theorem mix_next (m : ℕ) : geomMix (m+1) = 9*geomMix m + 10^m := by
  unfold geomMix
  rw [Finset.sum_range_succ,Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ej : m-j = (m-1-j)+1 := by have hx := Finset.mem_range.mp hj; omega
  rw [ej,pow_succ]; ring

private theorem mix_add (m t : ℕ) : geomMix (m+t) = 9^t*geomMix m + 10^m*geomMix t := by
  induction t with
  | zero => simp [geomMix]
  | succ t ih =>
    rw [show m+(t+1)=m+t+1 by omega,mix_next,mix_next,ih,pow_succ,pow_add]; ring

private theorem mix_diff (m : ℕ) : geomMix m = 10^m-9^m := by
  suffices geomMix m + 9^m = 10^m by omega
  induction m with
  | zero => decide
  | succ m ih =>
    rw [mix_next,pow_succ,pow_succ]
    calc
      9*geomMix m+10^m+9^m*9 = 9*(geomMix m+9^m)+10^m := by ring
      _ = 10^m*10 := by rw [ih]; ring

private def coarseSum (l h k : ℕ) : ℕ :=
  sumIcoNat (10^k) (10^(k+1)) (coarseHead l h k)

private def coeffZ (l h k x : ℕ) : ℕ :=
  coarseSum l h k * 10^(6-(k+2)) * lowMass x

private theorem raw_shift (l h k x t : ℕ) (hk:k+2≤6) :
    fastRaw l h (6+t) k 2 (k+1) (lowCap x) =
    9^t*fastRaw l h 6 k 2 (k+1) (lowCap x) + (10^t-9^t)*coeffZ l h k x := by
  let block := fun i => sumIcoNat (i*10) ((i+1)*10) (lowCap x)
  have R : ∀ i<10, sumIcoNat (i*10) ((i+1)*10) (lowCap x)=block i := by intros; rfl
  have T : sumRangeNat (lowCap x) 100=lowMass x := rfl
  rw [fastRawW2Block_eq (J:=6+t) (lowCap x) block (lowMass x) R T,
      fastRawW2Block_eq (J:=6) (lowCap x) block (lowMass x) R T]
  unfold fastRawW2Block coeffZ coarseSum
  dsimp only
  rw [show 6+t-(k+2)=(6-(k+2))+t by omega,pow_add,mix_add,mix_diff t]
  ring

private theorem scaled_tau (t hi x n : ℕ) (nz:n≠0)
    (up:n≤bandUpper (20+4*t) hi)
    (h2:(x%4==2)=true → n%4=2) (h5:(x%5!=0)=true → ¬5∣n) :
    n.divisors.card ≤ 10^t * (bandTau 20 hi x+1) := by
  let a := (x%4==2)
  let b := (x%5!=0)
  have g := chooseTau_gate (bandUpper 20 hi) a b
  let T := chooseTau (bandUpper 20 hi) a b + 1
  have gt : gridTauNumerator a b * bandUpper 20 hi < gridTauDenominator a b*T^4 := g
  have upEq : bandUpper (20+4*t) hi = bandUpper 20 hi*(10^t)^4 := by
    unfold bandUpper
    rw [show 20+4*t-3=20-3+t*4 by omega,pow_add,pow_mul]; ring
  apply gridTau_bound nz up h2 h5
  change gridTauNumerator a b*bandUpper (20+4*t) hi < gridTauDenominator a b*(10^t*T+1)^4
  calc
    _ = (gridTauNumerator a b*bandUpper 20 hi)*(10^t)^4 := by rw [upEq]; ring
    _ < (gridTauDenominator a b*T^4)*(10^t)^4 :=
      Nat.mul_lt_mul_of_pos_right gt (Nat.pow_pos (Nat.pow_pos (by decide : (0:ℕ)<10)))
    _ = gridTauDenominator a b*(10^t*T)^4 := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)

end RecordDigitBoundGrouped.FullTail

namespace RecordDigitBoundGrouped.FullTail
open RecordDigitBoundGrouped RecordDigitBound Finset LTS_A093811Tau LTS_A093811Padded A093811TailCoefficients

private def tailLiteral (l h kg H M C x : ℕ) : Bool :=
  let A := bandValue H (knownZ x) * 9^7
  let E := (C*10^(6-(kg+2))*knownM x) * 9^7
  let V := (bandTau 20 h x+1) * digitRangeBound 0 h * 9^8
  let G := l*10^14
  decide (M*knownM x<bandBase) && decide (A+V<G) && decide (6*(A+V)+E<8*G)

private theorem row_all_widths {n K st l h kg p x W M C : ℕ}
    (baseK:17+4*st≤K) (upperK:K≤20+4*st) (hk:kg+2≤6)
    (lower:10^(K-1)≤n) (head:n/10^(K-3)=p) (hlo:l≤p) (hhi:p≤h)
    (xs:x=n%100) (hW:groupHigh 6 kg l h=W) (hM:groupMass 6 kg l h=M)
    (hC:coarseSum l h kg=C) (gate:tailLiteral l h kg W M C x=true) :
    (∑ d∈n.divisors, digitProd (n/d)) < n := by
  have hx : x<100 := xs ▸ Nat.mod_lt _ (by decide)
  let F := fastRaw l h 6 kg 2 (kg+1) (lowCap x)
  let Z := coeffZ l h kg x
  let T := bandTau 20 h x+1
  let B := digitRangeBound 0 h
  let G := l*10^14
  change (decide (M*knownM x<bandBase) && decide (bandValue W (knownZ x)*9^7 +
    (bandTau 20 h x+1)*digitRangeBound 0 h*9^8 < l*10^14) && decide
    (6*(bandValue W (knownZ x)*9^7 + (bandTau 20 h x+1)*digitRangeBound 0 h*9^8) +
    (C*10^(6-(kg+2))*knownM x)*9^7 < 8*(l*10^14)))=true at gate
  simp only [Bool.and_eq_true,decide_eq_true_eq] at gate
  obtain ⟨⟨carry,base⟩,edge⟩ := gate
  have car : groupMass 6 kg l h * lowMass x < bandBase := by rw [hM,mSpec hx];exact carry
  have E0 : bandValue W (knownZ x)=F := by
    rw [←hW,←zSpec hx]
    exact packed_fastRaw (l:=l) (h:=h) (J:=6) (k:=kg) (w:=2) (cut:=kg+1) (B:=bandBase)
      (by omega) (by decide) (by decide) (lowCap x) car
  have Z0 : C*10^(6-(kg+2))*knownM x=Z := by rw [←hC,←mSpec hx];rfl
  rw [E0] at base edge
  rw [Z0] at edge
  have coef := raw_majorant (A:=F*9^7) (E:=Z*9^7) (V:=T*B*9^8) (G:=G) base edge st
  have npos : n≠0 := ((Nat.pow_pos (by decide : (0:ℕ)<10)).trans_le lower).ne'
  have nUB : n≤bandUpper (20+4*st) h := by
    have bpos : 0<(10:ℕ)^(K-3) := Nat.pow_pos (by decide)
    have b1 := (Nat.div_lt_iff_lt_mul bpos).mp (show n/10^(K-3)<h+1 by omega)
    exact b1.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have b2 : (x%4==2)=true → n%4=2 := by
    intro hh
    have hg:=beq_iff_eq.mp hh
    rwa [xs,Nat.mod_mod_of_dvd _ (by decide : 4∣100)] at hg
  have b5 : (x%5!=0)=true → ¬5∣n := by
    intro hh hd
    have hg:x%5=n%5 := by rw [xs,Nat.mod_mod_of_dvd _ (by decide : 5∣100)]
    rw [hg,Nat.mod_eq_zero_of_dvd hd] at hh
    contradiction
  have tau := scaled_tau st h x n npos nUB b2 b5
  have cap : rawScoreW 2 p (6+st) (n%10^2) ≤ fastRaw l h (6+st) kg 2 (kg+1) (lowCap x) := by
    rw [show (10:ℕ)^2=100 by decide,←xs]
    exact raw_le_grouped hlo hhi (by omega) (by omega) (lowCap x) (fun u _=>compactSuffixCap_upper 2 x u)
  apply prefix_tau_grid_band (L:=17+4*st) (t:=3) (ts:=by decide) (rl:=by omega) (rt:=by omega)
    baseK lower head hlo hhi tau cap
  have e1 : 17+4*st-(3+(6+st-1)+2)=7+3*st := by omega
  have e2 : 17+4*st-3-(6+st)=8+3*st := by omega
  have e3 : 17+4*st-3=14+4*st := by omega
  rw [e1,e2,e3,raw_shift l h kg x st hk,pow_add,pow_add,pow_add]
  change (9^st*F+(10^st-9^st)*Z)*(9^7*9^(3*st)) +
    (10^st*T)*(B*(9^8*9^(3*st))) < l*(10^14*10^(4*st))
  have p729 : (9:ℕ)^(3*st)=729^st := by rw [pow_mul];rfl
  have p10000 : (10:ℕ)^(4*st)=10000^st := by rw [pow_mul];rfl
  have p6561 : (9:ℕ)^st*729^st=6561^st := by rw [←mul_pow];rfl
  have p7290 : (10:ℕ)^st*729^st=7290^st := by rw [←mul_pow];rfl
  rw [p729,p10000]
  calc
    _ = ((9:ℕ)^st*729^st)*(F*9^7) + (729^st*(10^st-9^st))*(Z*9^7) +
        (10^st*729^st)*(T*B*9^8) := by ring
    _ < 10000^st*G := by rw [p6561,p7290];exact coef
    _ = _ := by dsimp [G];ring

end RecordDigitBoundGrouped.FullTail

namespace RecordDigitBoundGrouped.FullTail
open RecordDigitBoundGrouped RecordDigitBound Finset LTS_A093811Tau LTS_A093811Padded A093811TailCoefficients
private structure TailRow where
  l : ℕ
  h : ℕ
  kg : ℕ
  W : ℕ
  M : ℕ
  C : ℕ
  xs : List ℕ
  mask : ℕ
  mEq : mask=suffixBits xs
  kgSmall : kg+2≤6
  wEq : groupHigh 6 kg l h=W
  massEq : groupMass 6 kg l h=M
  cEq : coarseSum l h kg=C
  accepts : xs.all (tailLiteral l h kg W M C)=true

private def window (a b : ℕ) : List TailRow → ℕ
  | [] => 0
  | r::rs => (if r.l≤a ∧ b≤r.h then r.mask else 0) ||| window a b rs

private theorem tail_covered {a b x : ℕ} {rs : List TailRow}
    (hx:(window a b rs).testBit x=true) :
    ∃ r∈rs, r.l≤a ∧ b≤r.h ∧ x∈r.xs := by
  induction rs with
  | nil => simp [window] at hx
  | cons r rs ih =>
    simp only [window,Nat.testBit_or,Bool.or_eq_true] at hx
    rcases hx with first|second
    · by_cases h:r.l≤a ∧ b≤r.h
      · have bm : (suffixBits r.xs).testBit x=true := by simpa only [if_pos h,←r.mEq] using first
        exact ⟨r,List.mem_cons_self,h.1,h.2,(suffixBits_spec _ _).mp bm⟩
      · simp [h] at first
    · obtain ⟨s,hs,la,bh,xs⟩:=ih second
      exact ⟨s,List.mem_cons_of_mem _ hs,la,bh,xs⟩

private def v0 : ℕ := inflateDecimalWeights 26 64 7 26562336161458209580967103328515774832484212286928326049046462683001443683184970804368720941371065053240383427763309188371611226118209987007749152411787904422089624127500918786375875279239249696302172306129168829092280893015787749471733534246384598818430726547453148826855217034513389884574519229651287687236463752349342107834853729754565661641449558287949482630637521298392204339940447362177529043308494309617320351765536953535778211335131052896919251205074130577799406562767374720779561832770035196157997765003354082669495813354402704182744443248366885104845319099896554946358190337634869893409211722611701049765414466362107128997251501056140823975321282928740754190126600471079332910011866425352697585383723178501174303542828810072274200799428644616241669551066101531529428090676
private def row0 : TailRow where
  l:=800
  h:=899
  kg:=1
  W:=v0
  M:=476285610
  C:=10011
  xs:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,69,70,71,72,73,74,75,77,78,79,80,81,82,83,84,85,86,87,89,90,91,92,93,94,95,97,98,99]
  mask:=1188112876851132087740758228991
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v1 : ℕ := inflateDecimalWeights 26 64 7 26757507625030236599471289926309627280461906997937162380447725739005239906986688868363021958359819474949509189066925724691745760662549894150609890778160522852195886614911307454186187095788123055648981851517749448630669931478278352471568383160568126873430928415534349357431563836997276281972207375633699047902464782716090816467980713125748490627687776047664088678620142463483493227436446225930442274347113096036918750339882494782977658249268024789603518357978375999666143266549338257582929686306279446348622185436384456321609824471715137802313450658660803029369595411202381529076382006548206013401929658214026362896499805536280635622361941154725982135761015168487310298805473905343260618455062312517143796025387933517308796346846497583025610906631211943380749304724878311174769813638
private def row1 : TailRow where
  l:=900
  h:=999
  kg:=2
  W:=v1
  M:=493984332
  C:=101412
  xs:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,89,90,91,92,93,94,95,97,98,99]
  mask:=1188112952704143718834434473983
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v2 : ℕ := inflateDecimalWeights 26 64 7 24053027295899250704993671890003512563426198842140696251881803116003255898670242029013539493604122460534437065571640000672695420488176038208803184335123989982814797380815036775170676089907049997560476226561806923277601263778415245354534245651696547118532953975902210086326500794512806138544540257862697830615971487439383045913113789087431205366859600213343073356365672809360127452575696495898355887023984536521158722634438588493364014481671319192657298770340364696897949766799412303320313797409064873450066844569851890492245541745144259703851323099319846357370408150279788607628326654602964286502329014975684529911965116209706348515702157579798762543806658202087361438906982437870992516837988857030310360948444787214688842582149311057620130852153726012256574969142593749624286337005
private def row2 : TailRow where
  l:=700
  h:=799
  kg:=1
  W:=v2
  M:=440656358
  C:=9086
  xs:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54,55,57,58,59,60,61,62,63,65,66,67,69,70,71,72,73,74,75,77,78,79,80,81,82,83,85,86,87,89,90,91,93,94,95,97,98,99]
  mask:=1183141773862357649431642243071
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v3 : ℕ := inflateDecimalWeights 25 64 7 33696780589092350177620581023664254478711345140932077315295698897138241349064495986833736019304457343436069537688398713153451682397865377971553567362273301037503175967968337647818749941805937131099516730234664722717624625443600969306594417824803089535210517327448633809984827167409412534968123519729238864641267588698089949240843198931457244040514689171264692065195154826057725551978330699172210565672178539151514262474171637029139718591297846221130693170018700942817400016953906364478616602121850711171555732572653329710885541066469775666256086378291345714544025372511578892384854292497604295062232639349705272083396918974824849319035188582179867797781989375166484434603746034103541846513752662713101287014710492709516289899265403447395293879201518553
private def row3 : TailRow where
  l:=600
  h:=699
  kg:=1
  W:=v3
  M:=387067401
  C:=8172
  xs:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54,55,57,58,59,60,61,62,63,65,66,67,69,70,71,73,74,75,77,78,79,80,81,82,83,85,86,87,89,90,91,93,94,95,97,98,99]
  mask:=1183141769139991166493277552639
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v4 : ℕ := inflateDecimalWeights 25 64 7 30182170157351474417746847574922123694970315526722711701820468693868586617841059342237770805577982436778636602106842266860814652486519806979207484837708368655006539252230344030373980457006922215260536805633987544330432965085734582902494784903851752597983493168297418889078273632691152491857130673086289437021075397003952486884083940283801441859100652053782558693183097757125187406024329960355923385002558144524340848236245126981003718711017548027189703322047899063904237327965838600152164808090549766270569118291862603177420686264780136555803628734660200057358183084841997347764876186702894136018951101753423092383386644114901723373098047109704088988616730735441886079412198676237762334415765297710407227422032248279256558195318973334409044253605417293
private def row4 : TailRow where
  l:=500
  h:=599
  kg:=1
  W:=v4
  M:=350777957
  C:=7232
  xs:=[0,1,2,3,5,6,7,8,9,10,11,13,14,15,17,18,19,20,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,40,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,60,61,62,63,65,66,67,69,70,71,73,74,75,77,78,79,80,81,82,83,85,86,87,89,90,91,93,94,95,97,98,99]
  mask:=1183141769139986645296883888111
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v5 : ℕ := inflateDecimalWeights 24 64 7 33552235864148514824506055561188092340790692850637609117735151595135660728826775635863998385895498838715951257018839221898160212439987082899606095121608966156214144824477933801600454596443141706504900458497021010910083130615901712218138088021831970030069873904610780468582125081674986201931769821371474512019125760492091928370854483177365084271726873830530151354197365784724045177184927980022877011482085525469515132583087161819947604589779255544857613425643072174174296794203168070570888207544314766266759139222990173986046348750060006420506832576418522199154561561128272436240926658360910180989660773836177728950456769187265549702356066806889355104677145839677460022676830637758145191231697991669439452990448957772307134
private def row5 : TailRow where
  l:=300
  h:=399
  kg:=1
  W:=v5
  M:=247357569
  C:=5142
  xs:=[0,1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,40,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,60,61,62,63,65,66,67,69,70,71,73,74,75,77,78,79,80,81,82,83,85,86,87,89,90,91,93,94,95,97,98,99]
  mask:=1183141769139986645296883887855
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v6 : ℕ := inflateDecimalWeights 25 64 7 25414767203173075942225207669913694554195863620754486291117264705920933660509649255241225670923423924451918989641511597849564087694223009685247733418975381595915869854775705007943499359746917454778566557824717617367973344813827393377282371414546645417254932150597265408804327889391631470687726070040060982465106370804007889111388350594287703968417543880605338079143113447546638100166799755032540517342232424309541280700833893387535753087346772506388511560207699377735220184391719853277020802761414649447389823870192668151631893255094846546690282536536579370884598188959061964918065049612223605550801624473495259626404472184172805983064999368520371348204733504951753733171571156657140619157728502778231798466891755396779465934616775355063819693153484853
private def row6 : TailRow where
  l:=400
  h:=499
  kg:=1
  W:=v6
  M:=296165774
  C:=6194
  xs:=[0,1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,40,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,60,61,62,63,65,66,67,69,70,71,73,74,75,77,78,79,80,81,82,83,85,86,87,89,90,91,93,94,95,97,98,99]
  mask:=1183141769139986645296883887855
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v7 : ℕ := inflateDecimalWeights 24 64 7 26120155901818554389482679245581770253312847756842331291227893031013593627222593213630898567780598585766784234468685335160414774182444468733587579669299047452581300503604042324081516232281127071954008253132997626869397707940311606758756834733974932669032450561525359207401831039281730755136657709498166562840278422448469341192585333997286123806274819823807283723815220873955424389308963713569065874578414600000214227709600120130225050316803682418335191111277604273075892657743952536786345515691418330216643284714609915567344811754011117919290626415182155425451124407194713112411250968778135032239430279335064603818134038175899245444268794991759612188113629026727345887153012629196109766893821353620981251231338202817511672
private def row7 : TailRow where
  l:=200
  h:=299
  kg:=1
  W:=v7
  M:=193572217
  C:=4042
  xs:=[0,1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,40,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,60,61,62,63,65,66,67,69,70,71,73,74,75,77,78,79,80,81,82,83,85,86,87,89,90,91,93,94,95,97,99]
  mask:=866229119082929294922708086511
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v8 : ℕ := inflateDecimalWeights 23 64 7 27813662044201008911260609034621156389620546449618954912766922592747815414510448719686832577182888375613943393064681271056876327179805793484047536912699903509880786508312216932691910692249585302971504702287220554952441157110533876954695189908628530683486251543192374894321383047287409473188089001727263607007229881340533072399109023773948383898535172596362851635943698517946623753522327836385215349477212241100911363813925556337621223168506719631869233475811145793247891412592661175560220587308650171433142937511011091792430864519006133201355917629069290594312160799734107656945874490130821614089324139788640011115665906059613658183682799143977450300186423570851998255157211457149137356545512
private def row8 : TailRow where
  l:=100
  h:=199
  kg:=1
  W:=v8
  M:=134290843
  C:=2815
  xs:=[0,1,3,5,7,9,10,11,13,15,17,19,21,23,27,29,30,31,33,35,37,39,41,43,45,47,49,50,51,53,57,59,61,63,67,69,70,71,73,77,79,81,83,87,89,90,91,93,97,99]
  mask:=806685536672809844392430579371
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v9 : ℕ := inflateDecimalWeights 22 64 7 32626710406084210919389404624616381751722410282714839917522116284974022914477710860697082659260141330989730230356446415537937909072955260799077959369783162516122880117591693533370012461333006666803320706656547557915160032195296908120307946860063911715240145274088206236825529421173481889569744759150002305645855672533944572881074791835228926205227847033332531387479949610005291166131525608475385165082163975937123266526030127747073233133082069564096751801620363740806075581022191667655294602385361315338897699040848184088389865364018924398502069573625705529306234024313958133821859317916186361593786400215946452289007233898854381472196802578872395402882841250347
private def row9 : TailRow where
  l:=100
  h:=149
  kg:=1
  W:=v9
  M:=96761194
  C:=2086
  xs:=[2,6,14,18,20,22,25,26,34,38,40,42,46,54,55,58,60,62,65,66,74,75,78,80,82,85,86,94,95,98]
  mask:=376456232467176800904453308484
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v10 : ℕ := inflateDecimalWeights 23 64 7 26657653882424711245671775463905694751242411328302597811770107978207628674492589575338066534655875833003289437040185278422482187825029693227710695532143975584202071707257807395804321348646381100145588735172592479312657429919459592195475888097690494450342356118361112885576037796558780880718798510622953617158867730089714491515735950965067456033466701256909252934608776046456888459704366399737055448671945557104464644930527522128411610042064778184597869294527670294271876008111306986267559611323373324125670793579327208797486015498156869694628892547161140229872583082378476871132015665328569039297105045063672350219207814455397978348928405149564390392407366974623101576092848451141680940104689
private def row10 : TailRow where
  l:=150
  h:=199
  kg:=1
  W:=v10
  M:=127611997
  C:=2662
  xs:=[2,6,14,18,20,22,25,26,34,38,40,42,46,54,55,58,60,62,65,66,74,75,78,80,82,85,86,94,95,98]
  mask:=376456232467176800904453308484
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v11 : ℕ := inflateDecimalWeights 24 64 7 33752357743133021467109762583969286093002059904703338735600619715837100694799890427483061398473427612083413018555024949751756783876157773089042544260734096884340136391968113077559844477417600559300083601889679805022617941872435808406336456462918470182823711872457297484639713519274458846218908974132286001826148013476275148904216136967160084087126865105071349918165099052199555561154496386648939563630974823098195292299181020247838942653389199394343074230431784324161828684250898714841749451906864240893109051235568005141184230440846541303717696691321589475409023992397100215690646538628431527972963804153303937516070925615941278046618881853864628641310457665664176126654327939372851675135368296775024539651707968983613658
private def row11 : TailRow where
  l:=400
  h:=449
  kg:=1
  W:=v11
  M:=236925213
  C:=5208
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96]
  mask:=84508831088242756199819317520
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v12 : ℕ := inflateDecimalWeights 25 64 7 23293383364408551877500973718416498728644558551590786467552811616111149437401169703628514431931345604176628866877065181279514618186546649401686533036379921448305116383715127235169408778560439867099517124502004150139829180299337059822436207779518583161697492093186767618485555171899380215402107773351545188271495088278224245554147852285615586824848627413465262845123296382284743451162909435446160268699278494473822919184137007651504235310685386611653935540200423378001276234664114362628384591516352835033852916539696535395932755800748767009175937842181840704651499245543868699848704416380726326771079099769188387598363408236785901965381760965098748443788245358266505848537967639327728457954263542933993533195864732246991711595809260329438131043637948912
private def row12 : TailRow where
  l:=450
  h:=499
  kg:=1
  W:=v12
  M:=273988285
  C:=5713
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,92,96]
  mask:=84199346078421411131094536464
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v13 : ℕ := inflateDecimalWeights 24 64 7 35606791602061551457186482269731843177389181237299790826524729112249602527379770274862755896433449160457297880058301307512941712473342446966402334639999119721065506294431831036507834380446925341349514609334699683199082549003423009097678772006175832644451865757713860042928656468465793566242030678764787879042011885203899867985898572448557893644006205634006218666858793581426168417510012328583707904651771806351619742127328636444963175945397546803823159779367875500744267242089682817142543285089821801506829706380361172684468275744681518559391838649538478969044649671352927586511193617026999969587893851546830040119433294824498838113788999622379062603144217447751349127146342383205652317457702522815454725205614343015566113
private def row13 : TailRow where
  l:=500
  h:=549
  kg:=2
  W:=v13
  M:=270575088
  C:=57714
  xs:=[4,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96]
  mask:=84508831088242756199819317264
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v14 : ℕ := inflateDecimalWeights 23 64 7 43197779239746343413299607154969306555441120482799884417026274655197931828001331106742150659821117429373330990585591429820411810613583798156596301967718551092921957315760563999168837253768970106623591285989516301229603048796143215916913845730542816886144511646662215414489140747056525604277907951514385189630908218131104068424672129067473001206695305525856384137624960836202054123042800525655496283254680349241530077876078212093716261014981358341117732008900075151192182872904857074088597174412142049232874578055339895429313007273648311983084203483766006605706081619529644233525532757783781676471707550986444356942205948887891142242216315317202897666638838542242642728485466605509978113900325
private def row14 : TailRow where
  l:=300
  h:=349
  kg:=1
  W:=v14
  M:=197700053
  C:=4262
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,84,92]
  mask:=4971108006293347623227166992
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v15 : ℕ := inflateDecimalWeights 25 64 7 27933301678392558521424455065685006629258371839305467889914882525557172078252804350320785961950821939529227634872856089862184701693233273291476496852335090448583012524645353602889412069278936369980758217351320915812067254322732700273424898808890999438706774130260217498589963276339537662839506107295602991308743037633088344541149670728308607201517644453533428703884975760857077171974563126107809552222048563473887173309379873575383564092704124014319716040042349873361133208104762126994773463654976494584408598276396533202578645898384136232347689968311467727434701978147359673490082524002723797912249229634620773454604917464187925984502981303894972411884651554954689566001286371282968793914453436098759237876106129115986825844285815462967182796450602781
private def row15 : TailRow where
  l:=550
  h:=599
  kg:=1
  W:=v15
  M:=325994791
  C:=6709
  xs:=[4,12,16,24,28,32,36,44,48,52,56,64,68,72,84,92]
  mask:=4971108006293347623227166736
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v16 : ℕ := inflateDecimalWeights 24 64 7 31030993704014944365550086230589203595488939575444324429193854963731777811014152526580731415565458868281014717515064059832455371445695967099957107714907410191712343652686792280214361437974402665334743748105842991217362081274292742001448628034627609599131741981040884810147988615283800911275716506818689206561666107436535060942835969766764985246167309225452906624650146840648543016584391202515075615621912545919050056448391094531658252397753456091170799503908931533645646179301741597018715085688437484040792414849269696871074627251439739603725020522841595014984001035852008141367107252573704528995788064912031601298321199194013496805227248630807538163383813504214967933907847958647389175558789714717966900588731582077672954
private def row16 : TailRow where
  l:=350
  h:=399
  kg:=1
  W:=v16
  M:=232062279
  C:=4785
  xs:=[4,8,12,16,24,28,32,36,44,52,64,72,84]
  mask:=19347553931582275263205648
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v17 : ℕ := inflateDecimalWeights 24 64 7 45992599367732592594676510133673577713291002825304106048320792700555904072392449242307632049387516579989862831628672603006824908762775644514749816826185780473221716869265077533531631801865296229516644605820775066187011247410005673330825646664653514014463586716557618304731561868037310939515789955861120833796636538023302786056705379718754776662992417591013458215528736791203591878946396071077727162340352894959098389165600743076849472781879122515528852084639904734735599833393284750733909419445584980469578817002107308039612480266864191306601886718894501232721318432791283715388813760300824035727779301393957791906020076801151528827057129842452566873777763223371932391593108887644533221931383006066885802505196949754612462
private def row17 : TailRow where
  l:=600
  h:=649
  kg:=1
  W:=v17
  M:=309512537
  C:=6965
  xs:=[36,48,56,64,68,72,76,84,88,92,96]
  mask:=84508831088238235003425652736
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v18 : ℕ := inflateDecimalWeights 25 64 7 30211147572243366978094123504267051018821074601682437861795669984119588778774506148968580408459894163373294906669474821643471097065057672804049878372617189007819427209036327934789674847603078389131501840668661880781193793930399745338180431019540755166481057186152790742463221487600876736567338539735625782233200822843487156779987395169200024938948641403678698269999776432025267294658141198780393817731281204501390009850391694292296839896018390331824263630018386880828586839899770807355303484081857843487964880999145903978285870543681622940787439922788870193219263819405486897119335932076534617709759690591047504253222320092862199688468252802747040726164581303233999408629296971401899266560105623578251164066393617616945968707191668306174032972148811233
private def row18 : TailRow where
  l:=650
  h:=699
  kg:=1
  W:=v18
  M:=357152238
  C:=7524
  xs:=[36,48,56,64,68,72,76,84,88,92,96]
  mask:=84508831088238235003425652736
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v19 : ℕ := inflateDecimalWeights 22 64 7 43307645982362264782301989945189579571023469891147485032863282690047510157605243885885410218831091398824879609838791973096853036178863672508539742599000089102646345959923373359749078725683907569540405712190948469524497950617423509973914667737881699406701898886397920501544336747756408988518370728793108734754114181274813426418194646487539837666824156794863700294185314318885761031697198729132442902601715816876771735648555816288815844143616438813708982932357641693922806322404789445528285011271290097385255625611186506090365499523931574438947684171974423994768998406977241065488629521935547488504962493337450006600328830867533368906083839420235844966035441432752
private def row19 : TailRow where
  l:=200
  h:=224
  kg:=1
  W:=v19
  M:=120823465
  C:=2713
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96,98]
  mask:=401421481145300106573995118864
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v20 : ℕ := inflateDecimalWeights 23 64 7 28895088167314989339892019263549499633146803490252500382880914075285967188440190914514730557702878379724256120989656702681619949979871150662365637224296089488592509427552413113227107738741153512124833029725267139515138904051987956576749834454008861070631909878868868657148667943041674893001126883229916028607604528894414662294880337762210592624445246009871734704281443519748167695655936736444230839016364054401950809667113130165770968742626334482013169667513635910886322822621002468376640069174869484996884724502135174738736475416900244798281784181744632701058407087171121006580388759451824916243480201147805311226389282432018159587718954299336839267955686584047976643309120587101646246397953
private def row20 : TailRow where
  l:=225
  h:=249
  kg:=1
  W:=v20
  M:=140245106
  C:=3020
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96,98]
  mask:=401421481145300106573995118864
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v21 : ℕ := inflateDecimalWeights 23 64 7 31671572399894424569436529825258641456228765716396039227226032807936477162885356249489156494451249819372991439971491887508977035374568295600710005663249591928370253631796771764635853553326491852512603784381670878936714816099936056860490493503270733246945679868954897668052826671379035356690614465654957220656990565660926239079333191427925670636211893315077317690330910424174904486362578551150189394509432806988147928717160739717601472845414995517494841033141387956259443727353518703975393567506376378937366793114001437243818145848894125836929985723152861708050046756693735262065090987881085156667441675115963957091568220719473961383839907266235990976093841739058581752986351109646933931707650
private def row21 : TailRow where
  l:=250
  h:=274
  kg:=1
  W:=v21
  M:=151128707
  C:=3218
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96,98]
  mask:=401421481145300106573995118864
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v22 : ℕ := inflateDecimalWeights 24 64 7 22848058089049777734576227438447936228647850326000770462672911427070089685058581286553931610846063892131373762063020068674894785022328081798681056982456203255645965278624555880995689562797229062834239074129892318722137201593603891612942819925048575681859475945124529893264884064012245722724192976080608761852090743596630986883099267650962993905581093801464777049548961372164557477251183707634220172769812158924757088065786554908196336823917876154419335071893515902131317485549886550084199843678400414635923389820640322003930446089775818544724316486822155756144721998387339048586494302820511700805611731143054671873468029688963350327649450046498816490429182211422606038072577673290524386670228091133529166147918974869040593
private def row22 : TailRow where
  l:=275
  h:=299
  kg:=1
  W:=v22
  M:=170090598
  C:=3504
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,92,96,98]
  mask:=401111996135478761505270337808
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v23 : ℕ := inflateDecimalWeights 25 64 7 31954329086457694681394507981945112534547437011713599852339211846370224582509991923144924681644515628111143221458749348210103555768389662096674498131759472202143487357472430661576500865525818669218227356067493885526390605399245242436582533858710648444701052545218687495315980862801625194223118003722317998446993771731977602255033659656237932043011917936707621187484347657937089362111184353464986362951776739123361872713956980470781145545974566998088438137758241645131689201389287853991340259073959512067141917101121952218386019871568852342942603637241705528204129959225728767681911633891960851539302311855834355126310904630246444797193262940286890838322898218029307083429219055132369695316254555316709633670429397964011986873985619306830567478982735544
private def row23 : TailRow where
  l:=700
  h:=749
  kg:=1
  W:=v23
  M:=353019516
  C:=7719
  xs:=[48,56,64,68,76,84,88,92,96]
  mask:=84508826365871752065060962304
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v24 : ℕ := inflateDecimalWeights 26 64 7 22100032821127495544470701497183894089456030387996025924809856781520920182260829242037905577786456052944433833806936677874734056714819424392130084408563271062176978331039777534022142884584322840068276954479787443192813432916139772966099872786997900596265300780554477649302697278742062494880713294763343123890844395521614873973161067295097451010451193461296674572180651202999500111027992750156609727620016373706739789392442443307910623196965739876121189591586038911081301282308491079754040341230486505243388013531438822202002095626593195024382375822037940184815577287541002665864959066767588120396190227826293088799806486051193848649825478108258337072841886945101623143908950758750939223799033793127671462640118861891003990943560884549840878567019139868376483611133567067897237373077
private def row24 : TailRow where
  l:=750
  h:=799
  kg:=1
  W:=v24
  M:=404044693
  C:=8278
  xs:=[48,56,64,68,76,84,88,92,96]
  mask:=84508826365871752065060962304
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v25 : ℕ := inflateDecimalWeights 23 64 7 25473765245000816983946896899564218072023571599955481790681145708627794797897513825748028787175787461300231031973866777874571044567589352268410743113334972289015709933776857938765489427817801729940095074005601989453909107547908949384292970955235937672042119855567504879231658368656216230537042846125283402572790997548568211306889439636238732986229469723383380359537979754589705441850177121275789508401818662081638776153753311005733059610635042113484147071090046700233634847033673480758580705991977951256344592496736553880344518572614389126122576151480463670758894290212308809017700362776804493020453344421540632394051242059702937653564133221401551238732746119317669044446676131482432489527531
private def row25 : TailRow where
  l:=175
  h:=199
  kg:=1
  W:=v25
  M:=121075908
  C:=2508
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,84,92]
  mask:=4971108006293347623227166992
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v26 : ℕ := inflateDecimalWeights 23 64 7 21682712269908513112087768645070283078458195597278202335300805132669143360910638968513405415466553431720856933825909329873782833256630883667962183967262913003575496521598659682739677104121714037076043555841286841852376933911351684658169494202608825316140261107214826618835518111484496499213982948394108146728052623432570316184118735884362098507315627272206247124844148598035622011062551643526917205385434881850190221881506838945060086343753642958401800647547883914190900683712651080982379998444163890680924956792703854025186025945632916322858293047677919250718828191706797820969874007629906599715837215752212329241313033917691878392107456976623904547316908364995996488114083592099499390808187
private def row26 : TailRow where
  l:=150
  h:=174
  kg:=1
  W:=v26
  M:=104040444
  C:=2208
  xs:=[4,8,12,16,24,28,32,36,44,48,52,64,72,84]
  mask:=19347553931863750239916304
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v27 : ℕ := inflateDecimalWeights 22 64 7 22998234884021187777151707018796800407879397588150750758416171426460654389264978497359019747919487517459349688909975954442011801368579562101396832818371628560878604374103237841881544150797095831191797109025003692869502324227241108886446039028147434807463438244052926286899430620766705101314597217517335115102486424802567076342614428594876689116322954119375677342510057648313889837052024572237157616049465966976547678864612391283155188740103976159746113047868459982674634227385584474671838219423691208704705704062623330827449875041256941030666302357225715127349248074239310791389017217528667170932768478784465337104371925085488469816565248151870674440380821752989
private def row27 : TailRow where
  l:=100
  h:=112
  kg:=1
  W:=v27
  M:=63662361
  C:=1437
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96]
  mask:=84508831088242756199819317520
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v28 : ℕ := inflateDecimalWeights 22 64 7 25040592764224066509960869588259731305879159902637106332360524533840379680311459841000222618874509440436629206693932256510057450803745041088244029027590644814315910103143037799639596173365452103569290689136098461142385066501153549759977647355508038682197451935983652559070250692661224827710781031822297083911445950166086051622480668378316470041137452892710339639536711552041531117884026455083437121671292652422700180875745505253676930615672325352004423358910413299069325398031424266446309211746759315882654953960724650535181599653012745036416988052751115063432199620281715766493399662840263238492127277306034197363131864750342978294136229981557952726415752889630
private def row28 : TailRow where
  l:=125
  h:=137
  kg:=1
  W:=v28
  M:=78124991
  C:=1724
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96]
  mask:=84508831088242756199819317520
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v29 : ℕ := inflateDecimalWeights 22 64 7 23011567473791725819873812658365955599466183178965327394464763718889573603646579997794461821500791065413763978057095403863303639748590942882650160016071455990578105632474973351345601999419525284925008048442924558898326058632000003417926358029781499939230700026748074481611515199213205197923833918783764628258980660673684473278683279263883407595315563908994078357006059243703316711478394136303707863721645744258422259171570266477820613588644100152250941337233873814050991803298618807548152770255492198277408884815097480044081447308179773779792249777886027686347958430967449747157406430903187024367814704340469432739538658906769813296708143684134468097793491215928
private def row29 : TailRow where
  l:=113
  h:=124
  kg:=1
  W:=v29
  M:=71640948
  C:=1578
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96]
  mask:=84508831088242756199819317520
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v30 : ℕ := inflateDecimalWeights 22 64 7 28266831503786001652537593611820026547522726928659641285169298843040711721579227924015356993999944310898853700989317371858421252444768191695841525402904739681727490278749171787115135682670205672344319633569677097708346081254585654235087145845311361551015837710750248132300639561644502910643032360174896953369475781507719460230099540847814852135681937152870544790067638891515852879692671552775979574122166060245062331698794595416376210057257311819464231984256652827453052118701943336226734071844538821811530125927930951742765805153265009440087771538792281999053053452650441883782884097991221024250581609577621184591586289293783892921007396554201517213536691554813
private def row30 : TailRow where
  l:=138
  h:=149
  kg:=1
  W:=v30
  M:=86221196
  C:=1844
  xs:=[4,8,12,16,24,28,32,36,44,48,52,56,64,68,72,76,84,88,92,96]
  mask:=84508831088242756199819317520
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v31 : ℕ := inflateDecimalWeights 25 64 7 36161468529584813216937197342716570178656385304772795408991327945587787558945152651451219413375351522643450855628617732881354418910138097573031327037268183183998860974503006698961165704817355814221380893863359382844442440222074911426750045055984513757495316468931936399230857956888965875253457799594674705214686072481429214600423486802431472275893266891067124997745383929381779422188705627726678648459998148894575544231998987312362377538072934043676501024051319296921766358240199225259599294395306342184404692653485774240407924228202236184046214290930203128547098477632943468648027080656465118785915379185643716181778899865103770077371534246097953783620986986445238340402299669258216733232650441894078746749583673478116915768670542445464556401786126516
private def row31 : TailRow where
  l:=800
  h:=849
  kg:=1
  W:=v31
  M:=376786549
  C:=8524
  xs:=[68,76,88,96]
  mask:=79537723377097313755944976384
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v32 : ℕ := inflateDecimalWeights 26 64 7 23502790824338903968534778207328051802232059554473036117244965110407426554796920771580181354738146104189736095826643494461040269514120026152804337179325293022903250863274198345680796382039976363169841682116410467777620346305533655434245969309649728302757758711719941630334207730980575228324658601612247227609060711667127195027853724558936903854869037998892292067638064033797112469633551051320188248747857141555272734582785938212554316626532978064482526659257990533932056289336809688968589885069837291391213097385720648778942395062223741592656049195474296021703104406690661951000286022249048729200014029463107973873116487965744497307988967192256190044897588712736442673065232517709636659017600477013997239176913724284110140137712688332602983282457211092414420398559182284893485029890
private def row32 : TailRow where
  l:=850
  h:=899
  kg:=1
  W:=v32
  M:=432559383
  C:=9069
  xs:=[68,76,88,96]
  mask:=79537723377097313755944976384
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v33 : ℕ := inflateDecimalWeights 24 64 7 26025472809636507276693326115068471490886487682378335443209368289977184099032116033205654117614160303911331473426413391263349366295153162312850064225538530122333260496397989407203037325931450439436184528453021222692044508733535639360702368220111235633679242362440021248008671719600499701088346088889907844170688536650736274645143970973989021175676518761949513671058855921845853112271548041465937746208388783127439030331419950519838277749552805399253263029796974207551834080297254907461073415688118782201319298483718126415753524448374781380586650596823381735340165825872336988751273769417202803435819106183866438731484894334536210299018142756645222881286247157546202342865968876416636680492298167235209336568109559159648391
private def row33 : TailRow where
  l:=350
  h:=374
  kg:=1
  W:=v33
  M:=192559651
  C:=4111
  xs:=[48,56,68,76,88,92,96]
  mask:=84489483534311173924556111872
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v34 : ℕ := inflateDecimalWeights 24 64 7 26959320306504164428455279316374352229002906450159100511426070198040613469376258868050653691766972627987755392773351520238341004914456089705340426057430532791117951214819939675235905006110863742259972798458977721767291907467795893397932203685350858205006223458720031217949859853761434486470321689141895606916819500671012730939944389136882726817376085158734365023502511163888193557496170199947158047991875456589289100522850488389723068937343830647572120996472709625483115376954878128554230691040682598066161481589979709874759481487612721960455317977304312885276250495007777730772955536428709367944034699060956288977161910708714671944358371048732814505701538663399507608172402457808362893612192780142215407984821305435707828
private def row34 : TailRow where
  l:=375
  h:=399
  kg:=2
  W:=v34
  M:=198321808
  C:=39577
  xs:=[48,56,68,76,88,92,96]
  mask:=84489483534311173924556111872
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v35 : ℕ := inflateDecimalWeights 25 64 7 38297234581888894725537609509523727989693043406155552506905182799462672922323471764151391469490221909227548101219816141756860144008218688965585525828515943830763535201691879574457133547293272800745322547136524392345827441803068799969572109120419086357595416739861402716978803873700487334334288001466822173965878616307454842596315854360462215338452162183641258932760514696630466062382476330838023418952492981331136162379784699272321024864255178515230059842952659765990317491674843304324101653347395281156265037081077119635422351943064451301942940082347892766366517908533790426909558643182580137135946588979771755883010677541440228884616746571298076980980236046776565801292050460493211821279602498866705538434112806154885383268470987077374159999112129406
private def row35 : TailRow where
  l:=900
  h:=949
  kg:=1
  W:=v35
  M:=408269090
  C:=9155
  xs:=[88,96]
  mask:=79537647524085682662268731392
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v36 : ℕ := inflateDecimalWeights 26 64 7 25953211902618919602627760698982946353723837961866956652288368316438318620613328714415234625559116861146097252301710988737243110766857032384778378353555220330991209128081535936066386126253276837139240700000118638062599520542693825058458456211387178642062136775354234269326794046762198928970424525115673067395278051414434867194067814838119853497531465331917572923163860897460802882374155450096347835912347075303899496968657129406763839639036031377462593116652786637072495324175196659941750199401426021516845828300255716139537382777565973461098916119837401135921151928755433457001185434478735048676832118604432038192351161346923524185594722667704130495339581564870142651315368628194864014826256119528250464147404882420331180861910130318496865319832170930561080473804859645292839510279
private def row36 : TailRow where
  l:=950
  h:=999
  kg:=1
  W:=v36
  M:=477468907
  C:=9880
  xs:=[88,96]
  mask:=79537647524085682662268731392
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v37 : ℕ := inflateDecimalWeights 23 64 7 19100197805319623740902217565499945520999732311744699404837862216715966012844680758902829734023334724892233645315292415307693469043567882061562987761173210480591263035878524330932627425804890060380211282324068460492000160523629680814982190817000545122186105256871129278218835786865392811076773429318785323972197513785015934108959650102371764756855551407426205430600309375905647843796476138195975947420445127553502383727543027995255996814887847999504189333315351977628597882420897610458403100784824775338575486991327037279827304773922260786837530912841131298223282900423199644153740409331009644315565029306636097718866315657969453155251869447800169668680949599309261368106913669202834333791250
private def row37 : TailRow where
  l:=150
  h:=162
  kg:=1
  W:=v37
  M:=89353155
  C:=1920
  xs:=[56,68,76,88,92,96]
  mask:=84489483534310892449579401216
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v38 : ℕ := inflateDecimalWeights 23 64 7 37662513110320735861488476935984840067115463896224605791085022787730792105152305469045226613930393841949999430872956855544501342856753589334110516825413497771822413012103434631683962522674538529790634621988543411142625135258726455150789320899884305777197063686790485420303103485994234928501371216240996434841662560597020533283638223738216446903032793490575964706558674842170948040858933113977570670082214290525785773307164461070689739841179756370988852388014215112326277514075735217187325997546227536588229970934806729777903370026327935285567010307439138527663039210091771042662805217147047451496999462563053822378882846113286606234849224326288499136926598169721026306640261211245461088929132
private def row38 : TailRow where
  l:=300
  h:=324
  kg:=1
  W:=v38
  M:=161293150
  C:=3637
  xs:=[76,88,96]
  mask:=79537723081949408576592150528
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v39 : ℕ := inflateDecimalWeights 23 64 7 39101858562357927474953237139044143638876808268713424347848574945883378883078206362714417437551057697322710469923249540692982292012756199841030809157066834942053452218111996910680128317758968419451867322420884990223711720828171470396686487749696910747575745184318633604667873283608849046843637817008306496073658403916744742373626419679919885884752076056444200139577645985382357869445710065713913461170852990709717853026640000724113701957633230604675034273310224307142768071497540965790607987524527432222348311411369331296238846537449871986621476243495135486287597437559992470484254236349746440270457651898402460880532116298164661390525522867981841681791128777037256770415237138535577810215486
private def row39 : TailRow where
  l:=325
  h:=349
  kg:=1
  W:=v39
  M:=183407087
  C:=3962
  xs:=[76,88,96]
  mask:=79537723081949408576592150528
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v40 : ℕ := inflateDecimalWeights 25 64 7 23167409733850598598947533601535395678810346113022490373149966642610176389836696650641971918311907964780570955323435584504498810474197454103048388157028043692960618655844958627010377084125691845418347555367613773449869119608445053164066850743791361192046598520228036522831473966491559222106019534261053109220358373353506035781445075650876975543012264317323337153470569051260490650067260297121582858402477359327625130466995731005844331301385048417712533093734240631430292746546545918062600027867537551864325018889926819958396598527930918750600256266512138118220419387191651475658012024154582911342599796665279081018063085123620853346423509564669256066461602268239114366060908327880193477320701236364141969760154628858301191120737192405591323953103747123
private def row40 : TailRow where
  l:=550
  h:=574
  kg:=1
  W:=v40
  M:=272383903
  C:=5806
  xs:=[76,88,96]
  mask:=79537723081949408576592150528
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v41 : ℕ := inflateDecimalWeights 25 64 7 25672538217190939749934495838092609616520369619768625823664091792209542320067694879348058499891515968737053124279348812546131743873694300017132967381926521618228589928221123203598206273501833481592032191346882761372935484105518797835730606737842491177494856528508415953596482650004639833718976652985849133862234341756796913332026186005894789205006791518727675693678444840967822320288086707412681434363593715534835265443577056821946335439509042694422602115640400476922063009031959813039362424812689577848867774191731181008658144575379243816914572036555444833952325200306642159970213663853765039580616576887466495545157116119788168607467409427259457234290658199713576348449247168230137055907828973353066638531651759753219193869993778745237855206222574944
private def row41 : TailRow where
  l:=575
  h:=599
  kg:=1
  W:=v41
  M:=296292567
  C:=6096
  xs:=[76,88,96]
  mask:=79537723081949408576592150528
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v42 : ℕ := inflateDecimalWeights 22 64 7 29318147240954186799047599165936814077533222468105888011647999789541811065798079753307022214102134269192880084771545094382897269663317055751712785751419766580667590413817790810837060066526609605412126806184320782907505856572520101460629298368205531344437307686629565935422562392130880497583463181241893407994608971878036400851238599176354714108848783334429044236144496278737416974342678344296859414693049339214624879862566141238719763558172467149893501518127579471781681462917091987483056115158916031937136775085427663095018395236978893533380213325378063246490436187523349495127618482028587597066868591458051010603683587293346217397617791941451759356690419047818
private def row42 : TailRow where
  l:=163
  h:=174
  kg:=2
  W:=v42
  M:=89937571
  C:=19003
  xs:=[56,68,76,88,92,96]
  mask:=84489483534310892449579401216
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v43 : ℕ := inflateDecimalWeights 23 64 7 22004287442331414675937991072372966819750006608170192490750088958284833199731644944034373251176046199034886108627339014754928304930393019817484866863260654338946212556264567890171074065178178381349107900333595850035575297949538515069054443557858528183371206019085792279046398840856502750956849891198340928759403043932330955561541976576667299620706346891429655379409750733074491948360978957372632047051721283931795823124758642655838248578244322071962691950082472797447218865467136592651236008235135318420885999992490712801119130444381824705752715690201763792826082926541831073448349524185833867740987801806643642631860621004079113951217888647638658782882777036157417750216632475584679692230754
private def row43 : TailRow where
  l:=175
  h:=187
  kg:=1
  W:=v43
  M:=104307380
  C:=2186
  xs:=[76,88,96]
  mask:=79537723081949408576592150528
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v44 : ℕ := inflateDecimalWeights 23 64 7 21939803412959141711070668406173924258445419889294666417340819489322508420695075436587691594280974748431856009096213974645400096177111300665163370840323908424502376313695402989368275519478637991680755308861324836453716424600833267905233278517543089288977746050865363375473606494386009863348312468368604947268972286208305865709364303235864009042733059403757869021909635278298107770817243975387900950110018355678262769076076575892721298424386763638860115188847454799007907519686495193743263776407308163030851087759045318771209622239677170299381390157279993750446706495608975359483287275495814173218177811582615211985432187276635040309212927927858484659792766476735306247440690759159616503549344
private def row44 : TailRow where
  l:=188
  h:=199
  kg:=2
  W:=v44
  M:=102999104
  C:=20843
  xs:=[76,88,96]
  mask:=79537723081949408576592150528
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v45 : ℕ := inflateDecimalWeights 24 64 7 30525556077990515694017071577415137323807047117061898332457014528593576941841950703575841786625482722631866015780079513624273083248413200271884721210290170022972444166075289133914313380535626043204474986857848094920918581780511119457526650696689059640673703058859807669506431507839905711078276923405396700177215592092019043796759885875816396398398515075407857687779949917619246134972324095384852947819015318040704378866144273823437363998987476841291423823118547761923115527870535776602176303911899623200356290002106037021093766262905640690872123808743257790231020101998718515242774666157610686964011487291664170200083929220680378206032245437985434665962687158746457048722309829084779945091160308148347323573057153125784182
private def row45 : TailRow where
  l:=450
  h:=474
  kg:=1
  W:=v45
  M:=224519712
  C:=4857
  xs:=[88]
  mask:=309485009821345068724781056
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v46 : ℕ := inflateDecimalWeights 25 64 7 20052851934232060242417399030222732134437436933323590929447383383189354396267287471351631092100187602232939412138313050197834271637410766641891778033458641098953433670404731677721187474873476910427634653714320983090695520820783118624865775931969992929853796611400938910144123204068005192292278104171658330858187967372682556585230915061341408115550114138887031227499653671309962117652332357292580167618779759999923211255092596468740905955444551860222503387106658169592941110054232863093608060636988325395084759889503544218646211916505662733019749515682705609840469180611009141665877177579382073502712778009539986767864659937884910444805465165619241909845113214551062106139635751159570550998390982190009174991604139029395692032334232279212045466301331410
private def row46 : TailRow where
  l:=475
  h:=499
  kg:=2
  W:=v46
  M:=231866345
  C:=46055
  xs:=[88]
  mask:=309485009821345068724781056
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v47 : ℕ := inflateDecimalWeights 24 64 7 19783313655677420799882708095500798564940810531470813943782348633988859461397367001774794182794220907717215805309282589656184834231618318333078521032725964857510019187491468497584222411415070901281650635408077540464274484128194880704967994584436030475285711286161570027541303745560209580702025600988912381460024491060225310746025486614651778263437960009244407860837359981405439271922469409050833226529371614493003728693288118350101581063568409218042771537696603448874530134522282385005130617517203143013768564818895087527193379126836958437235743947416341634879991269963880200993131732002176040495339164872990289788214922030464464781326054173145802018003752260737378373283279284626943209424449993057306718762881326391626968
private def row47 : TailRow where
  l:=275
  h:=287
  kg:=1
  W:=v47
  M:=145683588
  C:=3090
  xs:=[88]
  mask:=309485009821345068724781056
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def v48 : ℕ := inflateDecimalWeights 24 64 7 20247418554303592979588120715953978039765792508287739341186140673773445788712105564710015906106670888963619601451098962828282521118451223904756400086611857101049120681196026757589136510060834254761099551876892525682824465119007236052111790710266056086955772139560800212636423087749344334980863871836063779497574610122234873014910283097292747559200903005795721393074695423539421357174713138125056155821806922445363749387381658120616203470482069018574380032938329234135698273639909533715663792374518967701242214829652332045314958519616305234971097188054298230717085213545369523347752697002977323822185969157488603483007127895827367656079243108623507084372523546362693802699410642503991315211236906587387479162303095631897140
private def row48 : TailRow where
  l:=288
  h:=299
  kg:=1
  W:=v48
  M:=148833310
  C:=3082
  xs:=[88]
  mask:=309485009821345068724781056
  mEq:=by decide +kernel
  kgSmall:=by decide
  wEq:=by rw [groupHigh_eq_fast]; decide +kernel
  massEq:=by rw [groupMass_eq_fast]; decide +kernel
  cEq:=by decide +kernel
  accepts:=by decide +kernel
private def rows : List TailRow := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48]
private theorem cover0 : window 100 112 rows = 2^100-1 := by decide +kernel
private theorem cover1 : window 113 124 rows = 2^100-1 := by decide +kernel
private theorem cover2 : window 125 137 rows = 2^100-1 := by decide +kernel
private theorem cover3 : window 138 149 rows = 2^100-1 := by decide +kernel
private theorem cover4 : window 150 162 rows = 2^100-1 := by decide +kernel
private theorem cover5 : window 163 174 rows = 2^100-1 := by decide +kernel
private theorem cover6 : window 175 187 rows = 2^100-1 := by decide +kernel
private theorem cover7 : window 188 199 rows = 2^100-1 := by decide +kernel
private theorem cover8 : window 200 224 rows = 2^100-1 := by decide +kernel
private theorem cover9 : window 225 249 rows = 2^100-1 := by decide +kernel
private theorem cover10 : window 250 274 rows = 2^100-1 := by decide +kernel
private theorem cover11 : window 275 287 rows = 2^100-1 := by decide +kernel
private theorem cover12 : window 288 299 rows = 2^100-1 := by decide +kernel
private theorem cover13 : window 300 324 rows = 2^100-1 := by decide +kernel
private theorem cover14 : window 325 349 rows = 2^100-1 := by decide +kernel
private theorem cover15 : window 350 374 rows = 2^100-1 := by decide +kernel
private theorem cover16 : window 375 399 rows = 2^100-1 := by decide +kernel
private theorem cover17 : window 400 449 rows = 2^100-1 := by decide +kernel
private theorem cover18 : window 450 474 rows = 2^100-1 := by decide +kernel
private theorem cover19 : window 475 499 rows = 2^100-1 := by decide +kernel
private theorem cover20 : window 500 549 rows = 2^100-1 := by decide +kernel
private theorem cover21 : window 550 574 rows = 2^100-1 := by decide +kernel
private theorem cover22 : window 575 599 rows = 2^100-1 := by decide +kernel
private theorem cover23 : window 600 649 rows = 2^100-1 := by decide +kernel
private theorem cover24 : window 650 699 rows = 2^100-1 := by decide +kernel
private theorem cover25 : window 700 749 rows = 2^100-1 := by decide +kernel
private theorem cover26 : window 750 799 rows = 2^100-1 := by decide +kernel
private theorem cover27 : window 800 849 rows = 2^100-1 := by decide +kernel
private theorem cover28 : window 850 899 rows = 2^100-1 := by decide +kernel
private theorem cover29 : window 900 949 rows = 2^100-1 := by decide +kernel
private theorem cover30 : window 950 999 rows = 2^100-1 := by decide +kernel
private theorem gridCover (p : ℕ) (lo : 100≤p) (hi : p<1000) : ∃ a b, a≤p ∧ p≤b ∧ window a b rows=2^100-1 := by
  by_cases h15 : p < 350
  ·
    by_cases h7 : p < 188
    ·
      by_cases h3 : p < 138
      ·
        by_cases h1 : p < 113
        ·
          exact ⟨100,112,by omega,by omega,cover0⟩
        ·
          by_cases h2 : p < 125
          ·
            exact ⟨113,124,by omega,by omega,cover1⟩
          ·
            exact ⟨125,137,by omega,by omega,cover2⟩
      ·
        by_cases h5 : p < 163
        ·
          by_cases h4 : p < 150
          ·
            exact ⟨138,149,by omega,by omega,cover3⟩
          ·
            exact ⟨150,162,by omega,by omega,cover4⟩
        ·
          by_cases h6 : p < 175
          ·
            exact ⟨163,174,by omega,by omega,cover5⟩
          ·
            exact ⟨175,187,by omega,by omega,cover6⟩
    ·
      by_cases h11 : p < 275
      ·
        by_cases h9 : p < 225
        ·
          by_cases h8 : p < 200
          ·
            exact ⟨188,199,by omega,by omega,cover7⟩
          ·
            exact ⟨200,224,by omega,by omega,cover8⟩
        ·
          by_cases h10 : p < 250
          ·
            exact ⟨225,249,by omega,by omega,cover9⟩
          ·
            exact ⟨250,274,by omega,by omega,cover10⟩
      ·
        by_cases h13 : p < 300
        ·
          by_cases h12 : p < 288
          ·
            exact ⟨275,287,by omega,by omega,cover11⟩
          ·
            exact ⟨288,299,by omega,by omega,cover12⟩
        ·
          by_cases h14 : p < 325
          ·
            exact ⟨300,324,by omega,by omega,cover13⟩
          ·
            exact ⟨325,349,by omega,by omega,cover14⟩
  ·
    by_cases h23 : p < 600
    ·
      by_cases h19 : p < 475
      ·
        by_cases h17 : p < 400
        ·
          by_cases h16 : p < 375
          ·
            exact ⟨350,374,by omega,by omega,cover15⟩
          ·
            exact ⟨375,399,by omega,by omega,cover16⟩
        ·
          by_cases h18 : p < 450
          ·
            exact ⟨400,449,by omega,by omega,cover17⟩
          ·
            exact ⟨450,474,by omega,by omega,cover18⟩
      ·
        by_cases h21 : p < 550
        ·
          by_cases h20 : p < 500
          ·
            exact ⟨475,499,by omega,by omega,cover19⟩
          ·
            exact ⟨500,549,by omega,by omega,cover20⟩
        ·
          by_cases h22 : p < 575
          ·
            exact ⟨550,574,by omega,by omega,cover21⟩
          ·
            exact ⟨575,599,by omega,by omega,cover22⟩
    ·
      by_cases h27 : p < 800
      ·
        by_cases h25 : p < 700
        ·
          by_cases h24 : p < 650
          ·
            exact ⟨600,649,by omega,by omega,cover23⟩
          ·
            exact ⟨650,699,by omega,by omega,cover24⟩
        ·
          by_cases h26 : p < 750
          ·
            exact ⟨700,749,by omega,by omega,cover25⟩
          ·
            exact ⟨750,799,by omega,by omega,cover26⟩
      ·
        by_cases h29 : p < 900
        ·
          by_cases h28 : p < 850
          ·
            exact ⟨800,849,by omega,by omega,cover27⟩
          ·
            exact ⟨850,899,by omega,by omega,cover28⟩
        ·
          by_cases h30 : p < 950
          ·
            exact ⟨900,949,by omega,by omega,cover29⟩
          ·
            exact ⟨950,999,by omega,by omega,cover30⟩

theorem tail_all {n : ℕ} (hn : 10^16≤n) : (∑ d∈n.divisors, digitProd (n/d)) < n := by
  let K := Nat.log 10 n+1
  have hlog : 16≤Nat.log 10 n := by
    have z := Nat.log_mono_right (b:=10) hn
    change 16 ≤ Nat.log 10 n at z
    exact z
  have hk : 17≤K := by dsimp [K];omega
  have nz : n≠0 := by omega
  have low : 10^(K-1)≤n := by simpa [K] using (Nat.pow_log_le_self 10 nz)
  have up : n<10^K := Nat.lt_pow_succ_log_self (by decide : (1:ℕ)<10) n
  let t := (K-17)/4
  have tl : 17+4*t≤K := by dsimp [t]; omega
  have tu : K≤20+4*t := by dsimp [t]; omega
  let p := n/10^(K-3)
  let x := n%100
  have hp : 100≤p ∧ p<1000 := threeDigitHeadRange (by omega) low up
  have xlt : x<100 := Nat.mod_lt _ (by decide)
  obtain ⟨a,b,al,bh,cv⟩:=gridCover p hp.1 hp.2
  have bx:(window a b rows).testBit x=true := by
    rw [cv,Nat.testBit_two_pow_sub_one]; exact decide_eq_true xlt
  obtain ⟨r,hr,la,bb,mx⟩:=tail_covered bx
  have g:=List.all_eq_true.mp r.accepts x mx
  exact row_all_widths tl tu r.kgSmall low rfl (la.trans al) (bh.trans bb) rfl r.wEq r.massEq r.cEq g
end RecordDigitBoundGrouped.FullTail

theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1.H4 := by
  intro n lower
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBoundGrouped.FullTail.tail_all lower
