import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals



namespace RecordDigitBound
def digitProd (n : ℕ) := (Nat.digits 10 n).prod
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

def recordIntervalCap (L U d : ℕ) : ℕ :=
  let l := (L+d-1)/d
  let h := U/d
  if l≤h then digitRangeBound l h else 0

def recordIntervalScore (L U D : ℕ) : ℕ :=
  (∑ d ∈ Ico 1 D, recordIntervalCap L U d) +
  (∑ q ∈ Icc 1 (U/D), digitProd q)

theorem recordIntervalScore_spec {L U D n : ℕ}
    (hn : 0<n) (hD : 0<D) (hL : L≤n) (hU : n≤U) :
    (∑ d ∈ n.divisors, digitProd (n/d)) ≤ recordIntervalScore L U D := by
  apply smallLargeGrid hn.ne' hD (Nat.div_le_div_right hU)
    (recordIntervalCap L U) digitProd
  · intro d hd _
    have pd := Nat.pos_of_dvd_of_pos hd hn
    have hhi : n/d≤U/d := Nat.div_le_div_right hU
    have hlo : (L+d-1)/d≤n/d := by
      have hlt : (L+d-1)/d<n/d+1 := (Nat.div_lt_iff_lt_mul pd).2 (by
        rw [Nat.add_mul,one_mul,Nat.div_mul_cancel hd]
        omega)
      omega
    unfold recordIntervalCap
    rw [if_pos (hlo.trans hhi)]
    exact digitRangeBound_spec hlo hhi
  · exact fun _ _ _ => le_rfl

theorem k5_anchor_ge :
    72038 ≤ ∑ d ∈ (99996:ℕ).divisors, digitProd (99996/d) := by
  let S : Finset ℕ :=
    {1,2,3,4,6,12,13,26,39,52,78,156,641,1282,1923,2564,3846,7692,8333,16666,24999,33332,49998,99996}
  have h : S ⊆ (99996:ℕ).divisors := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      subst d <;> exact Nat.mem_divisors.mpr ⟨by decide,by decide⟩
  exact (show 72038 ≤ ∑ d ∈ S, digitProd (99996/d) by decide +kernel).trans
    (Finset.sum_le_sum_of_subset h)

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
open Finset LTS_A093811Padded

def scoreRangeNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scoreRangeNat f n + f n

theorem scoreRangeNat_eq (f:ℕ→ℕ) (n:ℕ) : scoreRangeNat f n = ∑ i∈range n,f i := by
  induction n with
  | zero => simp [scoreRangeNat]
  | succ n ih => rw [scoreRangeNat,Finset.sum_range_succ,ih]

def scoreIcoNat (a b:ℕ) (f:ℕ→ℕ) : ℕ := scoreRangeNat (fun i=>f (a+i)) (b-a)

theorem scoreIcoNat_eq (f:ℕ→ℕ) (a b:ℕ) : scoreIcoNat a b f=∑ i∈Ico a b,f i := by
  rw [scoreIcoNat,scoreRangeNat_eq,Finset.sum_Ico_eq_sum_range]

def recordIntervalScoreFast (L U D:ℕ) : ℕ :=
  scoreIcoNat 1 D (recordIntervalCap L U) + digitSumBelow (U/D)

theorem recordIntervalScore_eq_fast {L U D:ℕ} :
    recordIntervalScore L U D=recordIntervalScoreFast L U D := by
  unfold recordIntervalScore recordIntervalScoreFast
  rw [scoreIcoNat_eq]
  congr 1
  simpa only [digitProd,dp] using digitSumBelow_eq (U/D)

theorem recordIntervalScoreFast_spec {L U D n : ℕ}
    (hn : 0<n) (hD : 0<D) (hL : L≤n) (hU : n≤U) :
    (∑ d ∈ n.divisors, digitProd (n/d)) ≤ recordIntervalScoreFast L U D := by
  rw [←recordIntervalScore_eq_fast]
  exact recordIntervalScore_spec hn hD hL hU

end RecordDigitBound



namespace RecordDigitBound
open Finset
def fastBelowChain (H L : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (L=H)
  | (U,D)::xs => decide (L ≤ U ∧ 0 < D ∧ recordIntervalScoreFast L U D < L) && fastBelowChain H (U+1) xs

theorem fastBelowChain_sound {H L n : ℕ} {xs : List (ℕ × ℕ)} (h : fastBelowChain H L xs = true)
    (hn : 0<n) (lo : L≤n) (hi : n<H) : (∑ d∈n.divisors,digitProd (n/d)) < n := by
  induction xs generalizing L with
  | nil => simp only [fastBelowChain,decide_eq_true_eq] at h; omega
  | cons a xs ih =>
    obtain ⟨U,D⟩ := a
    simp only [fastBelowChain,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hu : n ≤ U
    · exact ((recordIntervalScoreFast_spec hn h.1.2.1 lo hu).trans_lt h.1.2.2).trans_le lo
    · exact ih h.2 (by omega)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb0 : fastBelowChain 1365 1000 [(1031,29),(1055,37),(1073,47),(1088,47),(1103,37),(1115,37),(1127,37),(1139,37),(1153,63),(1160,47),(1172,47),(1178,47),(1187,29),(1191,37),(1196,47),(1209,47),(1251,37),(1275,37),(1294,37),(1310,47),(1325,37),(1339,63),(1351,47),(1364,47)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb1 : fastBelowChain 1644 1365 [(1374,63),(1379,47),(1391,63),(1395,63),(1403,37),(1424,37),(1439,47),(1456,37),(1471,63),(1481,63),(1489,63),(1495,37),(1503,63),(1519,47),(1539,37),(1555,63),(1565,47),(1575,47),(1583,47),(1589,79),(1595,47),(1597,47),(1607,79),(1643,37)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb2 : fastBelowChain 1896 1644 [(1659,47),(1673,47),(1682,63),(1697,63),(1709,97),(1725,63),(1737,63),(1747,47),(1757,63),(1763,37),(1769,79),(1777,63),(1781,63),(1787,63),(1790,63),(1793,37),(1795,79),(1797,63),(1805,63),(1838,47),(1861,63),(1874,63),(1884,79),(1895,79)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb3 : fastBelowChain 2298 1896 [(1904,63),(1923,63),(1937,63),(1945,79),(1953,63),(1959,47),(1971,79),(1975,47),(1979,97),(1987,63),(1991,97),(1994,47),(1995,47),(1997,47),(2000,63),(2043,47),(2071,63),(2105,47),(2159,47),(2199,47),(2231,47),(2255,63),(2276,47),(2297,79)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb4 : fastBelowChain 2697 2298 [(2313,97),(2336,79),(2351,63),(2365,79),(2375,63),(2384,79),(2391,63),(2396,97),(2417,63),(2458,47),(2488,79),(2504,79),(2543,63),(2567,63),(2582,79),(2594,63),(2609,97),(2635,63),(2651,63),(2664,79),(2672,63),(2684,63),(2690,79),(2696,63)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb5 : fastBelowChain 2992 2697 [(2703,79),(2735,63),(2753,79),(2768,79),(2777,63),(2785,79),(2791,127),(2797,97),(2812,79),(2843,63),(2857,63),(2874,79),(2888,63),(2898,79),(2909,79),(2928,79),(2942,127),(2957,127),(2963,63),(2969,63),(2977,97),(2984,127),(2988,127),(2991,79)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb6 : fastBelowChain 3588 2992 [(2994,63),(2996,47),(3001,79),(3075,63),(3128,63),(3161,79),(3185,63),(3203,97),(3258,63),(3297,63),(3331,79),(3357,97),(3383,79),(3399,97),(3431,63),(3457,63),(3475,97),(3485,97),(3497,97),(3518,79),(3547,79),(3563,79),(3575,79),(3587,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb7 : fastBelowChain 3960 3588 [(3590,79),(3597,97),(3629,79),(3673,79),(3698,79),(3719,97),(3743,63),(3759,79),(3775,79),(3786,97),(3794,79),(3799,97),(3834,79),(3856,79),(3869,79),(3877,97),(3886,79),(3891,97),(3896,97),(3903,79),(3926,79),(3943,79),(3951,127),(3959,79)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb8 : fastBelowChain 4653 3960 [(3971,127),(3977,97),(3981,127),(3987,127),(3989,63),(3994,127),(3995,63),(3998,191),(4014,127),(4121,63),(4164,79),(4204,97),(4288,63),(4339,79),(4373,63),(4403,127),(4447,63),(4474,97),(4493,97),(4517,127),(4557,63),(4591,97),(4612,127),(4652,97)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb9 : fastBelowChain 5004 4653 [(4673,97),(4688,97),(4703,127),(4731,79),(4751,127),(4759,79),(4772,97),(4783,127),(4787,63),(4791,191),(4796,97),(4809,127),(4849,79),(4875,97),(4887,79),(4895,127),(4905,127),(4941,97),(4961,127),(4976,97),(4983,127),(4989,79),(4996,127),(5003,97)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb10 : fastBelowChain 5699 5004 [(5088,79),(5147,79),(5183,97),(5219,97),(5267,79),(5299,97),(5334,97),(5361,97),(5375,79),(5383,127),(5395,97),(5423,97),(5467,79),(5493,97),(5517,97),(5547,79),(5567,79),(5578,127),(5589,127),(5597,97),(5617,127),(5663,97),(5686,127),(5698,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb11 : fastBelowChain 5996 5699 [(5723,127),(5755,97),(5777,127),(5788,127),(5795,79),(5799,191),(5845,97),(5864,127),(5874,127),(5887,97),(5895,127),(5903,191),(5926,127),(5939,127),(5954,127),(5963,127),(5969,97),(5975,79),(5978,191),(5983,79),(5987,97),(5989,191),(5993,79),(5995,97)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb12 : fastBelowChain 6885 5996 [(5998,191),(6013,127),(6161,79),(6231,79),(6285,97),(6327,127),(6383,97),(6423,127),(6478,79),(6531,97),(6572,127),(6598,127),(6635,97),(6677,97),(6697,97),(6714,127),(6755,97),(6775,127),(6784,127),(6795,191),(6803,79),(6847,97),(6868,97),(6884,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb13 : fastBelowChain 7569 6885 [(6894,191),(6901,127),(6936,97),(6956,127),(6968,97),(6977,191),(6983,97),(6988,127),(6992,127),(6997,191),(7006,255),(7115,79),(7157,97),(7183,127),(7214,191),(7315,79),(7370,97),(7394,97),(7424,127),(7467,97),(7487,127),(7504,127),(7547,97),(7568,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb14 : fastBelowChain 7956 7569 [(7587,127),(7598,127),(7640,127),(7666,127),(7685,127),(7698,127),(7715,127),(7738,97),(7754,127),(7768,127),(7775,97),(7783,191),(7789,191),(7795,127),(7799,191),(7846,97),(7874,127),(7883,127),(7889,127),(7896,127),(7903,127),(7927,127),(7946,127),(7955,97)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb15 : fastBelowChain 8699 7956 [(7959,97),(7967,97),(7973,191),(7977,127),(7979,97),(7985,97),(7989,97),(7993,127),(7996,127),(7998,191),(8007,127),(8146,97),(8277,79),(8339,97),(8374,127),(8412,191),(8478,97),(8524,127),(8567,97),(8598,127),(8629,191),(8667,127),(8688,191),(8698,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb16 : fastBelowChain 9169 8699 [(8729,191),(8762,127),(8777,97),(8787,191),(8797,191),(8807,191),(8847,97),(8873,127),(8882,191),(8891,127),(8898,191),(8906,191),(8936,127),(8949,191),(8963,191),(8969,127),(8976,127),(8981,127),(8987,127),(8989,127),(8995,191),(8998,191),(9021,127),(9168,97)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb17 : fastBelowChain 9869 9169 [(9247,97),(9323,127),(9375,127),(9404,127),(9457,127),(9486,127),(9511,191),(9554,127),(9575,191),(9587,255),(9595,191),(9617,191),(9674,127),(9698,127),(9719,191),(9749,127),(9767,127),(9777,191),(9784,127),(9791,127),(9797,127),(9803,255),(9853,127),(9868,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb18 : fastBelowChain 11026 9869 [(9881,191),(9889,127),(9897,127),(9911,191),(9944,127),(9956,127),(9967,127),(9974,127),(9978,191),(9985,191),(9989,127),(9995,191),(9996,191),(9998,191),(9999,97),(10235,79),(10397,79),(10543,79),(10691,79),(10755,127),(10790,127),(10874,127),(10976,127),(11025,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb19 : fastBelowChain 12640 11026 [(11117,127),(11177,127),(11219,127),(11336,127),(11384,127),(11423,191),(11513,127),(11567,127),(11606,127),(11678,127),(11711,127),(11775,191),(11814,191),(11867,127),(11903,191),(11933,127),(11951,127),(11969,191),(11983,127),(11995,191),(12024,191),(12394,127),(12537,127),(12639,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb20 : fastBelowChain 14310 12640 [(12788,127),(12881,127),(12959,127),(13033,127),(13159,127),(13215,191),(13337,127),(13406,127),(13477,127),(13528,191),(13582,127),(13625,191),(13715,127),(13766,127),(13795,191),(13823,127),(13887,127),(13919,191),(13955,191),(13975,191),(13987,191),(14003,191),(14223,127),(14309,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb21 : fastBelowChain 15798 14310 [(14366,127),(14401,191),(14559,127),(14654,127),(14696,127),(14739,127),(14789,127),(14840,191),(14898,127),(14934,191),(14959,191),(14979,191),(14995,191),(15035,257),(15161,127),(15251,127),(15362,127),(15443,127),(15524,127),(15574,127),(15605,191),(15717,127),(15775,127),(15797,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb22 : fastBelowChain 17496 15798 [(15823,191),(15875,127),(15902,127),(15937,127),(15959,127),(15983,257),(15995,191),(16010,257),(16269,127),(16487,127),(16588,127),(16677,127),(16727,127),(16775,191),(16814,257),(16916,127),(16976,127),(17003,191),(17135,127),(17254,127),(17337,127),(17375,191),(17398,127),(17495,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb23 : fastBelowChain 18689 17496 [(17555,127),(17588,257),(17615,257),(17679,127),(17717,191),(17765,127),(17788,127),(17805,191),(17859,127),(17886,191),(17903,257),(17933,257),(17948,191),(17959,127),(17972,191),(17979,127),(17987,127),(17993,319),(17996,191),(18015,319),(18332,127),(18473,127),(18597,127),(18688,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb24 : fastBelowChain 19877 18689 [(18752,191),(18790,127),(18817,191),(18878,127),(18914,127),(18974,127),(19007,257),(19155,127),(19204,191),(19346,127),(19397,127),(19433,127),(19477,127),(19515,257),(19563,191),(19591,127),(19617,257),(19692,191),(19733,257),(19757,127),(19777,127),(19793,319),(19807,319),(19876,127)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb25 : fastBelowChain 22977 19877 [(19899,191),(19934,127),(19951,191),(19967,191),(19977,127),(19986,319),(19991,127),(19995,257),(20003,257),(20354,127),(20585,127),(20731,127),(20915,127),(21026,191),(21511,127),(21698,127),(21975,127),(22099,191),(22315,127),(22436,191),(22607,127),(22757,191),(22839,191),(22976,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb26 : fastBelowChain 25636 22977 [(23050,191),(23164,191),(23276,191),(23375,191),(23435,191),(23555,127),(23636,191),(23703,191),(23789,191),(23849,191),(23894,191),(23919,191),(23951,191),(23975,191),(23989,191),(24002,319),(24458,127),(24659,191),(24803,191),(24917,191),(25003,191),(25249,127),(25488,191),(25635,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb27 : fastBelowChain 27722 25636 [(25751,191),(25805,191),(25898,191),(25973,191),(26009,191),(26231,191),(26366,191),(26425,191),(26567,191),(26639,191),(26701,191),(26788,191),(26836,257),(26888,191),(26927,319),(26963,191),(26987,257),(26998,191),(27114,191),(27278,191),(27439,191),(27539,191),(27603,191),(27721,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb28 : fastBelowChain 29578 27722 [(27797,191),(27835,191),(27879,191),(27903,191),(27955,191),(27978,191),(27994,191),(28024,383),(28339,191),(28475,191),(28568,191),(28675,191),(28727,191),(28777,191),(28808,319),(28910,191),(28979,191),(29013,257),(29218,191),(29343,191),(29388,191),(29431,191),(29511,191),(29577,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb29 : fastBelowChain 32016 29578 [(29623,383),(29679,191),(29711,191),(29784,191),(29815,257),(29867,191),(29884,191),(29899,191),(29937,191),(29957,191),(29974,257),(29984,191),(29988,191),(29993,191),(29996,191),(30014,191),(30557,191),(30911,127),(31195,191),(31483,191),(31647,191),(31831,191),(31937,191),(32015,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb30 : fastBelowChain 35640 32016 [(32427,191),(32797,191),(32966,191),(33111,191),(33383,191),(33498,191),(33598,191),(33806,191),(33923,191),(33988,257),(34043,257),(34278,191),(34475,191),(34613,191),(34712,191),(34779,191),(34829,257),(34919,191),(34978,257),(35015,257),(35207,191),(35435,191),(35577,191),(35639,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb31 : fastBelowChain 38016 35640 [(35737,191),(35797,191),(35835,257),(35888,257),(35918,257),(35957,191),(35983,319),(35993,191),(36033,257),(36538,191),(36789,191),(36894,191),(36997,257),(37117,257),(37378,191),(37495,257),(37594,257),(37682,257),(37757,257),(37798,191),(37898,191),(37949,257),(37988,191),(38015,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb32 : fastBelowChain 39869 38016 [(38315,191),(38411,257),(38555,191),(38663,257),(38735,257),(38795,257),(38834,257),(38888,257),(38919,257),(38963,257),(38987,257),(39003,383),(39191,191),(39303,257),(39401,257),(39478,191),(39527,257),(39581,257),(39605,257),(39704,257),(39768,191),(39797,257),(39823,257),(39868,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb33 : fastBelowChain 44574 39869 [(39887,257),(39899,257),(39942,257),(39959,191),(39977,257),(39983,191),(39989,257),(39995,191),(40004,383),(40688,191),(41193,191),(41458,191),(41788,191),(41985,191),(42194,191),(42734,191),(43013,191),(43380,191),(43661,191),(43878,191),(43976,257),(44050,257),(44383,191),(44573,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb34 : fastBelowChain 47802 44574 [(44729,257),(44819,319),(44928,257),(44991,257),(45112,257),(45498,191),(45698,191),(45888,191),(45998,257),(46139,257),(46398,191),(46612,191),(46728,257),(46796,257),(46898,191),(46991,257),(47081,257),(47288,191),(47396,257),(47494,257),(47588,257),(47676,319),(47744,257),(47801,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb35 : fastBelowChain 49976 47802 [(47868,191),(47898,191),(47927,319),(47958,257),(47978,191),(47990,319),(48005,511),(48398,191),(48598,191),(48757,257),(48831,319),(48894,319),(48938,319),(48983,257),(49009,319),(49344,191),(49468,257),(49571,319),(49698,257),(49774,257),(49814,319),(49893,319),(49928,319),(49975,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb36 : fastBelowChain 54912 49976 [(49994,319),(50007,319),(50575,191),(50993,257),(51356,257),(51698,257),(51929,257),(52093,257),(52479,257),(52757,257),(52898,257),(53102,257),(53351,257),(53520,257),(53633,257),(53745,257),(53817,257),(53891,257),(53945,257),(53990,319),(54053,257),(54515,257),(54755,257),(54911,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb37 : fastBelowChain 57984 54912 [(55005,257),(55271,257),(55489,257),(55642,257),(55749,319),(55798,257),(55889,257),(55943,257),(55978,257),(55998,257),(56259,257),(56588,257),(56739,257),(56864,257),(56935,257),(56993,257),(57070,257),(57397,257),(57539,257),(57615,319),(57777,257),(57854,319),(57932,383),(57983,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb38 : fastBelowChain 59904 57984 [(58013,257),(58376,257),(58511,257),(58670,257),(58737,257),(58787,257),(58822,383),(58911,319),(58979,257),(59006,383),(59191,257),(59300,257),(59387,319),(59448,383),(59540,319),(59603,319),(59687,319),(59723,319),(59769,257),(59791,383),(59813,383),(59871,319),(59891,257),(59903,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb39 : fastBelowChain 66005 59904 [(59945,383),(59966,383),(59975,257),(59979,257),(59987,257),(59991,511),(59996,257),(60011,767),(61100,191),(61688,257),(62193,257),(62531,257),(62871,257),(63031,257),(63594,257),(63824,257),(64000,257),(64597,257),(64898,257),(65197,257),(65607,257),(65792,257),(65927,319),(66004,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb40 : fastBelowChain 69589 66005 [(66498,257),(66755,257),(66898,257),(66998,319),(67109,383),(67378,257),(67577,319),(67711,319),(67798,257),(67876,257),(67931,319),(67987,319),(68024,511),(68391,257),(68591,257),(68707,319),(68804,319),(68898,257),(68959,383),(68998,319),(69089,383),(69343,257),(69495,257),(69588,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb41 : fastBelowChain 72038 69589 [(69677,319),(69755,383),(69798,257),(69853,319),(69893,319),(69915,319),(69959,319),(69978,257),(69989,383),(69997,257),(70032,383),(70641,257),(71175,257),(71459,257),(71676,319),(71823,319),(71951,383),(71998,319),(72037,257)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem compactUpper {n : ℕ} (lo : 1000 ≤ n) (hi : n < 72038) : (∑ d∈n.divisors, digitProd (n/d)) < n := by
  have hn : 0 < n := by omega
  by_cases b21 : n < 14310
  ·
    by_cases b10 : n < 5004
    ·
      by_cases b5 : n < 2697
      ·
        by_cases b2 : n < 1644
        ·
          by_cases b1 : n < 1365
          ·
            exact fastBelowChain_sound fb0 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb1 hn (by omega) (by omega)
        ·
          by_cases b3 : n < 1896
          ·
            exact fastBelowChain_sound fb2 hn (by omega) (by omega)
          ·
            by_cases b4 : n < 2298
            ·
              exact fastBelowChain_sound fb3 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb4 hn (by omega) (by omega)
      ·
        by_cases b7 : n < 3588
        ·
          by_cases b6 : n < 2992
          ·
            exact fastBelowChain_sound fb5 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb6 hn (by omega) (by omega)
        ·
          by_cases b8 : n < 3960
          ·
            exact fastBelowChain_sound fb7 hn (by omega) (by omega)
          ·
            by_cases b9 : n < 4653
            ·
              exact fastBelowChain_sound fb8 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb9 hn (by omega) (by omega)
    ·
      by_cases b15 : n < 7956
      ·
        by_cases b12 : n < 5996
        ·
          by_cases b11 : n < 5699
          ·
            exact fastBelowChain_sound fb10 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb11 hn (by omega) (by omega)
        ·
          by_cases b13 : n < 6885
          ·
            exact fastBelowChain_sound fb12 hn (by omega) (by omega)
          ·
            by_cases b14 : n < 7569
            ·
              exact fastBelowChain_sound fb13 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb14 hn (by omega) (by omega)
      ·
        by_cases b18 : n < 9869
        ·
          by_cases b16 : n < 8699
          ·
            exact fastBelowChain_sound fb15 hn (by omega) (by omega)
          ·
            by_cases b17 : n < 9169
            ·
              exact fastBelowChain_sound fb16 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb17 hn (by omega) (by omega)
        ·
          by_cases b19 : n < 11026
          ·
            exact fastBelowChain_sound fb18 hn (by omega) (by omega)
          ·
            by_cases b20 : n < 12640
            ·
              exact fastBelowChain_sound fb19 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb20 hn (by omega) (by omega)
  ·
    by_cases b31 : n < 35640
    ·
      by_cases b26 : n < 22977
      ·
        by_cases b23 : n < 17496
        ·
          by_cases b22 : n < 15798
          ·
            exact fastBelowChain_sound fb21 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb22 hn (by omega) (by omega)
        ·
          by_cases b24 : n < 18689
          ·
            exact fastBelowChain_sound fb23 hn (by omega) (by omega)
          ·
            by_cases b25 : n < 19877
            ·
              exact fastBelowChain_sound fb24 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb25 hn (by omega) (by omega)
      ·
        by_cases b28 : n < 27722
        ·
          by_cases b27 : n < 25636
          ·
            exact fastBelowChain_sound fb26 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb27 hn (by omega) (by omega)
        ·
          by_cases b29 : n < 29578
          ·
            exact fastBelowChain_sound fb28 hn (by omega) (by omega)
          ·
            by_cases b30 : n < 32016
            ·
              exact fastBelowChain_sound fb29 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb30 hn (by omega) (by omega)
    ·
      by_cases b36 : n < 49976
      ·
        by_cases b33 : n < 39869
        ·
          by_cases b32 : n < 38016
          ·
            exact fastBelowChain_sound fb31 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb32 hn (by omega) (by omega)
        ·
          by_cases b34 : n < 44574
          ·
            exact fastBelowChain_sound fb33 hn (by omega) (by omega)
          ·
            by_cases b35 : n < 47802
            ·
              exact fastBelowChain_sound fb34 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb35 hn (by omega) (by omega)
      ·
        by_cases b39 : n < 59904
        ·
          by_cases b37 : n < 54912
          ·
            exact fastBelowChain_sound fb36 hn (by omega) (by omega)
          ·
            by_cases b38 : n < 57984
            ·
              exact fastBelowChain_sound fb37 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb38 hn (by omega) (by omega)
        ·
          by_cases b40 : n < 66005
          ·
            exact fastBelowChain_sound fb39 hn (by omega) (by omega)
          ·
            by_cases b41 : n < 69589
            ·
              exact fastBelowChain_sound fb40 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb41 hn (by omega) (by omega)
end RecordDigitBound
open OMA.S_oeis_a093811

set_option maxHeartbeats 0 in
private theorem lowDigit_799 : ∀ i : Fin 20, digitProductSum (799+i.val) < 799+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_819 : ∀ i : Fin 20, digitProductSum (819+i.val) < 819+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_839 : ∀ i : Fin 20, digitProductSum (839+i.val) < 839+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_859 : ∀ i : Fin 20, digitProductSum (859+i.val) < 859+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_879 : ∀ i : Fin 20, digitProductSum (879+i.val) < 879+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_899 : ∀ i : Fin 20, digitProductSum (899+i.val) < 899+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_919 : ∀ i : Fin 20, digitProductSum (919+i.val) < 919+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_939 : ∀ i : Fin 20, digitProductSum (939+i.val) < 939+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_959 : ∀ i : Fin 20, digitProductSum (959+i.val) < 959+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_979 : ∀ i : Fin 20, digitProductSum (979+i.val) < 979+i.val := by decide +kernel

set_option maxHeartbeats 0 in
private theorem lowDigit_999 : ∀ i : Fin 1, digitProductSum (999+i.val) < 999+i.val := by decide +kernel

private theorem lowDigit_small {n : ℕ} (lo : 799 ≤ n) (hi : n < 1000) : digitProductSum n < n := by
  by_cases b799 : n < 819
  · have hh := lowDigit_799 ⟨n-799, by omega⟩
    have he : 799 + (n-799) = n := by omega
    change digitProductSum (799+(n-799)) < 799+(n-799) at hh
    rwa [he] at hh
  by_cases b819 : n < 839
  · have hh := lowDigit_819 ⟨n-819, by omega⟩
    have he : 819 + (n-819) = n := by omega
    change digitProductSum (819+(n-819)) < 819+(n-819) at hh
    rwa [he] at hh
  by_cases b839 : n < 859
  · have hh := lowDigit_839 ⟨n-839, by omega⟩
    have he : 839 + (n-839) = n := by omega
    change digitProductSum (839+(n-839)) < 839+(n-839) at hh
    rwa [he] at hh
  by_cases b859 : n < 879
  · have hh := lowDigit_859 ⟨n-859, by omega⟩
    have he : 859 + (n-859) = n := by omega
    change digitProductSum (859+(n-859)) < 859+(n-859) at hh
    rwa [he] at hh
  by_cases b879 : n < 899
  · have hh := lowDigit_879 ⟨n-879, by omega⟩
    have he : 879 + (n-879) = n := by omega
    change digitProductSum (879+(n-879)) < 879+(n-879) at hh
    rwa [he] at hh
  by_cases b899 : n < 919
  · have hh := lowDigit_899 ⟨n-899, by omega⟩
    have he : 899 + (n-899) = n := by omega
    change digitProductSum (899+(n-899)) < 899+(n-899) at hh
    rwa [he] at hh
  by_cases b919 : n < 939
  · have hh := lowDigit_919 ⟨n-919, by omega⟩
    have he : 919 + (n-919) = n := by omega
    change digitProductSum (919+(n-919)) < 919+(n-919) at hh
    rwa [he] at hh
  by_cases b939 : n < 959
  · have hh := lowDigit_939 ⟨n-939, by omega⟩
    have he : 939 + (n-939) = n := by omega
    change digitProductSum (939+(n-939)) < 939+(n-939) at hh
    rwa [he] at hh
  by_cases b959 : n < 979
  · have hh := lowDigit_959 ⟨n-959, by omega⟩
    have he : 959 + (n-959) = n := by omega
    change digitProductSum (959+(n-959)) < 959+(n-959) at hh
    rwa [he] at hh
  by_cases b979 : n < 999
  · have hh := lowDigit_979 ⟨n-979, by omega⟩
    have he : 979 + (n-979) = n := by omega
    change digitProductSum (979+(n-979)) < 979+(n-979) at hh
    rwa [he] at hh
  have hh := lowDigit_999 ⟨n-999, by omega⟩
  have he : 999 + (n-999) = n := by omega
  change digitProductSum (999+(n-999)) < 999+(n-999) at hh
  rwa [he] at hh


theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi
  by_cases h0 : n < 1000
  · exact lowDigit_small lo h0
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBound.compactUpper (by omega) hi
