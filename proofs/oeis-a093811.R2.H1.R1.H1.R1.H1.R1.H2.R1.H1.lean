import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H2_R1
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
private theorem fb0 : fastBelowChain 113864 100000 [(101231,191),(101996,191),(102899,191),(103634,191),(104159,191),(104875,191),(105339,191),(106115,191),(106769,191),(107211,191),(107519,191),(107777,257),(107931,257),(108118,257),(109136,191),(109606,191),(109899,191),(110153,257),(110690,257),(111145,191),(111539,191),(111804,257),(111957,191),(112100,257),(112886,191),(113315,191),(113644,257),(113863,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb1 : fastBelowChain 119985 113864 [(113993,257),(114254,257),(114797,191),(115119,191),(115426,257),(115673,257),(115911,257),(116063,257),(116588,191),(116879,257),(117023,257),(117452,191),(117688,257),(117935,191),(118109,257),(118439,191),(118755,257),(118887,257),(119079,257),(119314,257),(119465,257),(119555,191),(119642,257),(119755,257),(119843,257),(119924,257),(119957,257),(119984,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb2 : fastBelowChain 135798 119985 [(120031,511),(122327,191),(123468,191),(124409,257),(124910,191),(125425,191),(125903,191),(126319,257),(127191,191),(127796,257),(128321,257),(128963,257),(129406,257),(129856,257),(130173,257),(131039,191),(131592,257),(131963,257),(132191,257),(132797,191),(133351,257),(133811,257),(134087,257),(134577,257),(134975,257),(135179,257),(135582,191),(135797,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb3 : fastBelowChain 144096 135798 [(135997,257),(136447,257),(136977,257),(137329,257),(137597,257),(137797,257),(137924,257),(138023,319),(138577,191),(138884,257),(139103,257),(139375,319),(139541,257),(139688,257),(139785,257),(139859,319),(139937,257),(139975,257),(140003,319),(140943,191),(141720,191),(142316,191),(142847,257),(143366,257),(143671,257),(143870,257),(143969,257),(144095,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb4 : fastBelowChain 154978 144096 [(144898,191),(145551,257),(146123,257),(146696,257),(146901,257),(147107,319),(147595,257),(147898,257),(148117,319),(148597,257),(148949,257),(149141,257),(149378,257),(149488,257),(149636,319),(149782,257),(149884,257),(149954,319),(149984,257),(150023,383),(151145,257),(151597,257),(151959,257),(152397,319),(153278,257),(153779,257),(154193,319),(154977,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb5 : fastBelowChain 163467 154978 [(155337,257),(155595,257),(155775,257),(155911,257),(155995,319),(156251,319),(156956,257),(157402,257),(157663,257),(157889,319),(157994,257),(158136,383),(158517,257),(158798,257),(158983,257),(159115,319),(159325,257),(159488,257),(159577,257),(159698,383),(159795,257),(159871,319),(159935,257),(159975,257),(160010,511),(161312,191),(162370,257),(163466,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb6 : fastBelowChain 174765 163467 [(164494,257),(164998,257),(165885,257),(166454,257),(166874,257),(167155,257),(167479,319),(167775,319),(167903,257),(167977,257),(168148,383),(168757,191),(169105,257),(169588,257),(169797,257),(169935,257),(170051,383),(170977,257),(171397,257),(171997,257),(172598,257),(173066,257),(173415,257),(173627,257),(173777,257),(173915,319),(174040,383),(174764,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb7 : fastBelowChain 179918 174765 [(175097,319),(175499,257),(175736,257),(175898,319),(175998,319),(176534,319),(176889,319),(177071,319),(177506,257),(177739,319),(177884,319),(177983,319),(178073,383),(178433,257),(178688,319),(178827,319),(178979,319),(179063,383),(179198,319),(179347,257),(179435,383),(179576,319),(179652,383),(179735,383),(179788,319),(179838,511),(179893,319),(179917,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb8 : fastBelowChain 192104 179918 [(179948,319),(179967,383),(179981,319),(179990,319),(179996,319),(180088,511),(182312,257),(183506,257),(184247,319),(184998,257),(185898,257),(186359,319),(186911,257),(187151,257),(187588,257),(187888,319),(188033,383),(188589,257),(188889,319),(189030,383),(189580,257),(189788,257),(189935,319),(190059,511),(191167,257),(191595,257),(191888,319),(192103,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb9 : fastBelowChain 198889 192104 [(193128,257),(193511,257),(193790,257),(193997,319),(194235,257),(194557,257),(194774,257),(194957,319),(195103,383),(195487,257),(195703,319),(195867,383),(195975,319),(196079,383),(196777,257),(196986,319),(197147,319),(197366,257),(197533,319),(197688,383),(197789,319),(197876,319),(197935,319),(197977,383),(197997,383),(198235,319),(198688,257),(198888,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb10 : fastBelowChain 218253 198889 [(199035,383),(199289,319),(199435,319),(199554,383),(199649,383),(199749,319),(199787,319),(199832,511),(199887,257),(199915,319),(199957,319),(199978,319),(199991,319),(200007,767),(201575,257),(203072,257),(204478,319),(205796,257),(206903,319),(207595,319),(208713,319),(209607,319),(210144,383),(213052,257),(214570,257),(215561,257),(216347,319),(218252,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb11 : fastBelowChain 237116 218253 [(219439,319),(220136,319),(221396,257),(222543,257),(223496,257),(223991,257),(224696,319),(225593,319),(226766,257),(227467,319),(227849,319),(228195,383),(228994,191),(229631,319),(230085,319),(230996,319),(231704,319),(232355,319),(233333,319),(233702,319),(233871,191),(234116,511),(234779,191),(235335,319),(235775,191),(236231,319),(236795,319),(237115,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb12 : fastBelowChain 252334 237116 [(237494,191),(237839,319),(238136,319),(238611,319),(238871,319),(239071,319),(239291,319),(239480,383),(239663,383),(239791,383),(239894,383),(239936,383),(239974,383),(239990,319),(240063,511),(242759,191),(243684,191),(244607,191),(245657,319),(246806,257),(247739,319),(248351,319),(248994,319),(249450,383),(249983,383),(250472,383),(251396,191),(252333,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb13 : fastBelowChain 267699 252334 [(253835,191),(254879,319),(255566,319),(256448,319),(256892,191),(257333,319),(257688,319),(257996,319),(258335,383),(258737,191),(259143,383),(259491,191),(259685,191),(259955,383),(260147,511),(261102,191),(262421,191),(262951,191),(263534,319),(263871,319),(264131,511),(264898,191),(265515,319),(265995,319),(266639,383),(266977,383),(267299,511),(267698,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb14 : fastBelowChain 278593 267699 [(267955,319),(268157,383),(268471,191),(268735,319),(268989,511),(269205,511),(269378,191),(269579,383),(269774,511),(269898,383),(269965,511),(269987,319),(270086,767),(271592,191),(272459,319),(273593,319),(274595,319),(275188,383),(275579,191),(275788,191),(275993,319),(276471,383),(276898,191),(277351,383),(277688,191),(277994,383),(278239,383),(278592,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb15 : fastBelowChain 289080 278593 [(278788,319),(278951,383),(279103,511),(279472,383),(279663,383),(279828,383),(279868,191),(279937,511),(279978,383),(280013,511),(281816,191),(282743,191),(283788,257),(284591,383),(284888,257),(285344,383),(285836,191),(286453,383),(286757,191),(287031,383),(287344,191),(287588,257),(287798,383),(287923,383),(287987,383),(288189,511),(288719,191),(289079,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb16 : fastBelowChain 298462 289080 [(289535,191),(289698,191),(289898,383),(290048,511),(291197,191),(291997,191),(292697,257),(293345,319),(293669,383),(293898,383),(294065,511),(294623,191),(294849,191),(295179,383),(295588,257),(295788,319),(295973,383),(296183,511),(296519,257),(296688,191),(296898,383),(296989,383),(297247,511),(297579,191),(297771,191),(297998,383),(298279,383),(298461,191)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb17 : fastBelowChain 311992 298462 [(298679,383),(298778,383),(298884,511),(298989,383),(299064,511),(299249,257),(299355,191),(299467,383),(299575,319),(299666,383),(299747,511),(299777,191),(299837,511),(299870,257),(299898,511),(299928,511),(299955,383),(299975,511),(299987,511),(299993,767),(300005,1023),(302488,191),(304589,257),(306461,191),(307685,191),(309104,257),(310913,257),(311991,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb18 : fastBelowChain 338215 311992 [(313190,257),(314588,257),(315593,383),(316393,257),(317559,257),(318383,383),(318887,257),(319327,383),(319698,257),(319944,257),(320381,511),(322447,191),(324161,257),(326578,257),(327994,257),(328892,257),(329447,257),(329993,257),(330959,257),(332688,257),(333597,257),(334403,257),(334989,257),(335383,257),(335834,257),(336259,511),(337644,257),(338214,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb19 : fastBelowChain 354711 338215 [(338898,257),(339337,383),(339617,257),(339875,257),(340045,511),(341959,257),(342692,257),(343700,257),(344546,257),(345467,257),(346270,257),(346795,257),(347162,257),(347555,257),(347789,257),(347915,257),(348167,511),(348803,257),(349145,257),(349494,257),(349688,257),(349859,257),(349989,383),(350193,511),(351497,257),(352547,257),(353811,257),(354710,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb20 : fastBelowChain 368524 354711 [(355346,257),(355798,257),(356201,511),(356867,257),(357161,257),(357615,257),(357915,257),(358175,511),(358498,257),(358733,257),(358874,383),(359075,383),(359343,257),(359495,257),(359687,511),(359759,257),(359835,511),(359879,257),(359909,257),(359948,257),(359967,257),(359981,257),(360028,767),(363986,257),(365892,257),(367155,257),(367898,257),(368523,511)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb21 : fastBelowChain 383294 368524 [(368998,257),(369444,257),(369788,257),(370222,511),(372005,257),(373591,257),(373997,257),(374684,319),(375111,257),(375717,257),(375955,257),(376339,511),(376943,257),(377177,257),(377597,257),(377799,257),(377915,257),(377981,257),(378241,511),(378827,257),(379169,511),(379575,257),(379788,319),(379875,319),(379989,511),(380135,767),(382474,257),(383293,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb22 : fastBelowChain 393578 383294 [(383751,257),(383991,257),(384492,319),(385190,319),(385995,257),(386684,511),(386898,257),(387167,511),(387595,257),(387889,319),(388065,511),(388598,257),(388789,257),(388927,319),(389112,511),(389398,257),(389588,257),(389780,511),(389843,319),(389888,319),(389936,511),(389968,257),(389988,319),(390073,767),(391488,257),(391931,257),(392402,319),(393577,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb23 : fastBelowChain 399552 393578 [(393944,257),(394393,511),(394730,257),(394892,257),(395075,319),(395488,257),(395671,257),(395831,319),(395905,257),(395966,257),(396116,767),(396892,257),(397151,257),(397511,257),(397684,257),(397854,319),(397959,319),(398099,767),(398424,257),(398655,257),(398773,319),(398865,511),(398944,511),(398975,257),(399023,767),(399377,319),(399478,257),(399551,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb24 : fastBelowChain 429534 399552 [(399663,511),(399737,257),(399779,257),(399823,511),(399868,257),(399887,257),(399911,511),(399944,257),(399957,257),(399975,319),(399988,511),(399991,257),(399995,257),(400056,767),(404090,257),(406793,319),(410122,319),(412698,257),(413976,319),(415469,257),(416998,257),(418303,257),(419666,319),(419992,257),(421724,319),(425077,257),(427888,257),(429533,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb25 : fastBelowChain 459378 429534 [(431090,319),(432994,319),(434984,257),(436578,319),(437944,319),(438877,319),(439444,319),(439898,319),(440151,511),(442224,257),(444492,319),(445822,319),(446924,319),(447487,319),(447991,319),(448394,319),(448888,257),(449393,319),(449785,319),(449933,319),(450155,767),(453591,257),(454799,257),(455597,319),(456600,319),(457997,257),(458879,319),(459377,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb26 : fastBelowChain 478170 459378 [(459898,319),(460143,319),(462786,319),(464798,319),(465941,319),(466822,319),(467312,319),(467711,319),(467933,319),(468247,767),(468871,257),(469258,383),(469718,257),(469998,319),(470525,319),(472444,319),(473471,319),(473989,319),(474399,319),(474994,319),(475409,383),(475910,319),(476191,383),(476798,257),(477197,383),(477776,319),(477996,319),(478169,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb27 : fastBelowChain 489690 478170 [(478575,319),(478792,319),(478939,319),(479066,383),(479339,257),(479488,319),(479615,319),(479737,383),(479788,257),(479839,383),(479888,319),(479915,383),(479951,257),(479975,319),(479987,383),(480017,1023),(482929,257),(484449,319),(485834,319),(486879,383),(487444,319),(487898,319),(488266,383),(488698,319),(488931,319),(489075,383),(489457,257),(489689,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb28 : fastBelowChain 509313 489690 [(489828,319),(489917,383),(489968,257),(490060,767),(492444,257),(493687,319),(494317,383),(494957,319),(495437,383),(496344,383),(496898,257),(497330,319),(497777,319),(497951,383),(498175,767),(498731,319),(498944,383),(499135,767),(499444,257),(499663,383),(499788,319),(499889,383),(499944,383),(499988,383),(500066,1023),(503943,319),(506553,319),(509312,319)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb29 : fastBelowChain 540095 509313 [(510985,319),(513898,319),(515993,319),(517654,383),(518783,319),(519986,319),(521096,383),(523597,319),(525788,319),(527525,319),(528104,383),(529998,319),(531057,319),(532793,319),(534260,383),(535646,319),(536267,383),(536983,319),(537397,319),(537833,319),(538173,383),(538757,319),(538991,383),(539267,383),(539675,383),(539846,383),(539957,383),(540094,767)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb30 : fastBelowChain 566553 540095 [(543797,257),(545478,383),(546863,319),(548227,383),(549317,383),(549788,257),(550201,383),(551588,257),(552698,319),(554319,383),(555397,319),(556364,383),(556998,319),(557513,383),(557788,319),(557991,383),(558303,383),(558788,319),(559135,383),(559588,383),(559788,383),(559871,383),(559943,383),(559985,383),(560067,767),(563397,257),(564897,257),(566552,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb31 : fastBelowChain 584850 566553 [(567347,383),(567890,257),(568466,383),(568998,383),(569386,383),(569689,319),(569873,383),(569987,383),(570411,767),(572798,257),(573917,257),(574888,383),(575627,383),(575933,383),(576344,767),(577478,383),(577979,383),(578258,383),(578798,257),(579086,383),(579533,257),(579788,383),(579920,383),(579977,257),(580124,767),(582598,257),(583788,257),(584849,383)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb32 : fastBelowChain 597168 584850 [(585479,383),(586449,383),(586997,383),(587333,383),(587696,383),(587867,383),(587957,383),(588111,1023),(588789,257),(589159,383),(589597,257),(589879,383),(589991,383),(590215,767),(591377,257),(592190,383),(592892,257),(593597,383),(593898,383),(593997,383),(594858,319),(595377,511),(595797,319),(595991,319),(596194,383),(596689,319),(596935,383),(597167,767)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb33 : fastBelowChain 599988 597168 [(597487,257),(597651,383),(597792,319),(597898,383),(597977,383),(598047,767),(598422,257),(598698,383),(598798,383),(598967,383),(599061,767),(599377,383),(599488,383),(599576,319),(599627,383),(599678,257),(599737,511),(599778,383),(599795,319),(599843,1023),(599875,319),(599897,383),(599915,511),(599949,383),(599967,383),(599975,319),(599983,767),(599987,257)] = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 180000000 in
private theorem fb34 : fastBelowChain 631266 599988 [(599993,1023),(599997,511),(600185,1023),(605786,257),(610190,319),(613678,257),(617423,383),(620086,257),(622182,257),(624522,383),(626988,257),(628957,383),(629987,383),(631191,319),(631265,191)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem compactUpper {n : ℕ} (lo : 100000 ≤ n) (hi : n < 631266) : (∑ d∈n.divisors, digitProd (n/d)) < n := by
  have hn : 0 < n := by omega
  by_cases b17 : n < 298462
  ·
    by_cases b8 : n < 179918
    ·
      by_cases b4 : n < 144096
      ·
        by_cases b2 : n < 119985
        ·
          by_cases b1 : n < 113864
          ·
            exact fastBelowChain_sound fb0 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb1 hn (by omega) (by omega)
        ·
          by_cases b3 : n < 135798
          ·
            exact fastBelowChain_sound fb2 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb3 hn (by omega) (by omega)
      ·
        by_cases b6 : n < 163467
        ·
          by_cases b5 : n < 154978
          ·
            exact fastBelowChain_sound fb4 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb5 hn (by omega) (by omega)
        ·
          by_cases b7 : n < 174765
          ·
            exact fastBelowChain_sound fb6 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb7 hn (by omega) (by omega)
    ·
      by_cases b12 : n < 237116
      ·
        by_cases b10 : n < 198889
        ·
          by_cases b9 : n < 192104
          ·
            exact fastBelowChain_sound fb8 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb9 hn (by omega) (by omega)
        ·
          by_cases b11 : n < 218253
          ·
            exact fastBelowChain_sound fb10 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb11 hn (by omega) (by omega)
      ·
        by_cases b14 : n < 267699
        ·
          by_cases b13 : n < 252334
          ·
            exact fastBelowChain_sound fb12 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb13 hn (by omega) (by omega)
        ·
          by_cases b15 : n < 278593
          ·
            exact fastBelowChain_sound fb14 hn (by omega) (by omega)
          ·
            by_cases b16 : n < 289080
            ·
              exact fastBelowChain_sound fb15 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb16 hn (by omega) (by omega)
  ·
    by_cases b26 : n < 459378
    ·
      by_cases b21 : n < 368524
      ·
        by_cases b19 : n < 338215
        ·
          by_cases b18 : n < 311992
          ·
            exact fastBelowChain_sound fb17 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb18 hn (by omega) (by omega)
        ·
          by_cases b20 : n < 354711
          ·
            exact fastBelowChain_sound fb19 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb20 hn (by omega) (by omega)
      ·
        by_cases b23 : n < 393578
        ·
          by_cases b22 : n < 383294
          ·
            exact fastBelowChain_sound fb21 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb22 hn (by omega) (by omega)
        ·
          by_cases b24 : n < 399552
          ·
            exact fastBelowChain_sound fb23 hn (by omega) (by omega)
          ·
            by_cases b25 : n < 429534
            ·
              exact fastBelowChain_sound fb24 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb25 hn (by omega) (by omega)
    ·
      by_cases b30 : n < 540095
      ·
        by_cases b28 : n < 489690
        ·
          by_cases b27 : n < 478170
          ·
            exact fastBelowChain_sound fb26 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb27 hn (by omega) (by omega)
        ·
          by_cases b29 : n < 509313
          ·
            exact fastBelowChain_sound fb28 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb29 hn (by omega) (by omega)
      ·
        by_cases b32 : n < 584850
        ·
          by_cases b31 : n < 566553
          ·
            exact fastBelowChain_sound fb30 hn (by omega) (by omega)
          ·
            exact fastBelowChain_sound fb31 hn (by omega) (by omega)
        ·
          by_cases b33 : n < 597168
          ·
            exact fastBelowChain_sound fb32 hn (by omega) (by omega)
          ·
            by_cases b34 : n < 599988
            ·
              exact fastBelowChain_sound fb33 hn (by omega) (by omega)
            ·
              exact fastBelowChain_sound fb34 hn (by omega) (by omega)
end RecordDigitBound

theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi
  change (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < n
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (Nat.digits 10 d).prod)]
  exact RecordDigitBound.compactUpper (by omega) hi
