import OMAReductions.R_mo_491762_R2_H3_R1
import Mathlib.Algebra.Group.ForwardDiff

-- Step mo-491762.R2.H3.R1.H1
-- Credit: @inflation

namespace Forward491762

open Finset Polynomial OMA.S_mo_491762
open scoped fwdDiff

/-!
For degree m, the coefficient of the Turán difference is an integer-valued
polynomial of degree at most 2m-2. Check its Newton coefficients using the six
moments of the coefficient sum. The recurrence only uses natural operations.
The finite-difference degree argument is credited to the R1 lemmas below.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R2.lean#L16-L43 (via LTS Wiki)
private theorem coeff_a (n m : ℕ) :
    (a n).coeff m =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
  let box := range (n + 1) ×ˢ range (n + 1)
  let d := Finset.HasAntidiagonal.antidiagonal m
  have hfilter : box.filter (fun ij => m = ij.1 + ij.2) = d ∩ box := by
    ext ij
    simp [d, eq_comm, and_comm]
  calc
    (a n).coeff m =
        ∑ ij ∈ box,
          if m = ij.1 + ij.2 then
            ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ)
          else 0 := by
      simp only [box, Finset.sum_product, a, finsetSum_coeff, coeff_C_mul_X_pow]
    _ = ∑ ij ∈ d ∩ box,
          ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
      rw [← sum_filter, hfilter]
    _ = ∑ ij ∈ d,
          ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
      refine sum_subset inter_subset_left ?_
      intro ij hd hnot
      have hb : ij ∉ box := fun h => hnot (mem_inter.mpr ⟨hd, h⟩)
      simp only [box, mem_product, mem_range, not_and_or] at hb
      rcases hb with hi | hj
      · simp [Nat.choose_eq_zero_of_lt (show n < ij.1 by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show n < ij.2 by omega)]

def weight (n i j : ℕ) := n.choose i ^ 2 * n.choose j ^ 2 * (i+j).choose i

def moment (n k r s : ℕ) :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, p.1^r * p.2^s * weight n p.1 p.2

lemma coeff_as_moment (n k : ℕ) : (a n).coeff k = (moment n k 0 0 : ℤ) := by
  rw [coeff_a]
  simp only [moment, weight, pow_zero, one_mul, Nat.cast_sum]

lemma symm (n k r s : ℕ) : moment n k r s = moment n k s r := by
  unfold moment
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  simp only [Prod.swap_prod_mk, weight]
  rw [Nat.choose_symm_add, add_comm j i]
  ring

lemma raise (n k r s : ℕ) :
    k * moment n k r s = moment n k (r+1) s + moment n k r (s+1) := by
  unfold moment
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_succ, pow_succ]
  ring

lemma shift_weight (n i j : ℕ) :
    (i+1)^3 * weight n (i+1) j = (i+j+1)*(n-i)^2 * weight n i j := by
  unfold weight
  rw [show i+1+j = i+j+1 by omega]
  calc
    _ = (n.choose (i+1)*(i+1))^2 * n.choose j^2 *
        ((i+j+1).choose (i+1)*(i+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]; ring

lemma shift (n k s : ℕ) :
    moment n (k+1) 3 s + (k+1)*2*n*moment n k 1 s =
      (k+1)*(n^2*moment n k 0 s + moment n k 2 s) := by
  unfold moment
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, zero_add, pow_zero, one_mul, pow_one]
  rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ hp => ?_
  have hk : i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  dsimp only
  rw [mul_right_comm ((i+1)^3) (j^s), shift_weight]
  subst k
  by_cases hi : i ≤ n
  · have h : (n-i)^2 + 2*n*i = n^2+i^2 := by
      have he := Nat.sub_add_cancel hi
      nlinarith [congrArg (fun z => z^2) he]
    linear_combination (i+j+1) * j^s * weight n i j * h
  · simp [weight, Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

def advance (n k : ℕ) (z : Row) : Row :=
  let f := 2 * (n*n*z.c + z.f) - 4*n*z.e
  let e := (f + k*(n*n*z.b + z.e) - 2*k*n*z.d) / k
  let d := 2*e / k
  let c := (e + k*(n*n*z.a + z.c) - 2*k*n*z.b) / k
  let b := (d+c) / k
  let a := 2*b / k
  ⟨a,b,c,d,e,f⟩

def row (n : ℕ) : ℕ → Row
  | 0 => ⟨1,0,0,0,0,0⟩
  | k+1 => advance n (k+1) (row n k)

def dotSum (t u m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => dotSum t u m i + (row t i).a * (row u (m-i)).a

def model (n k : ℕ) : Row :=
  ⟨moment n k 0 0, moment n k 0 1, moment n k 0 2,
    moment n k 1 1, moment n k 1 2, moment n k 2 2⟩

set_option maxHeartbeats 1300000 in
lemma advance_model (n k : ℕ) : advance n (k+1) (model n k) = model n (k+1) := by
  have hf : 2*(n*n*moment n k 0 2 + moment n k 2 2) - 4*n*moment n k 1 2 =
      moment n (k+1) 2 2 := by
    have h := raise n (k+1) 2 2
    rw [symm n (k+1) 2 (2+1)] at h
    apply Nat.sub_eq_of_eq_add
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    linarith only [h, shift n k 2]
  have he : (moment n (k+1) 2 2 + (k+1)*(n*n*moment n k 0 1 + moment n k 1 2) -
      2*(k+1)*n*moment n k 1 1) / (k+1) = moment n (k+1) 1 2 := by
    have h := raise n (k+1) 2 1
    rw [symm n (k+1) 2 1] at h
    have h' := shift n k 1
    rw [symm n k 2 1] at h'
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    apply Nat.sub_eq_of_eq_add
    linarith only [h,h']
  have hd : 2*moment n (k+1) 1 2 / (k+1) = moment n (k+1) 1 1 := by
    have h := raise n (k+1) 1 1
    rw [symm n (k+1) (1+1) 1] at h
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    linarith only [h]
  have hc : (moment n (k+1) 1 2 + (k+1)*(n*n*moment n k 0 0 + moment n k 0 2) -
      2*(k+1)*n*moment n k 0 1) / (k+1) = moment n (k+1) 0 2 := by
    have h := raise n (k+1) 2 0
    rw [symm n (k+1) 2 0, symm n (k+1) 2 (0+1)] at h
    have h' := shift n k 0
    rw [symm n k 2 0, symm n k 1 0] at h'
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    apply Nat.sub_eq_of_eq_add
    linarith only [h,h']
  have hb : (moment n (k+1) 1 1 + moment n (k+1) 0 2)/(k+1) = moment n (k+1) 0 1 := by
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    linarith only [raise n (k+1) 0 1]
  have ha : 2*moment n (k+1) 0 1 / (k+1) = moment n (k+1) 0 0 := by
    have h := raise n (k+1) 0 0
    rw [symm n (k+1) (0+1) 0] at h
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    linarith only [h]
  simp only [advance, model, hf,he,hd,hc,hb,ha]

lemma row_correct (n k : ℕ) : row n k = model n k := by
  induction k with
  | zero => simp [model, row, moment, weight]
  | succ k ih => rw [row, ih, advance_model]

lemma dotSum_eq (t u m j : ℕ) :
    (dotSum t u m j : ℤ) =
      ∑ i ∈ range j, (a t).coeff i * (a u).coeff (m-i) := by
  induction j with
  | zero => simp [dotSum]
  | succ j ih =>
    rw [dotSum, Nat.cast_add, Nat.cast_mul, ih, sum_range_succ, coeff_as_moment,
      coeff_as_moment, row_correct, row_correct]
    rfl

def val (m n : ℕ) : ℤ :=
  (dotSum n (n+2) m (m+1) : ℤ) - dotSum (n+1) (n+1) m (m+1)

def delta (m : ℕ) : ℕ → ℕ → ℤ
  | 0, n => val m n
  | i+1, n => delta m i (n+1) - delta m i n

def nonneg (m : ℕ) : ℕ → Bool
  | 0 => decide (0 ≤ delta m 0 0)
  | i+1 => nonneg m i && decide (0 ≤ delta m (i+1) 0)

def passes (m : ℕ) := nonneg m (2*m-2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L15-L18 (via LTS Wiki)
lemma difference_zero (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (0 : ℕ → ℤ) = 0 := by
  ext n
  simp [fwdDiff_iter_eq_sum_shift]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L20-L23 (via LTS Wiki)
lemma difference_weaken (f : ℕ → ℤ) {d k : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (hd : d ≤ k) : (fwdDiff 1)^[k] f = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm, Function.iterate_add_apply, h, difference_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L25-L52 (via LTS Wiki)
lemma difference_product (k : ℕ) (f g : ℕ → ℤ) (p q : ℕ)
    (hf : (fwdDiff 1)^[p] f = 0) (hg : (fwdDiff 1)^[q] g = 0)
    (hk : p + q ≤ k + 1) : (fwdDiff 1)^[k] (f * g) = 0 := by
  induction k generalizing f g p q with
  | zero =>
    rcases (show p = 0 ∨ q = 0 by omega) with rfl | rfl
    · simp [show f = 0 from hf]
    · simp [show g = 0 from hg]
  | succ k ih =>
    cases p with
    | zero => simpa [show f = 0 from hf] using difference_zero (k+1)
    | succ p =>
      cases q with
      | zero => simpa [show g = 0 from hg] using difference_zero (k+1)
      | succ q =>
        have hshift : (fwdDiff 1)^[q+1] (fun x => g (x+1)) = 0 := by
          ext x
          rw [fwdDiff_iter_comp_add, hg]
          rfl
        have hprod : fwdDiff 1 (f*g) =
            fwdDiff 1 f * (fun x => g (x+1)) + f * fwdDiff 1 g := by
          ext x
          simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
          ring
        rw [Function.iterate_succ_apply, hprod, fwdDiff_iter_add,
          ih _ _ p (q+1) (by simpa only [Function.iterate_succ_apply] using hf) hshift (by omega),
          ih _ _ (p+1) q hf (by simpa only [Function.iterate_succ_apply] using hg) (by omega),
          add_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L54-L59 (via LTS Wiki)
lemma difference_choose (i : ℕ) :
    (fwdDiff 1)^[i+1] (fun n : ℕ => (n.choose i : ℤ)) = 0 := by
  have h := fwdDiff_iter_choose 0 i
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [Function.iterate_succ_apply', h, fwdDiff_const]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L61-L65 (via LTS Wiki)
lemma difference_choose_squared (i : ℕ) :
    (fwdDiff 1)^[2*i+1] (fun n : ℕ => (n.choose i : ℤ)^2) = 0 := by
  simpa only [pow_two, Pi.mul_def] using difference_product (2*i+1)
    (fun n : ℕ => (n.choose i : ℤ)) (fun n : ℕ => (n.choose i : ℤ))
    (i+1) (i+1) (difference_choose i) (difference_choose i) (by omega)

lemma row_coefficient (n m : ℕ) :
    (a n).coeff m = ∑ i ∈ range (m+1),
      (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) := by
  rw [coeff_a, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_of_le h, Nat.cast_mul, Nat.cast_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L116-L130 (via LTS Wiki)
lemma difference_row (m : ℕ) :
    (fwdDiff 1)^[2*m+1] (fun n => (a n).coeff m) = 0 := by
  classical
  have rows : (fun n => (a n).coeff m) =
      ∑ i ∈ range (m+1), (m.choose i : ℤ) •
        ((fun n : ℕ => (n.choose i : ℤ)^2) * (fun n : ℕ => (n.choose (m-i) : ℤ)^2)) := by
    funext n
    rw [row_coefficient]
    simp [Finset.sum_apply, mul_comm]
  rw [rows, fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [fwdDiff_iter_const_smul, difference_product (2*m+1) _ _ (2*i+1) (2*(m-i)+1)
    (difference_choose_squared i) (difference_choose_squared (m-i)) (by omega), smul_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L132-L135 (via LTS Wiki)
lemma difference_sub (k : ℕ) (f g : ℕ → ℤ) :
    (fwdDiff 1)^[k] (f-g) = (fwdDiff 1)^[k] f - (fwdDiff 1)^[k] g := by
  funext n
  simp [fwdDiff_iter_eq_sum_shift, mul_sub, sum_sub_distrib]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L137-L141 (via LTS Wiki)
lemma difference_after (f : ℕ → ℤ) {d t k : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (hk : d ≤ k+t) :
    (fwdDiff 1)^[k] ((fwdDiff 1)^[t] f) = 0 := by
  rw [← Function.iterate_add_apply]
  exact difference_weaken f h hk

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L143-L178 (via LTS Wiki)
lemma difference_gap (m : ℕ) :
    (fwdDiff 1)^[2*m-2+1] (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) = 0 := by
  let row (i : ℕ) (n : ℕ) : ℤ := (a n).coeff i
  have shape : (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) =
      ∑ ij ∈ antidiagonal m,
        (row ij.1 * (fwdDiff 1)^[2] (row ij.2) -
          fwdDiff 1 (row ij.1) * fwdDiff 1 (row ij.2)) := by
    funext n
    have det : a n * a (n+2) - a (n+1)^2 =
        a n * ((a (n+2) - a (n+1)) - (a (n+1) - a n)) -
          (a (n+1) - a n) * (a (n+1) - a n) := by ring
    rw [det, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib, Finset.sum_apply]
    apply sum_congr rfl
    intro ij _
    simp [row, fwdDiff, coeff_sub, Function.iterate_succ_apply]
  rw [shape, fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hsum : i+j=m := mem_antidiagonal.mp hij
  rw [difference_sub]
  have hsecond (s : ℕ) :
      (fwdDiff 1)^[2*s-1] ((fwdDiff 1)^[2] (row s)) = 0 :=
    difference_after _ (difference_row s) (by omega)
  have hfirst (s : ℕ) :
      (fwdDiff 1)^[2*s] (fwdDiff 1 (row s)) = 0 := by
    simpa only [Function.iterate_one] using
      (difference_after (row s) (d := 2*s+1) (k := 2*s) (t := 1) (difference_row s) (by omega))
  have hleft : (fwdDiff 1)^[2*m-2+1] (row i * (fwdDiff 1)^[2] (row j)) = 0 := by
    by_cases hj : j = 0
    · subst j
      have h : (fwdDiff 1)^[2] (row 0) = 0 := hsecond 0
      rw [h, mul_zero, difference_zero]
    · exact difference_product _ _ _ (2*i+1) (2*j-1) (difference_row i) (hsecond j) (by omega)
  have hright := difference_product (2*m-2+1) _ _ (2*i) (2*j)
    (hfirst i) (hfirst j) (by omega)
  exact sub_eq_zero.mpr (hleft.trans hright.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L180-L196 (via LTS Wiki)
lemma newton_evaluation (f : ℕ → ℤ) (d n : ℕ)
    (h : (fwdDiff 1)^[d+1] f = 0) :
    f n = ∑ r ∈ range (d+1), (n.choose r : ℤ) * (fwdDiff 1)^[r] f 0 := by
  have hn := shift_eq_sum_fwdDiff_iter 1 f n 0
  simp only [zero_add, nsmul_eq_mul, Nat.cast_id, mul_one] at hn
  rw [hn]
  rcases le_total n d with hnd | hdn
  · apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    simp [Nat.choose_eq_zero_of_lt (show n < r by omega)]
  · symm
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    rw [difference_weaken _ h hr]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-491762.R1.lean#L275-L284 (via LTS Wiki)
lemma gap_nonneg_of_differences (m n : ℕ)
    (h : ∀ r ≤ 2*m-2,
      0 ≤ (fwdDiff 1)^[r] (fun t => (a t * a (t+2) - a (t+1)^2).coeff m) 0) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff m := by
  let g (t : ℕ) := (a t * a (t+2) - a (t+1)^2).coeff m
  change 0 ≤ g n
  rw [newton_evaluation g (2*m-2) n (difference_gap m)]
  apply sum_nonneg
  intro r hr
  exact mul_nonneg (Int.natCast_nonneg _) (h r (Nat.lt_succ_iff.mp (mem_range.mp hr)))

lemma val_eq (m n : ℕ) : val m n = (a n * a (n+2) - a (n+1)^2).coeff m := by
  rw [val, dotSum_eq, dotSum_eq, coeff_sub, coeff_mul, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma delta_eq (m r n : ℕ) :
    delta m r n = (fwdDiff (1 : ℕ))^[r] (fun t => (a t * a (t+2) - a (t+1)^2).coeff m) n := by
  induction r generalizing n with
  | zero => exact val_eq m n
  | succ r ih =>
    rw [delta, ih, ih, Function.iterate_succ_apply']
    rfl

lemma nonneg_spec (m k : ℕ) (h : nonneg m k = true) :
    ∀ i ≤ k, 0 ≤ delta m i 0 := by
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact of_decide_eq_true h
  | succ k ih =>
    rw [nonneg, Bool.and_eq_true] at h
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ih h.1 i (Nat.le_of_lt_succ hlt)
    exact of_decide_eq_true h.2

lemma positive_from_table (m n : ℕ) (h : passes m = true) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff m := by
  apply gap_nonneg_of_differences
  intro r hr
  rw [← delta_eq]
  exact nonneg_spec m (2*m-2) h r hr

set_option maxRecDepth 16000 in
set_option maxHeartbeats 300000000 in
lemma degree_table (m : ℕ) (h1 : 3 ≤ m) (h2 : m ≤ 110) :
    passes m = true := by
  -- Give each degree its own kernel reduction cache.
  interval_cases m <;> (as_aux_lemma => decide +kernel)

end Forward491762

theorem OMA.solution : OMA.R_mo_491762_R2_H3_R1.H1 := by
  intro T m hT h1 h2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  exact Forward491762.positive_from_table m n (Forward491762.degree_table m h1 h2)
