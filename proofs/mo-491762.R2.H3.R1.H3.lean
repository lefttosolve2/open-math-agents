import OMAReductions.R_mo_491762_R2_H3_R1

-- Step mo-491762.R2.H3.R1.H3
-- Credit: @inflation

namespace Forward491762

open Finset Polynomial OMA.S_mo_491762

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

def good (t m : ℕ) : Bool := decide (dotSum t t m (m+1) ≤ dotSum (t-1) (t+1) m (m+1))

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

lemma good_correct (t m : ℕ) (h : good t m = true) :
    0 ≤ (a (t - 1) * a (t + 1) - a t ^ 2).coeff m := by
  have hh := of_decide_eq_true h
  have hh' : (dotSum t t m (m+1) : ℤ) ≤ dotSum (t-1) (t+1) m (m+1) := by exact_mod_cast hh
  rw [dotSum_eq, dotSum_eq] at hh'
  rw [coeff_sub, sq, sub_nonneg, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact hh'

def checked (t i : ℕ) : Bool :=
  let m := 138 + i
  if m ≤ 2*t ∧ m*(4*t-m) < 480*t then good t m else true

def verifyRows (s w : ℕ) : Bool :=
  (List.range w).all fun j => (List.range 102).all (checked (s+j))

lemma verifyRows_spec (s w : ℕ) (h : verifyRows s w = true) {t m : ℕ}
    (ht : s ≤ t) (hu : t < s+w) (h1 : 138 ≤ m) (h2 : m ≤ 239)
    (h3 : m ≤ 2*t) (h4 : m*(4*t-m) < 480*t) : good t m = true := by
  have hr := List.all_eq_true.mp h (t-s) (List.mem_range.mpr (by omega))
  have hr' := List.all_eq_true.mp hr (m-138) (List.mem_range.mpr (by omega))
  simpa only [checked, Nat.add_sub_of_le ht, Nat.add_sub_of_le h1, if_pos (And.intro h3 h4)] using hr'

lemma row_bounds (t m : ℕ) (h1 : 138 ≤ m) (h2 : m ≤ 239)
    (h3 : m ≤ 2*t) (h4 : m*(4*t-m) < 480*t) : 69 ≤ t ∧ t ≤ 264 := by
  refine ⟨by omega, ?_⟩
  by_contra! hh
  have h : 480*t + m*m ≤ m*(4*t) := by
    have ha : m * 265 + 138*t ≤ m*t + 138*265 := by
      nlinarith [Nat.mul_le_mul_right (t-265) h1,
        congrArg (fun u => m*u) (show t-265+265 = t by omega)]
    have hb : m*m + 138*239 ≤ 377*m := by
      nlinarith [Nat.mul_le_mul_right (239-m) h1,
        congrArg (fun u => m*u) (Nat.sub_add_cancel h2)]
    nlinarith
  have he : m*(4*t-m)+m*m = m*(4*t) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
lemma table (j : ℕ) (hj : j < 49) : verifyRows (69+4*j) 4 = true := by
  interval_cases j <;> decide +kernel

end Forward491762

theorem OMA.solution : OMA.R_mo_491762_R2_H3_R1.H3 := by
  intro t m _ h1 h2 h3 h4
  obtain ⟨hl,hu⟩ := Forward491762.row_bounds t m h1 h2 h3 h4
  have tab := Forward491762.table ((t-69)/4) (by omega)
  exact Forward491762.good_correct t m
    (Forward491762.verifyRows_spec _ _ tab (by omega) (by omega) h1 h2 h3 h4)
