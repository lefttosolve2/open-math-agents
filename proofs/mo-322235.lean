import OMAStatements.S_mo_322235

open Finset

lemma mo322235_succ (x : ℝ) (k : ℕ) :
    Ring.choose x (k + 1) = Ring.choose x k * (x - k) / ((k : ℝ) + 1) := by
  have h := Ring.choose_smul_choose x (Nat.le_succ k)
  simp only [Nat.choose_succ_self_right, Nat.succ_eq_add_one, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hk]
  linear_combination h

lemma mo322235_hockey (k : ℕ) : ∀ x : ℝ,
    ∑ i ∈ range (k + 1), Ring.choose (x - ((i : ℝ) + 1)) (k - i) = Ring.choose x k := by
  induction k with
  | zero =>
    intro x
    simp
  | succ k ih =>
    intro x
    rw [sum_range_succ']
    have h := ih (x - 1)
    have e : ∀ i ∈ range (k + 1),
        Ring.choose (x - (((i + 1 : ℕ) : ℝ) + 1)) (k + 1 - (i + 1))
          = Ring.choose (x - 1 - ((i : ℝ) + 1)) (k - i) := by
      intro i _
      rw [Nat.add_sub_add_right]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl e, h]
    have p := Ring.choose_succ_succ (x - 1) k
    rw [sub_add_cancel] at p
    simp only [Nat.cast_zero, zero_add, Nat.sub_zero]
    rw [p]

lemma mo322235_key (k : ℕ) (x : ℝ) :
    ∑ i ∈ range (k + 1), (1 / ((i : ℝ) + 1)) * Ring.choose (x - ((i : ℝ) + 1)) (k - i)
      = ((∑ i ∈ range k, (1 / ((i : ℝ) + 1)) * Ring.choose (x - ((i : ℝ) + 1)) (k - (i + 1)))
          * (x - k) + Ring.choose x k) / ((k : ℝ) + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hne : ∀ i ∈ range k, ((k : ℝ) - i) ≠ 0 := by
    intro i hi
    have h : (i : ℝ) < k := by exact_mod_cast mem_range.mp hi
    exact sub_ne_zero.mpr (ne_of_gt h)
  have e : ∀ i ∈ range k, Ring.choose (x - ((i : ℝ) + 1)) (k - i)
      = Ring.choose (x - ((i : ℝ) + 1)) (k - (i + 1)) * (x - k) / ((k : ℝ) - i) := by
    intro i hi
    have hi' : i < k := mem_range.mp hi
    have h1 : k - i = (k - (i + 1)) + 1 := by omega
    rw [h1, mo322235_succ]
    have h2 : ((k - (i + 1) : ℕ) : ℝ) = (k : ℝ) - ((i : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h2]
    have h3 : x - ((i : ℝ) + 1) - ((k : ℝ) - ((i : ℝ) + 1)) = x - k := by ring
    have h4 : (k : ℝ) - ((i : ℝ) + 1) + 1 = (k : ℝ) - i := by ring
    rw [h3, h4]
  rw [← mo322235_hockey k x, sum_range_succ, sum_range_succ, Nat.sub_self,
    Ring.choose_zero_right, eq_div_iff hk, add_mul, sum_mul, sum_mul, ← add_assoc,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl (fun i hi => ?_)
    rw [e i hi]
    have h5 := hne i hi
    have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  · field_simp

lemma mo322235_Icc (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Icc 1 k, f i = ∑ i ∈ range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma mo322235_deriv (k : ℕ) : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Ring.choose y k)
    (∑ i ∈ range k, (1 / ((i : ℝ) + 1)) * Ring.choose (x - ((i : ℝ) + 1)) (k - (i + 1))) x := by
  induction k with
  | zero =>
    intro x
    simp only [Ring.choose_zero_right, range_zero, sum_empty]
    exact hasDerivAt_const x 1
  | succ k ih =>
    intro x
    have hfun : (fun y : ℝ => Ring.choose y (k + 1))
        = fun y => Ring.choose y k * (y - k) / ((k : ℝ) + 1) := by
      funext y
      exact mo322235_succ y k
    rw [hfun]
    have h := (((ih x).mul ((hasDerivAt_id' x).sub_const (k : ℝ))).div_const ((k : ℝ) + 1))
    have e : ∑ i ∈ range (k + 1),
        (1 / ((i : ℝ) + 1)) * Ring.choose (x - ((i : ℝ) + 1)) (k + 1 - (i + 1))
        = ((∑ i ∈ range k, (1 / ((i : ℝ) + 1)) * Ring.choose (x - ((i : ℝ) + 1)) (k - (i + 1)))
          * (x - k) + Ring.choose x k * 1) / ((k : ℝ) + 1) := by
      simp only [Nat.add_sub_add_right, mul_one]
      exact mo322235_key k x
    rw [e]
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_322235.main := by
  intro k x
  rw [(mo322235_deriv k x).deriv, mo322235_Icc]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Nat.cast_add, Nat.cast_one]
