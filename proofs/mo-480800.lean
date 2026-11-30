import OMAStatements.S_mo_480800
import Mathlib

/-!
# MO 480800: echoes of the chord

AI-assisted (Claude). Credit @timlantin.
Source: https://mathoverflow.net/questions/480800

Unfolding the two strong recursions as products over `range`, the `k = 0` factor of
`echoLaw (n+1)` is `X`, and the remaining factors are those of `positiveLaw n`
composed with `X ^ 2`. Every `echoLaw n` has nonnegative coefficients and value 1
at 1, which gives the median and mode statements. The mean satisfies
`mean m = sum_{k<m} (m-k)/m * (1 + mean k)`, and the closed form follows from
Pascal's rule and `(n+1) C(n,j) = (j+1) C(n+1,j+1)`.
-/

namespace OMA.P480800

open Finset Polynomial OMA.S_mo_480800

theorem echoLaw_eq (m : ℕ) : echoLaw m = ∏ k : Fin m, (C ((k.val : ℚ) / m) +
    C (((m : ℚ) - k.val) / m) * X * echoLaw k.val) :=
  Nat.strongRecOn_eq _ m

theorem positiveLaw_eq (m : ℕ) : positiveLaw m = ∏ k : Fin m,
    (C (((k.val : ℚ) + 1) / (m + 1)) +
      C (((m : ℚ) - k.val) / (m + 1)) * X * positiveLaw k.val) :=
  Nat.strongRecOn_eq _ m

theorem echoLaw_range (m : ℕ) : echoLaw m = ∏ k ∈ range m, (C ((k : ℚ) / m) +
    C (((m : ℚ) - k) / m) * X * echoLaw k) :=
  (echoLaw_eq m).trans (Finset.prod_range fun k : ℕ => C ((k : ℚ) / m) +
    C (((m : ℚ) - k) / m) * X * echoLaw k).symm

theorem positiveLaw_range (m : ℕ) : positiveLaw m = ∏ k ∈ range m,
    (C (((k : ℚ) + 1) / (m + 1)) + C (((m : ℚ) - k) / (m + 1)) * X * positiveLaw k) :=
  (positiveLaw_eq m).trans (Finset.prod_range fun k : ℕ => C (((k : ℚ) + 1) / (m + 1)) +
    C (((m : ℚ) - k) / (m + 1)) * X * positiveLaw k).symm

theorem echoLaw_zero : echoLaw 0 = 1 := by
  rw [echoLaw_range]; simp

theorem echo_succ (n : ℕ) : echoLaw (n + 1) = X * (positiveLaw n).comp (X ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [echoLaw_range, Finset.prod_range_succ', positiveLaw_range n, Polynomial.prod_comp,
      mul_comm]
    congr 1
    · rw [echoLaw_zero]
      have h : ((n : ℚ) + 1) ≠ 0 := by positivity
      simp [div_self h]
    · apply Finset.prod_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
      simp only [add_comp, mul_comp, C_comp, X_comp]
      push_cast
      rw [show ((n : ℚ) + 1 - ((k : ℚ) + 1)) = n - k by ring]
      ring

theorem echo_one (n : ℕ) : (echoLaw n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [echoLaw_range, eval_prod]
    apply Finset.prod_eq_one
    intro k hk
    have hk' := mem_range.mp hk
    have hn : (n : ℚ) ≠ 0 := by
      have : 0 < n := by omega
      positivity
    have h : (k : ℚ) / n + ((n : ℚ) - k) / n = 1 := by
      rw [← add_div, add_sub_cancel, div_self hn]
    simp only [eval_add, eval_mul, eval_C, eval_X, ih k hk']
    rw [mul_one, mul_one]
    exact h

theorem factor_one {m k : ℕ} (hk : k < m) :
    (C ((k : ℚ) / m) + C (((m : ℚ) - k) / m) * X * echoLaw k).eval 1 = 1 := by
  have hn : (m : ℚ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  have h : (k : ℚ) / m + ((m : ℚ) - k) / m = 1 := by
    rw [← add_div, add_sub_cancel, div_self hn]
  simp only [eval_add, eval_mul, eval_C, eval_X, echo_one]
  rw [mul_one, mul_one]
  exact h

/-- Nonnegative coefficients. -/
def NN (p : ℚ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

theorem NN.mul {p q : ℚ[X]} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem NN.add {p q : ℚ[X]} (hp : NN p) (hq : NN q) : NN (p + q) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hp i) (hq i)

theorem NN_C {a : ℚ} (ha : 0 ≤ a) : NN (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact le_rfl

theorem NN_X : NN (X : ℚ[X]) := by
  intro i
  rw [coeff_X]
  split_ifs <;> norm_num

theorem NN_one : NN (1 : ℚ[X]) := by
  have h := NN_C (a := (1 : ℚ)) zero_le_one
  rwa [C_1] at h

theorem NN_prod {s : Finset ℕ} {f : ℕ → ℚ[X]} (h : ∀ k ∈ s, NN (f k)) :
    NN (∏ k ∈ s, f k) :=
  Finset.prod_induction f NN (fun _ _ => NN.mul) NN_one h

theorem echo_NN (n : ℕ) : NN (echoLaw n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [echoLaw_range]
    apply NN_prod
    intro k hk
    have hk' := mem_range.mp hk
    have h1 : (0 : ℚ) ≤ (k : ℚ) / n := by positivity
    have h2 : (0 : ℚ) ≤ ((n : ℚ) - k) / n :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk'.le)) (Nat.cast_nonneg n)
    exact (NN_C h1).add (((NN_C h2).mul NN_X).mul (ih k hk'))

theorem deriv_prod_eval (s : Finset ℕ) (f : ℕ → ℚ[X]) (h : ∀ k ∈ s, (f k).eval 1 = 1) :
    (derivative (∏ k ∈ s, f k)).eval 1 = ∑ k ∈ s, (derivative (f k)).eval 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul, eval_add, eval_mul,
      eval_mul, eval_prod, Finset.prod_eq_one (fun k hk => h k (mem_insert_of_mem hk)),
      h a (mem_insert_self a s), ih (fun k hk => h k (mem_insert_of_mem hk))]
    ring

theorem mean_rec (m : ℕ) : (derivative (echoLaw m)).eval 1 =
    ∑ k ∈ range m, ((m : ℚ) - k) / m * (1 + (derivative (echoLaw k)).eval 1) := by
  conv_lhs => rw [echoLaw_range m]
  rw [deriv_prod_eval _ _ (fun k hk => factor_one (mem_range.mp hk))]
  apply Finset.sum_congr rfl
  intro k _
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, eval_add, eval_mul,
    eval_C, eval_X, eval_zero, eval_one, echo_one]
  ring

def S (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), (n.choose j : ℚ) / (j + 1).factorial

def F (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), ((n + 1).choose (j + 1) : ℚ) / (j + 1).factorial

def G (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), ((n + 1).choose (j + 1) : ℚ) / j.factorial

theorem G_eq (n : ℕ) : G n = ((n : ℚ) + 1) * S n := by
  unfold G S
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := Nat.add_one_mul_choose_eq n j
  have h' : ((n : ℚ) + 1) * (n.choose j) = ((n + 1).choose (j + 1)) * ((j : ℚ) + 1) := by
    exact_mod_cast h
  rw [Nat.factorial_succ, ← mul_div_assoc, h']
  have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((j : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem G_succ (n : ℕ) : G (n + 1) = G n + 1 + F n := by
  have h1 : G (n + 1) = ∑ j ∈ range (n + 1 + 1), ((n + 1).choose j : ℚ) / j.factorial +
      ∑ j ∈ range (n + 1 + 1), ((n + 1).choose (j + 1) : ℚ) / j.factorial := by
    unfold G
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.choose_succ_succ' (n + 1) j, Nat.cast_add, add_div]
  have h2 : ∑ j ∈ range (n + 1 + 1), ((n + 1).choose j : ℚ) / j.factorial = 1 + F n := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.factorial_zero]
    unfold F
    simp only [Nat.cast_one, div_one]
    ring
  have h3 : ∑ j ∈ range (n + 1 + 1), ((n + 1).choose (j + 1) : ℚ) / j.factorial = G n := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_div, add_zero]
    rfl
  rw [h1, h2, h3]
  ring

theorem F_eq (n : ℕ) : F n = ∑ i ∈ range (n + 1), S i := by
  induction n with
  | zero => simp [F, S]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : F (n + 1) =
        ∑ j ∈ range (n + 1 + 1), ((n + 1).choose j : ℚ) / (j + 1).factorial +
        ∑ j ∈ range (n + 1 + 1), ((n + 1).choose (j + 1) : ℚ) / (j + 1).factorial := by
      unfold F
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ' (n + 1) j, Nat.cast_add, add_div]
    have h3 : ∑ j ∈ range (n + 1 + 1), ((n + 1).choose (j + 1) : ℚ) / (j + 1).factorial
        = F n := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_div, add_zero]
      rfl
    rw [h1, h3]
    unfold S
    ring

theorem T_eq (n : ℕ) : ∑ k ∈ range n, ((n : ℚ) - k) * S k = ((n : ℚ) + 1) * (S n - 1) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have h : ∑ k ∈ range (n + 1), (((n + 1 : ℕ) : ℚ) - k) * S k =
        (∑ k ∈ range n, ((n : ℚ) - k) * S k + ((n : ℚ) - n) * S n) +
          ∑ k ∈ range (n + 1), S k := by
      rw [← Finset.sum_range_succ (fun k : ℕ => ((n : ℚ) - k) * S k) n,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    rw [h, ih, ← F_eq]
    have hG := G_succ n
    rw [G_eq, G_eq] at hG
    push_cast at hG ⊢
    linear_combination (-1 : ℚ) * hG

theorem mean_eq (n : ℕ) : (derivative (echoLaw n)).eval 1 = meanAnswer n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [echoLaw_zero]; simp [meanAnswer]
    | succ n =>
      rw [mean_rec, Finset.sum_range_succ']
      have h1 : ∀ k ∈ range n, (((n + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ)) / ((n + 1 : ℕ) : ℚ) *
          (1 + (derivative (echoLaw (k + 1))).eval 1) =
          2 / ((n : ℚ) + 1) * (((n : ℚ) - k) * S k) := by
        intro k hk
        rw [ih (k + 1) (by have := mem_range.mp hk; omega)]
        show _ * (1 + (2 * S k - 1)) = _
        push_cast
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, T_eq n, ih 0 (by omega)]
      show _ = 2 * S n - 1
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      simp only [meanAnswer]
      push_cast
      field_simp
      ring

theorem cum_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    cumulative (echoLaw n) a ≤ cumulative (echoLaw n) b := by
  unfold cumulative
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [mem_range] at *
    omega
  · intro i _ _
    exact echo_NN n i

theorem cum_top (n : ℕ) {a : ℕ} (h : (echoLaw n).natDegree ≤ a) :
    cumulative (echoLaw n) a = 1 := by
  have h1 := eval_eq_sum_range' (p := echoLaw n) (n := a + 1) (by omega) 1
  rw [echo_one] at h1
  unfold cumulative
  simpa using h1.symm

theorem median_part (n : ℕ) :
    1 / 2 ≤ cumulative (echoLaw n) (medianAnswer (echoLaw n)) ∧
      ∀ j < medianAnswer (echoLaw n), cumulative (echoLaw n) j < 1 / 2 := by
  have hm : medianAnswer (echoLaw n) = ((range ((echoLaw n).natDegree + 1)).filter
      fun m => cumulative (echoLaw n) m < 1 / 2).card := rfl
  generalize medianAnswer (echoLaw n) = m at hm ⊢
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : range (m + 1) ⊆ (range ((echoLaw n).natDegree + 1)).filter
        fun m => cumulative (echoLaw n) m < 1 / 2 := by
      intro i hi
      have hi' := mem_range.mp hi
      have hci : cumulative (echoLaw n) i < 1 / 2 :=
        lt_of_le_of_lt (cum_mono n (by omega)) hlt
      rw [mem_filter, mem_range]
      refine ⟨?_, hci⟩
      by_contra hd
      have h1 := cum_top n (a := i) (by omega)
      rw [h1] at hci
      norm_num at hci
    have hc := Finset.card_le_card hsub
    rw [card_range, ← hm] at hc
    omega
  · intro j hj
    by_contra hge
    rw [not_lt] at hge
    have hsub : ((range ((echoLaw n).natDegree + 1)).filter
        fun m => cumulative (echoLaw n) m < 1 / 2) ⊆ range j := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_range]
      by_contra hij
      have := cum_mono n (show j ≤ i by omega)
      linarith [hi.2]
    have hc := Finset.card_le_card hsub
    rw [card_range, ← hm] at hc
    omega

theorem mode_part (n m : ℕ) : m ∈ modeAnswers (echoLaw n) ↔
    ∀ j : ℕ, (echoLaw n).coeff j ≤ (echoLaw n).coeff m := by
  unfold modeAnswers
  rw [mem_filter, mem_support_iff]
  constructor
  · rintro ⟨_, h⟩ j
    by_cases hj : (echoLaw n).coeff j = 0
    · rw [hj]
      exact echo_NN n m
    · exact h j (mem_support_iff.mpr hj)
  · intro h
    refine ⟨?_, fun j _ => h j⟩
    intro h0
    have hz : echoLaw n = 0 := by
      ext j
      rw [coeff_zero]
      exact le_antisymm (h0 ▸ h j) (echo_NN n j)
    have h1 := echo_one n
    rw [hz] at h1
    simp at h1

end OMA.P480800

open OMA.S_mo_480800 OMA.P480800 in
theorem OMA.solution : type_of% @OMA.S_mo_480800.main := by
  intro n
  have h1 : echoLaw n = answerLaw n := by
    cases n with
    | zero => rw [echoLaw_zero]; rfl
    | succ n => rw [echo_succ]; rfl
  refine ⟨h1, mean_eq n, ?_, ?_⟩
  · rw [← h1]
    exact median_part n
  · intro m
    rw [← h1]
    exact mode_part n m
