import OMAStatements.S_oeis_a268759
import Mathlib

open OMA.S_oeis_a268759

noncomputable def sv (n i : ℕ) : ℝ := Real.sqrt (((i+1 : ℕ) : ℝ) * (n-i : ℕ)) / 2

lemma band (n : ℕ) : ∀ p (i j : Fin (n+1)), i.val + p < j.val → (spinX n ^ p) i j = 0 := by
  intro p
  induction p with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne]
    intro e; subst e; omega
  | succ p ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h1 : l.val + 1 = j.val
    · rw [ih i l (by omega), zero_mul]
    by_cases h2 : j.val + 1 = l.val
    · rw [ih i l (by omega), zero_mul]
    · have : spinX n l j = 0 := by
        unfold spinX; rw [if_neg h1, if_neg h2]
      rw [this, mul_zero]

lemma entry (n : ℕ) : ∀ p (i j : Fin (n+1)), j.val = i.val + p →
    (spinX n ^ p) i j = ∏ t ∈ Finset.range p, sv n (i.val + t) := by
  intro p
  induction p with
  | zero =>
    intro i j h
    have : i = j := Fin.ext (by omega)
    subst this
    simp
  | succ p ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply, Finset.prod_range_succ]
    let m : Fin (n+1) := ⟨i.val + p, by omega⟩
    rw [Finset.sum_eq_single m]
    · rw [ih i m rfl]
      congr 1
      unfold spinX sv
      rw [if_pos (by simp [m]; omega)]
    · intro l _ hl
      by_cases h1 : l.val + 1 = j.val
      · exact absurd (Fin.ext (by simp [m]; omega)) hl
      by_cases h2 : j.val + 1 = l.val
      · rw [band n p i l (by omega), zero_mul]
      · have : spinX n l j = 0 := by
          unfold spinX; rw [if_neg h1, if_neg h2]
        rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma sqrt_prod (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Real.sqrt_mul (hf a)]

theorem OMA.solution : type_of% @OMA.S_oeis_a268759.main := by
  intro n p k h
  rw [entry n p ⟨k, by omega⟩ ⟨k+p, by omega⟩ rfl]
  simp only []
  unfold sv
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    sqrt_prod _ _ (fun i => by positivity)]
  have key : (∏ t ∈ Finset.range p, (((k + t + 1 : ℕ) : ℝ) * ((n - (k + t) : ℕ) : ℝ))) =
      ((p.factorial : ℝ)) ^ 2 * (((k+p).choose p : ℝ) * ((n-k).choose p : ℝ)) := by
    rw [Finset.prod_mul_distrib]
    have e1 : (∏ t ∈ Finset.range p, ((k + t + 1 : ℕ) : ℝ)) = ((k+1).ascFactorial p : ℕ) := by
      rw [Nat.ascFactorial_eq_prod_range]; push_cast
      apply Finset.prod_congr rfl; intro t _; ring
    have e2 : (∏ t ∈ Finset.range p, ((n - (k + t) : ℕ) : ℝ)) = ((n-k).descFactorial p : ℕ) := by
      rw [Nat.descFactorial_eq_prod_range]; push_cast
      apply Finset.prod_congr rfl; intro t _; congr 1; omega
    rw [e1, e2, Nat.ascFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  rw [key, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring
