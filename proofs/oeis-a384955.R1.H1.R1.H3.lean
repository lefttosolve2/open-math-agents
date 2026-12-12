import OMAReductions.R_oeis_a384955_R1_H1_R1

-- Step oeis-a384955.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a384955.R1.H1.R1
-- Credit: @manolosake
-- H3 := ∀ m : ℕ, 4 * (a m).factorization 5 +       (Nat.digits 5 (Nat.digits 10 m).sum).sum =     ((Nat.digits 10 m).map (fun d => (Nat.digits 5 d).sum)).sum

open OMA.S_oeis_a384955

-- Legendre's formula without truncated subtraction.
private lemma leg (p n : ℕ) (hp : p.Prime) :
    (p-1) * n.factorial.factorization p + (Nat.digits p n).sum = n := by
  rw [Nat.sub_one_mul_factorization_factorial hp]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

-- Keep the divisibility and valuation of the denominator together.
private lemma denom (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    let D := (ds.map Nat.factorial).prod
    D ∣ ds.sum.factorial ∧
      (p-1) * D.factorization p + (ds.map (fun d => (Nat.digits p d).sum)).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons x ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at *
    have hn := (Nat.pos_of_dvd_of_pos ih.1 (Nat.factorial_pos ds.sum)).ne'
    constructor
    · exact (Nat.mul_dvd_mul_left x.factorial ih.1).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add x ds.sum)
    · rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hn, Finsupp.add_apply, Nat.mul_add]
      have h := leg p x hp
      have h' := ih.2
      omega

private lemma valuation (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    (p-1) * (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization p +
      (Nat.digits p ds.sum).sum = (ds.map (fun d => (Nat.digits p d).sum)).sum := by
  obtain ⟨hd, hv⟩ := denom p hp ds
  have hn := (Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos ds.sum)).ne'
  have eq := Nat.div_mul_cancel hd
  have hq := left_ne_zero_of_mul (show ds.sum.factorial / (ds.map Nat.factorial).prod * (ds.map Nat.factorial).prod ≠ 0 by rw [eq]; exact Nat.factorial_ne_zero _)
  have he := congrArg (fun x : ℕ => x.factorization p) eq
  rw [Nat.factorization_mul hq hn, Finsupp.add_apply] at he
  have h := leg p ds.sum hp
  rw [← he, Nat.mul_add] at h
  omega

theorem OMA.solution : OMA.R_oeis_a384955_R1_H1_R1.H3 := by
  intro m
  simpa [a] using valuation 5 (by decide) (Nat.digits 10 m)
