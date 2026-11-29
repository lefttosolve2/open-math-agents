import OMAStatements.S_oeis_a081278

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem a081278_pascal (g : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1 + 1), (n + 1).choose k * g k
      = ∑ k ∈ Finset.range (n + 1), n.choose k * g k
        + ∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1) := by
  have h := Finset.sum_choose_succ_mul (R := ℕ) (fun i (_ : ℕ) => g i) n
  first
    | exact h
    | simpa using h
    | (rw [Finset.sum_range_succ' (fun k => (n + 1).choose k * g k) (n + 1)]
       simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib,
         Nat.choose_zero_right, one_mul]
       have h2 : ∑ k ∈ Finset.range (n + 1), n.choose k * g k
           = ∑ k ∈ Finset.range (n + 1), n.choose (k + 1) * g (k + 1) + g 0 := by
         rw [Finset.sum_range_succ' (fun k => n.choose k * g k) n,
           Finset.sum_range_succ (fun k => n.choose (k + 1) * g (k + 1)) n]
         simp [Nat.choose_succ_self]
       rw [h2]
       ring)

theorem a081278_gen (n : ℕ) : ∀ x y z : ℕ,
    9 * ∑ k ∈ Finset.range (n + 1), n.choose k * (2 ^ k * (x * k ^ 2 + y * k + z))
      = (x * (4 * n ^ 2 + 2 * n) + y * (6 * n) + 9 * z) * 3 ^ n := by
  induction n with
  | zero =>
    intro x y z
    simp [Finset.sum_range_succ]
  | succ n ih =>
    intro x y z
    have hp : ∑ k ∈ Finset.range (n + 1 + 1), (n + 1).choose k
          * (2 ^ k * (x * k ^ 2 + y * k + z))
        = ∑ k ∈ Finset.range (n + 1), n.choose k * (2 ^ k * (x * k ^ 2 + y * k + z))
          + ∑ k ∈ Finset.range (n + 1), n.choose k
            * (2 ^ (k + 1) * (x * (k + 1) ^ 2 + y * (k + 1) + z)) :=
      a081278_pascal (fun k : ℕ => 2 ^ k * (x * k ^ 2 + y * k + z)) n
    rw [hp, ← Finset.sum_add_distrib]
    have e : ∑ k ∈ Finset.range (n + 1), (n.choose k * (2 ^ k * (x * k ^ 2 + y * k + z))
          + n.choose k * (2 ^ (k + 1) * (x * (k + 1) ^ 2 + y * (k + 1) + z)))
        = ∑ k ∈ Finset.range (n + 1), n.choose k * (2 ^ k * ((3 * x) * k ^ 2
            + (3 * y + 4 * x) * k + (3 * z + 2 * x + 2 * y))) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [e, ih (3 * x) (3 * y + 4 * x) (3 * z + 2 * x + 2 * y)]
    ring

theorem a081278_term (k : ℕ) :
    4 * (2 ^ k * (k + 1) * (k + 4) / 4) = 2 ^ k * (1 * k ^ 2 + 5 * k + 4) := by
  have d : 4 ∣ 2 ^ k * (k + 1) * (k + 4) := by
    rcases k with _ | _ | m
    · norm_num
    · norm_num
    · have h4 : 4 ∣ 2 ^ (m + 1 + 1) := ⟨2 ^ m, by ring⟩
      exact (Dvd.dvd.mul_right h4 _).mul_right _
  rw [Nat.mul_div_cancel' d]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  have h := a081278_gen n 1 5 4
  have e : 4 * OMA.S_oeis_a081278.a n
      = ∑ k ∈ Finset.range (n + 1), n.choose k * (2 ^ k * (1 * k ^ 2 + 5 * k + 4)) := by
    unfold OMA.S_oeis_a081278.a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← a081278_term k]
    ring
  rw [← e] at h
  have h4 : 4 * (9 * OMA.S_oeis_a081278.a n) = 4 * ((n ^ 2 + 8 * n + 9) * 3 ^ n) := by
    rw [show 4 * (9 * OMA.S_oeis_a081278.a n) = 9 * (4 * OMA.S_oeis_a081278.a n) by ring, h]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) h4
