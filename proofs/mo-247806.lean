import OMAStatements.S_mo_247806

theorem OMA.solution : type_of% @OMA.S_mo_247806.main := by
  classical
  intro s hs
  let f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s
  let C : Set ℕ := {n | 1 < n ∧ ¬ n.Prime}
  let P : Set ℕ := {n | n.Prime}
  have hf : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  change 1 + (∑' n : C, f n) + (∑' n : P, f n) = ∑' n, f n
  rw [tsum_subtype C f, tsum_subtype P f]
  have h := ((hasSum_ite_eq (1 : ℕ) (1 : ℂ)).add (hf.indicator C).hasSum).add
    (hf.indicator P).hasSum
  rw [← h.tsum_eq]
  apply tsum_congr
  intro n
  rcases n with _ | n
  · simp [C, P, f, Set.indicator, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
  rcases n with _ | n
  · simp [C, P, f, Set.indicator, Nat.not_prime_one]
  have hgt : 1 < n + 2 := by omega
  by_cases hp : (n + 2).Prime <;> simp [C, P, Set.indicator, hp, hgt, Nat.add_assoc]
