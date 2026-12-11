import OMAStatements.S_oeis_a386311

namespace OMA.R_oeis_a386311_R1

open OMA.S_oeis_a386311

private theorem pr_succ (m : ℕ) : pr (m + 1) = Nat.nth Nat.Prime m := by
  simp [pr]

private theorem pr_succ_prime (m : ℕ) : (pr (m + 1)).Prime := by
  rw [pr_succ]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m

private theorem pr_succ_lt (m : ℕ) : pr (m + 1) < pr (m + 2) := by
  rw [show m + 2 = (m + 1) + 1 by omega, pr_succ, pr_succ]
  exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self m)

private theorem pr_next_le {m p : ℕ} (hp : p.Prime) (hlt : pr (m + 1) < p) :
    pr (m + 2) ≤ p := by
  by_contra! h
  rw [show m + 2 = (m + 1) + 1 by omega, pr_succ] at h
  rw [pr_succ] at hlt
  exact (not_le_of_gt hlt) (Nat.le_nth_of_lt_nth_succ h hp)

private theorem prime_gap_nonzero {k : ℕ} (hk : 1 ≤ k) : pr (k + 1) - pr k ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact Nat.sub_ne_zero_of_lt (pr_succ_lt m)

private theorem prime_sum_nonzero (k : ℕ) : pr (k + 1) + pr k ≠ 0 := by
  have hp := (pr_succ_prime k).pos
  omega

private theorem product_quotient (m : ℕ) :
    A352743 m =
      ((∏ k ∈ Finset.Icc 1 m, (pr (k + 1) + pr k) : ℕ) : ℚ) /
        ((∏ k ∈ Finset.Icc 1 m, (pr (k + 1) - pr k) : ℕ) : ℚ) := by
  rw [A352743, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
  rw [Nat.cast_add, Nat.cast_sub (pr_succ_lt j).le]

private theorem product_integral_iff (m : ℕ) :
    (∃ b : ℕ, (b : ℚ) = A352743 m) ↔
      ∀ q : ℕ, q.Prime →
        (∑ k ∈ Finset.Icc 1 m, (pr (k + 1) - pr k).factorization q) ≤
          ∑ k ∈ Finset.Icc 1 m, (pr (k + 1) + pr k).factorization q := by
  let N := ∏ k ∈ Finset.Icc 1 m, (pr (k + 1) + pr k)
  let D := ∏ k ∈ Finset.Icc 1 m, (pr (k + 1) - pr k)
  have hN (k) (_ : k ∈ Finset.Icc 1 m) := prime_sum_nonzero k
  have hD (k) (hk : k ∈ Finset.Icc 1 m) := prime_gap_nonzero (Finset.mem_Icc.mp hk).1
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr hN
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr hD
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  rw [product_quotient]
  change (∃ b : ℕ, (b : ℚ) = (N : ℚ) / D) ↔ _
  have hdvd : (∃ b : ℕ, (b : ℚ) = (N : ℚ) / D) ↔ D ∣ N := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      have he : (N : ℚ) = (D : ℚ) * b := by
        rw [mul_comm]
        exact ((eq_div_iff hDq).mp hb).symm
      exact_mod_cast he
    · intro h
      exact ⟨N / D, Nat.cast_div_charZero h⟩
  rw [hdvd, ← Nat.factorization_le_iff_dvd hD0 hN0]
  constructor
  · intro h q _
    simpa [D, N, Nat.factorization_prod_apply hD, Nat.factorization_prod_apply hN] using h q
  · intro h q
    by_cases hp : q.Prime
    · simpa [D, N, Nat.factorization_prod_apply hD, Nat.factorization_prod_apply hN] using h q hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem product_succ (m : ℕ) :
    A352743 (m + 1) = A352743 m *
      (((pr (m + 2) : ℚ) + pr (m + 1)) / ((pr (m + 2) : ℚ) - pr (m + 1))) := by
  exact Finset.prod_Icc_succ_top (Nat.succ_pos m) _

private theorem step_at_next_prime (m b c : ℕ)
    (hc : (c : ℚ) = (b : ℚ) *
      (((pr (m + 2) : ℚ) + pr (m + 1)) / ((pr (m + 2) : ℚ) - pr (m + 1)))) :
    step (pr (m + 1), b) = (pr (m + 2), c) := by
  let d := pr (m + 2) - pr (m + 1)
  let s := pr (m + 2) + pr (m + 1)
  have hd : 0 < d := Nat.sub_pos_of_lt (pr_succ_lt m)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : b * s = d * c := by
    rw [← Nat.cast_sub (pr_succ_lt m).le, ← Nat.cast_add] at hc
    change (c : ℚ) = b * ((s : ℚ) / d) at hc
    rw [← mul_div_assoc] at hc
    have h : ((b : ℚ) * s) = (d : ℚ) * c := by
      rw [mul_comm (d : ℚ)]
      exact ((eq_div_iff hdq).mp hc).symm
    exact_mod_cast h
  have hleast : IsLeast
      {p : ℕ | p.Prime ∧ pr (m + 1) < p ∧
        (p - pr (m + 1)) ∣ b * (p + pr (m + 1))} (pr (m + 2)) := by
    refine ⟨⟨pr_succ_prime (m + 1), pr_succ_lt m, ⟨c, he⟩⟩, ?_⟩
    intro p hp
    exact pr_next_le hp.1 hp.2.1
  unfold step
  dsimp only
  rw [hleast.csInf_eq]
  change (pr (m + 2), b * s / d) = (pr (m + 2), c)
  rw [he, Nat.mul_div_cancel_left c hd]

/-- The total 2-adic valuation in each prefix of prime gaps is covered by the prime sums. -/
def H1 : Prop :=
  ∀ m : ℕ,
    (∑ k ∈ Finset.Icc 1 m, (pr (k + 1) - pr k).factorization 2) ≤
      ∑ k ∈ Finset.Icc 1 m, (pr (k + 1) + pr k).factorization 2

/-- The same valuation inequality at every odd prime. -/
def H2 : Prop :=
  ∀ m q : ℕ, q.Prime → q ≠ 2 →
    (∑ k ∈ Finset.Icc 1 m, (pr (k + 1) - pr k).factorization q) ≤
      ∑ k ∈ Finset.Icc 1 m, (pr (k + 1) + pr k).factorization q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386311.main := by
  intro h1 h2
  have hi (m : ℕ) : ∃ b : ℕ, (b : ℚ) = A352743 m := by
    apply (product_integral_iff m).2
    intro q hq
    by_cases h : q = 2
    · subst q
      exact h1 m
    · exact h2 m q hq h
  intro m
  induction m with
  | zero =>
    simp [f, pr, Nat.nth_prime_zero_eq_two, A352743]
  | succ m ih =>
    obtain ⟨c, hc⟩ := hi (m + 1)
    have hfc : f m = (pr (m + 1), (f m).2) := Prod.ext ih.1 rfl
    rw [f, hfc, step_at_next_prime m (f m).2 c (by rw [hc, ih.2, product_succ])]
    exact ⟨rfl, hc⟩

theorem converse : (type_of% @OMA.S_oeis_a386311.main) → H1 ∧ H2 := by
  intro h
  constructor
  · intro m
    exact (product_integral_iff m).1 ⟨(f m).2, (h m).2⟩ 2 Nat.prime_two
  · intro m q hq _
    exact (product_integral_iff m).1 ⟨(f m).2, (h m).2⟩ q hq

end OMA.R_oeis_a386311_R1
