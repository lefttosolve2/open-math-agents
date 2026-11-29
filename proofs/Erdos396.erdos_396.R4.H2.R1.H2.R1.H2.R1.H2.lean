import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1

open Finset

namespace OMABanachA6de

/-- For every `k` there is a nonzero `Q` (a product of distinct primes) with `k * φ(Q) ≤ Q`,
because the sum of prime reciprocals diverges and `1 - 1/p ≤ exp (-1/p)`. -/
theorem totient_small (k : ℕ) : ∃ Q : ℕ, Q ≠ 0 ∧ k * Q.totient ≤ Q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_ne_zero, by simp⟩
  have key : ∀ u : Finset Nat.Primes, ((∏ p ∈ u, (p : ℕ)).totient : ℝ) ≤
      ((∏ p ∈ u, (p : ℕ) : ℕ) : ℝ) * Real.exp (-∑ p ∈ u, (1 / ((p : ℕ) : ℝ))) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      rw [Finset.prod_insert hq, Finset.sum_insert hq]
      have hcop : Nat.Coprime (q : ℕ) (∏ p ∈ s, (p : ℕ)) := by
        apply Nat.Coprime.prod_right
        intro p hp
        rw [Nat.coprime_primes q.2 p.2]
        intro h
        exact hq (by rwa [show q = p from Subtype.ext h])
      rw [Nat.totient_mul hcop, Nat.totient_prime q.2, Nat.cast_mul, Nat.cast_mul, neg_add,
        Real.exp_add]
      have hq1 : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
      have h1 : (((q : ℕ) - 1 : ℕ) : ℝ) ≤ ((q : ℕ) : ℝ) * Real.exp (-(1 / ((q : ℕ) : ℝ))) := by
        rw [Nat.cast_sub q.2.one_lt.le, Nat.cast_one]
        have hx := Real.add_one_le_exp (-(1 / ((q : ℕ) : ℝ)))
        have e : ((q : ℕ) : ℝ) * (-(1 / ((q : ℕ) : ℝ)) + 1) = ((q : ℕ) : ℝ) - 1 := by
          field_simp
          ring
        rw [← e]
        exact mul_le_mul_of_nonneg_left hx (by linarith)
      calc (((q : ℕ) - 1 : ℕ) : ℝ) * ((∏ p ∈ s, (p : ℕ)).totient : ℝ)
          ≤ (((q : ℕ) : ℝ) * Real.exp (-(1 / ((q : ℕ) : ℝ)))) *
              (((∏ p ∈ s, (p : ℕ) : ℕ) : ℝ) * Real.exp (-∑ p ∈ s, (1 / ((p : ℕ) : ℝ)))) :=
            mul_le_mul h1 ih (by positivity) (by positivity)
        _ = ((q : ℕ) : ℝ) * ((∏ p ∈ s, (p : ℕ) : ℕ) : ℝ) *
              (Real.exp (-(1 / ((q : ℕ) : ℝ))) * Real.exp (-∑ p ∈ s, (1 / ((p : ℕ) : ℝ)))) := by
            ring
  obtain ⟨u, hu⟩ : ∃ u : Finset Nat.Primes, Real.log k < ∑ p ∈ u, (1 / ((p : ℕ) : ℝ)) := by
    by_contra h
    push Not at h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  refine ⟨∏ p ∈ u, (p : ℕ), Finset.prod_ne_zero_iff.mpr (fun p _ => p.2.ne_zero), ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ := key u
  have hexp : Real.exp (-∑ p ∈ u, (1 / ((p : ℕ) : ℝ))) ≤ 1 / (k : ℝ) := by
    rw [one_div, ← Real.exp_log hk', ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hR : (k : ℝ) * ((∏ p ∈ u, (p : ℕ)).totient : ℝ) ≤ ((∏ p ∈ u, (p : ℕ) : ℕ) : ℝ) := by
    calc (k : ℝ) * ((∏ p ∈ u, (p : ℕ)).totient : ℝ)
        ≤ k * (((∏ p ∈ u, (p : ℕ) : ℕ) : ℝ) * Real.exp (-∑ p ∈ u, (1 / ((p : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hQ hk'.le
      _ ≤ k * (((∏ p ∈ u, (p : ℕ) : ℕ) : ℝ) * (1 / (k : ℝ))) := by gcongr
      _ = ((∏ p ∈ u, (p : ℕ) : ℕ) : ℝ) := by field_simp
  exact_mod_cast hR

end OMABanachA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro k
  obtain ⟨Q, hQ, hkQ⟩ := OMABanachA6de.totient_small (2 * k)
  refine ⟨2 * (k * (Q + 1) + Q), fun a n hn => ?_⟩
  refine ⟨(Finset.range (Q + 1)) ∪ (Finset.Ico (a + 1) (a + 1 + n)).filter (fun b => Q.Coprime b),
    ?_, ?_⟩
  · have h1 := Nat.Ico_filter_coprime_le (a + 1) n hQ
    have h2 := Finset.card_union_le (Finset.range (Q + 1))
      ((Finset.Ico (a + 1) (a + 1 + n)).filter (fun b => Q.Coprime b))
    rw [Finset.card_range] at h2
    have h3 : 2 * k * Q.totient * (n / Q) ≤ Q * (n / Q) := Nat.mul_le_mul_right _ hkQ
    have h4 : Q * (n / Q) ≤ n := Nat.mul_div_le n Q
    have h5 : k * (Finset.range (Q + 1) ∪
        (Finset.Ico (a + 1) (a + 1 + n)).filter (fun b => Q.Coprime b)).card ≤
        k * (Q + 1 + Q.totient * (n / Q + 1)) :=
      Nat.mul_le_mul_left _ (h2.trans (Nat.add_le_add_left h1 _))
    have e : k * (Q + 1 + Q.totient * (n / Q + 1)) =
        k * (Q + 1) + k * Q.totient * (n / Q) + k * Q.totient := by ring
    rw [e] at h5
    have e2 : 2 * k * Q.totient * (n / Q) = 2 * (k * Q.totient * (n / Q)) := by ring
    rw [e2] at h3
    have e3 : 2 * k * Q.totient = 2 * (k * Q.totient) := by ring
    rw [e3] at hkQ
    omega
  · intro p hp hpp
    rw [Set.mem_Ioc] at hp
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    by_cases hpQ : p ≤ Q
    · left
      omega
    · right
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (Nat.coprime_of_lt_prime hQ (by omega) hpp).symm
