import OMAStatements.S_arxiv_2006_13083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  by_cases hj : 0 ≤ j
  swap
  · refine ⟨0, 0, fun n _ => ?_⟩
    unfold OMA.S_arxiv_2006_13083.integerCoeff
    rw [if_neg hj]
    simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = j.toNat := ⟨_, rfl⟩
  have hint : ∀ n : ℕ, OMA.S_arxiv_2006_13083.integerCoeff (f ^ n) j = (f ^ n).coeff m := by
    intro n
    unfold OMA.S_arxiv_2006_13083.integerCoeff
    rw [if_pos hj, hm]
  rcases hf with h0 | h1
  · obtain ⟨g, hg⟩ : Polynomial.X ∣ f := Polynomial.X_dvd_iff.2 h0
    refine ⟨0, m + 1, ?_⟩
    intro n hn
    rw [hint, hg, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    simp
  · obtain ⟨g, hg⟩ : Polynomial.X ∣ f - 1 := by
      rw [Polynomial.X_dvd_iff]
      simp [h1]
    have hfe : f = Polynomial.X * g + 1 := by rw [← hg]; ring
    obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℤ, ∀ i, c i = ((Polynomial.X * g) ^ i).coeff m :=
      ⟨_, fun _ => rfl⟩
    have hc : ∀ i, m < i → c i = 0 := by
      intro i hi
      rw [hcdef, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    have hcoeff : ∀ n, m ≤ n →
        (f ^ n).coeff m = ∑ i ∈ Finset.range (m + 1), c i * (n.choose i : ℤ) := by
      intro n hn
      rw [hfe, add_pow, Polynomial.finset_sum_coeff]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          ((Polynomial.X * g) ^ i * 1 ^ (n - i) * (n.choose i : Polynomial ℤ)).coeff m =
            c i * (n.choose i : ℤ) := by
        intro i _
        rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, hcdef]
      rw [Finset.sum_congr rfl hterm]
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      have hmi : m < i := by
        rw [Finset.mem_range] at hi
        omega
      rw [hc i hmi, zero_mul]
    refine ⟨∑ i ∈ Finset.range (m + 1),
      Polynomial.C ((c i : ℚ) / (i.factorial : ℚ)) * descPochhammer ℚ i, m, ?_⟩
    intro n hn
    rw [hint, hcoeff n hn, Polynomial.eval_finset_sum, Int.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hfac : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    field_simp
