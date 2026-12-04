import OMAReductions.R_oeis_a242222_R1

-- Target from reductions/oeis-a242222.R1.lean (Apache-2.0).

private theorem invertCounts {F G : ℕ → ℝ} (h : ∀ n > 0, ∑ d ∈ n.divisors, F d = G n)
    {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * G (n / d) = F n := by
  rw [← Nat.sum_divisorsAntidiagonal (fun d k ↦ (ArithmeticFunction.moebius d : ℝ) * G k)]
  exact ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h n hn

open scoped Classical

-- Group the sample by multiplicative order before applying inversion.
private theorem invertSample {p n : ℕ} (hn : 0 < n) (Q : Finset ℕ) (f : ℕ → ZMod p) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      ((Q.filter fun q ↦ f q ^ (n / d) = 1).card : ℝ) =
    ((Q.filter fun q ↦ IsPrimitiveRoot (f q) n).card : ℝ) := by
  apply invertCounts (F := fun i ↦ ((Q.filter fun q ↦ IsPrimitiveRoot (f q) i).card : ℝ))
    (G := fun i ↦ ((Q.filter fun q ↦ f q ^ i = 1).card : ℝ)) _ hn
  intro k hk
  have divtest (q : ℕ) : orderOf (f q) ∈ k.divisors ↔ f q ^ k = 1 :=
    Nat.mem_divisors.trans ((and_iff_left hk.ne').trans orderOf_dvd_iff_pow_eq_one)
  exact_mod_cast (by
    simpa only [IsPrimitiveRoot.iff_orderOf, divtest] using
        Finset.sum_card_fiberwise_eq_card_filter Q k.divisors (fun q ↦ orderOf (f q)) :
    ∑ d ∈ k.divisors, (Q.filter fun q ↦ IsPrimitiveRoot (f q) d).card =
      (Q.filter fun q ↦ f q ^ k = 1).card)

-- The divisor sum of the totient is the identity function.
private theorem invertDensity {n : ℕ} (hn : 0 < n) (a : ℝ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (a / d) =
      a * n.totient / n := by
  have h := invertCounts (F := fun i ↦ (i.totient : ℝ)) (G := fun i ↦ (i : ℝ))
    (fun k _ ↦ by exact_mod_cast Nat.sum_totient k) hn
  calc
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (↑(n / d) : ℝ) * (a / n) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd']
      field_simp
    _ = _ := by rw [← Finset.sum_mul, h]; ring

theorem OMA.solution : OMA.R_oeis_a242222_R1.H2 := by
  intro p hp Q f
  dsimp only
  have hn : 0 < p - 1 := by have := hp.one_lt; omega
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, invertSample hn, invertDensity hn]
  ring
