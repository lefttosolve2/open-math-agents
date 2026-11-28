import OMAStatements.S_mo_413272

open OMA.S_mo_413272

private lemma primeCounting_zero : Nat.primeCounting 0 = 0 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.not_prime_zero]

private lemma primeCounting_mono : Monotone Nat.primeCounting :=
  Nat.monotone_primeCounting

private def piStarDiff (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1),
    Nat.primeCounting k * (Nat.primeCounting (m + 1 - k) - Nat.primeCounting (m - k))

private lemma piStar_succ (m : ℕ) : piStar m + piStarDiff m = piStar (m + 1) := by
  unfold piStar piStarDiff
  conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, primeCounting_zero, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add]
  congr 1
  have hle : Nat.primeCounting (m - k) ≤ Nat.primeCounting (m + 1 - k) :=
    primeCounting_mono (by omega)
  exact Nat.add_sub_of_le hle

private lemma piStarDiff_le_succ (m : ℕ) : piStarDiff m ≤ piStarDiff (m + 1) := by
  unfold piStarDiff
  conv_rhs => rw [Finset.sum_range_succ', primeCounting_zero, zero_mul, add_zero]
  refine Finset.sum_le_sum fun k _ => ?_
  have hsub1 : m + 1 + 1 - (k + 1) = m + 1 - k := by omega
  have hsub2 : m + 1 - (k + 1) = m - k := by omega
  rw [hsub1, hsub2]
  exact Nat.mul_le_mul_right _ (primeCounting_mono (Nat.le_succ k))

private lemma piStarDiff_mono : Monotone piStarDiff :=
  monotone_nat_of_le_succ piStarDiff_le_succ

private lemma piStar_support_ge {μ x : ℕ} (h : μ ≤ x) :
    (piStar μ : ℤ) + (piStarDiff μ : ℤ) * ((x : ℤ) - (μ : ℤ)) ≤ (piStar x : ℤ) := by
  induction x, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : (piStar k : ℤ) + (piStarDiff k : ℤ) = (piStar (k + 1) : ℤ) := by
      exact_mod_cast piStar_succ k
    have hd : (piStarDiff μ : ℤ) ≤ (piStarDiff k : ℤ) := by
      exact_mod_cast piStarDiff_mono hk
    push_cast
    linarith

private lemma piStar_support_le {x μ : ℕ} (h : x ≤ μ) :
    (piStar μ : ℤ) - (piStar x : ℤ) ≤ (piStarDiff μ : ℤ) * ((μ : ℤ) - (x : ℤ)) := by
  induction μ, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : (piStar k : ℤ) + (piStarDiff k : ℤ) = (piStar (k + 1) : ℤ) := by
      exact_mod_cast piStar_succ k
    have hd : (piStarDiff k : ℤ) ≤ (piStarDiff (k + 1) : ℤ) := by
      exact_mod_cast piStarDiff_le_succ k
    have hk' : (x : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    push_cast
    nlinarith

private lemma piStar_support (μ x : ℕ) :
    (piStar μ : ℤ) + (piStarDiff μ : ℤ) * ((x : ℤ) - (μ : ℤ)) ≤ (piStar x : ℤ) := by
  rcases le_or_gt μ x with h | h
  · exact piStar_support_ge h
  · have h' := piStar_support_le (le_of_lt h)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_413272.main := by
  intro n x μ _ hsum
  have hineq :
      ∑ i : Fin n, ((piStar μ : ℤ) + (piStarDiff μ : ℤ) * ((x i : ℤ) - (μ : ℤ))) ≤
        ∑ i : Fin n, (piStar (x i) : ℤ) :=
    Finset.sum_le_sum fun i _ => piStar_support μ (x i)
  have hsumZ : (∑ i : Fin n, (x i : ℤ)) = (n : ℤ) * (μ : ℤ) := by
    exact_mod_cast hsum
  have hlhs :
      ∑ i : Fin n, ((piStar μ : ℤ) + (piStarDiff μ : ℤ) * ((x i : ℤ) - (μ : ℤ))) =
        (n : ℤ) * (piStar μ : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [hsumZ]
  rw [hlhs] at hineq
  exact_mod_cast hineq
