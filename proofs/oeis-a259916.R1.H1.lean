import OMAReductions.R_oeis_a259916_R1

-- Step oeis-a259916.R1.H1: hypothesis H1 of reduction oeis-a259916.R1
-- Credit: @para1lel
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 100 → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

/-- The first 100 witnesses from Zhi-Wei Sun's https://oeis.org/A259916/b259916.txt. -/
private def witnesses : List ℕ := [
  1, 1, 210, 3, 1, 170, 81, 1, 70, 1,
  400, 1, 210, 81, 357, 3, 1, 119, 3, 3,
  3, 651, 1990, 170, 66, 70, 210, 884, 3810, 357,
  1066, 1, 217, 1, 81, 3, 1, 3, 70, 1,
  22, 3, 1624, 217, 119, 3383, 11510, 1, 364, 22,
  210, 81, 8743, 170, 510, 81, 1, 1270, 2902, 1,
  385, 1155, 1, 3, 357, 217, 966, 3, 4179, 81,
  10447, 119, 3, 1, 22, 1, 930, 119, 742, 3,
  70, 66, 721655, 510, 1, 2667, 1270, 651, 115, 119,
  3, 1990, 385, 19567, 3, 170, 70, 679, 651, 66]

private def sigmaValue (x : ℕ) : ℕ :=
  let fs := x.primeFactorsList
  ∏ p ∈ fs.toFinset, ∑ j ∈ Finset.range (fs.count p + 1), p ^ j

private def phiValue (x : ℕ) : ℕ :=
  let fs := x.primeFactorsList
  ∏ p ∈ fs.toFinset, p ^ (fs.count p - 1) * (p - 1)

private theorem sigma_correct {x : ℕ} (hx : x ≠ 0) :
    ∑ d ∈ x.divisors, d = sigmaValue x := by
  simp only [Nat.sum_divisors hx, sigmaValue, Nat.primeFactorsList_count_eq, Nat.primeFactors]

private theorem phi_correct {x : ℕ} (hx : x ≠ 0) : Nat.totient x = phiValue x := by
  rw [Nat.totient_eq_prod_factorization hx]
  simp only [phiValue, Nat.primeFactorsList_count_eq]
  rfl

private def squareCheck (x : ℕ) : Bool := x == x.sqrt * x.sqrt

private theorem checked_square {x : ℕ} (h : squareCheck x = true) : IsSquare x :=
  ⟨x.sqrt, beq_iff_eq.mp h⟩

private def checkRow (i : ℕ) : Bool :=
  let k := witnesses[i]?.getD 0
  decide (0 < k) && squareCheck (sigmaValue k) && squareCheck (phiValue (k*(i+1)))

private theorem all_checked : (List.range 100).all checkRow = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a259916_R1.H1 := by
  intro n hn hmax
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hi : i ∈ List.range 100 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp all_checked i hi
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hsum⟩, hphi⟩ := h
  refine ⟨_, hk, ?_, ?_⟩
  · rw [sigma_correct hk.ne']
    exact checked_square hsum
  · rw [phi_correct (Nat.mul_ne_zero hk.ne' hn.ne')]
    exact checked_square hphi

