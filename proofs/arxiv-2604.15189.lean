import OMAStatements.S_arxiv_2604_15189

open scoped BigOperators
open OMA.S_arxiv_2604_15189

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main := by
  classical
  intro n Q δ τ hQ hδ _ hdeg hcoeff
  let index (m : Q.support) (i : Fin n) : Fin (Q.totalDegree + 1) := ⟨m.val i, by
    have hi : m.val i ≤ m.val.sum (fun _ k => k) := by
      by_cases he : m.val i = 0
      · simp [he]
      · exact Finset.single_le_sum (fun j _ => Nat.zero_le (m.val j))
          (Finsupp.mem_support_iff.mpr he)
    exact Nat.lt_succ_of_le (hi.trans (MvPolynomial.le_totalDegree m.property))⟩
  have hindex : Function.Injective index := by
    intro m m' h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  have hcard : Q.support.card ≤ (Q.totalDegree + 1) ^ n := by
    simpa using Fintype.card_le_of_injective index hindex
  have hδpos : 0 < δ := by linarith
  have hdegree : (Q.totalDegree : ℝ) + 1 ≤ δ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (le_of_lt hδpos)]
  let weight (m : Fin n →₀ ℕ) := Nat.multinomial Finset.univ
    (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i))
  have hw (m : Fin n →₀ ℕ) : 1 ≤ (weight m : ℝ) := by
    exact_mod_cast Nat.multinomial_pos (s := Finset.univ)
      (f := Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i))
  change Real.log (Real.sqrt (∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℝ) ^ 2 / weight m)) ≤ _
  have hsum : (∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℝ) ^ 2 / weight m) ≤
      (Real.exp τ * δ ^ n) ^ 2 := by
    calc
      _ ≤ ∑ _m ∈ Q.support, (Real.exp τ) ^ 2 := by
        apply Finset.sum_le_sum
        intro m hm
        refine (div_le_self (sq_nonneg _) (hw m)).trans ?_
        calc
          ((Q.coeff m : ℤ) : ℝ) ^ 2 = |((Q.coeff m : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.exp τ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcoeff m hm) _
      _ = (Q.support.card : ℝ) * (Real.exp τ) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (δ ^ 2) ^ n * (Real.exp τ) ^ 2 := by
        have hc : (Q.support.card : ℝ) ≤ ((Q.totalDegree : ℝ) + 1) ^ n := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right
          (hc.trans (pow_le_pow_left₀ (by positivity) hdegree _)) (sq_nonneg _)
      _ = (Real.exp τ * δ ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
  have hpos : 0 < ∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℝ) ^ 2 / weight m := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ
    have hcm : ((Q.coeff m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast MvPolynomial.mem_support_iff.mp hm
    have hwpos (a : Fin n →₀ ℕ) : 0 < (weight a : ℝ) := lt_of_lt_of_le zero_lt_one (hw a)
    exact (div_pos (sq_pos_of_ne_zero hcm) (hwpos m)).trans_le
      (Finset.single_le_sum (f := fun a => ((Q.coeff a : ℤ) : ℝ) ^ 2 / weight a)
        (fun a _ => div_nonneg (sq_nonneg _) (hwpos a).le) hm)
  apply (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr hpos)).mpr
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hδpos]
  exact (Real.sqrt_le_left (by positivity)).mpr hsum
