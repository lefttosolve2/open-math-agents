import OMAStatements.S_mo_423958

namespace OMA.Motzkin

open Polynomial

private def qfact (n : ℕ) : ℚ := n.factorial

private theorem qfact_pos (n : ℕ) : 0 < qfact n := by
  unfold qfact
  exact_mod_cast Nat.factorial_pos n

private theorem qfact_ne (n : ℕ) : qfact n ≠ 0 := (qfact_pos n).ne'

private theorem qfact_succ (n : ℕ) : qfact (n + 1) = ((n : ℚ) + 1) * qfact n := by
  simp [qfact, Nat.factorial_succ]

private theorem choose_fact {a b : ℕ} (h : a ≤ b) :
    (b.choose a : ℚ) = qfact b / (qfact a * qfact (b - a)) :=
  Nat.cast_choose ℚ h

private theorem cat_fact (n : ℕ) :
    (catalan n : ℚ) = qfact (2 * n) / (qfact n * qfact (n + 1)) := by
  have hcat : ((n : ℚ) + 1) * (catalan n : ℚ) = (n.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hbin : (n.centralBinom : ℚ) * qfact n * qfact n = qfact (2 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    simpa only [qfact, Nat.centralBinom, Nat.cast_mul] using congrArg (fun a : ℕ => (a : ℚ)) h
  apply (eq_div_iff (mul_ne_zero (qfact_ne n) (qfact_ne (n + 1)))).2
  rw [qfact_succ n]
  calc
    _ = (((n : ℚ) + 1) * (catalan n : ℚ)) * qfact n * qfact n := by ring
    _ = _ := by rw [hcat, hbin]

private def ratio (n : ℕ) : ℚ := (4 * (n : ℚ) + 2) / ((n : ℚ) + 2)

private theorem ratio_pos (n : ℕ) : 0 < ratio n := by
  unfold ratio
  positivity

private theorem ratio_le (a b : ℕ) (hab : a ≤ b) : ratio a ≤ ratio b := by
  unfold ratio
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  nlinarith

private theorem cat_step (n : ℕ) :
    (catalan (n + 1) : ℚ) = (catalan n : ℚ) * ratio n := by
  have hd : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  rw [cat_fact (n + 1), cat_fact n, hd, qfact_succ (2 * n + 1), qfact_succ (2 * n),
    qfact_succ (n + 1), qfact_succ n]
  simp only [ratio, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [qfact_ne, hn1, hn2]; ring

private theorem cat_super (a b : ℕ) :
    (catalan a : ℚ) * (catalan b : ℚ) ≤ (catalan (a + b) : ℚ) := by
  induction b with
  | zero => simp [catalan_zero]
  | succ b ih =>
    have h : a + b.succ = a + b + 1 := by omega
    rw [h, cat_step b, cat_step (a + b), ← mul_assoc]
    exact mul_le_mul ih (ratio_le b (a + b) (by omega)) (ratio_pos b).le (by positivity)

private theorem coefficient_formula (n i : ℕ) (hn : 2 ≤ n) :
    (1 : ℚ) / ((n : ℚ) - 1 - i) * ((n - 1 - i).choose i : ℚ) *
        ((n - 1).choose (i + 1) : ℚ) =
      (catalan i : ℚ) * ((n - 1).choose (2 * i) : ℚ) := by
  by_cases hi : 2 * i ≤ n - 1
  · have hi₁ : i ≤ n - 1 - i := by omega
    have hi₂ : i + 1 ≤ n - 1 := by omega
    have hp : (n - 1 - i : ℕ) = ((n - 1) - (i + 1)) + 1 := by omega
    have hsub : n - 1 - i - i = n - 1 - 2 * i := by omega
    have hcast : (n : ℚ) - 1 - i = (((n - 1 - (i + 1) : ℕ) : ℚ) + 1) := by
      have hn₁ : 1 ≤ n := by omega
      have hsum : n - 1 - (i + 1) + i + 2 = n := by omega
      have hc := congrArg (fun a : ℕ => (a : ℚ)) hsum
      push_cast at hc
      linarith
    have hd : ((n - 1 - (i + 1) : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    rw [choose_fact hi₁, choose_fact hi₂, choose_fact hi, cat_fact, hsub, hp, qfact_succ, hcast]
    field_simp [qfact_ne, hd]
  · have h₁ : (n - 1 - i).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h₂ : (n - 1).choose (2 * i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h₁, h₂]

private theorem coeff_M (n i : ℕ) :
    (S_mo_423958.M n).coeff i = (catalan i : ℚ) * ((n - 1).choose (2 * i) : ℚ) := by
  by_cases hn : n ≤ 1
  · have hz : n - 1 = 0 := by omega
    rw [S_mo_423958.M, if_pos hn, hz]
    cases i with
    | zero => simp
    | succ i =>
      have h : (0 : ℕ).choose (2 * i.succ) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [Polynomial.coeff_one, h]
  · have hn' : 2 ≤ n := by omega
    rw [S_mo_423958.M, if_neg hn, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i ∈ Finset.range (n / 2 + 1)
    · rw [Finset.sum_eq_single i]
      · simpa only [ite_true] using coefficient_formula n i hn'
      · intro j _ hji
        exact if_neg hji.symm
      · exact fun h => (h hi).elim
    · have hz : (n - 1).choose (2 * i) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        simp only [Finset.mem_range, not_lt] at hi
        omega
      have hs : (∑ j ∈ Finset.range (n / 2 + 1),
          if i = j then 1 / ((n : ℚ) - 1 - j) * ((n - 1 - j).choose j : ℚ) *
            ((n - 1).choose (j + 1) : ℚ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        apply if_neg
        intro h
        exact hi (h ▸ hj)
      rw [hs, hz]
      simp

private def doublePair : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (2 * p.1, 2 * p.2)
  inj' := by
    intro p q h
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      change 2 * p.1 = 2 * q.1 at h₁
      omega
    · have h₂ := congrArg Prod.snd h
      change 2 * p.2 = 2 * q.2 at h₂
      omega

private theorem even_vandermonde (a b i : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, (a.choose (2 * p.1) : ℚ) * (b.choose (2 * p.2) : ℚ) ≤
      ((a + b).choose (2 * i) : ℚ) := by
  have hsub : (Finset.HasAntidiagonal.antidiagonal i).map doublePair ⊆ Finset.HasAntidiagonal.antidiagonal (2 * i) := by
    intro p hp
    rcases Finset.mem_map.1 hp with ⟨q, hq, rfl⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    change 2 * q.1 + 2 * q.2 = 2 * i
    omega
  calc
    _ = ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).map doublePair,
          (a.choose p.1 : ℚ) * (b.choose p.2 : ℚ) := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * i),
          (a.choose p.1 : ℚ) * (b.choose p.2 : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = _ := by exact_mod_cast (Nat.add_choose_eq a b (2 * i)).symm

theorem main :
    ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n →
      ∀ i : ℕ, (S_mo_423958.M k * S_mo_423958.M (n - k)).coeff i ≤
        (S_mo_423958.M (n - 1)).coeff i := by
  intro n k hk hkn i
  rw [Polynomial.coeff_mul]
  simp only [coeff_M]
  have hsub : k - 1 + (n - k - 1) = n - 1 - 1 := by omega
  calc
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, (catalan i : ℚ) *
          (((k - 1).choose (2 * p.1) : ℚ) * ((n - k - 1).choose (2 * p.2) : ℚ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpi := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      calc
        _ = ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) *
            (((k - 1).choose (2 * p.1) : ℚ) * ((n - k - 1).choose (2 * p.2) : ℚ)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [hpi] using cat_super p.1 p.2
    _ = (catalan i : ℚ) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          ((k - 1).choose (2 * p.1) : ℚ) * ((n - k - 1).choose (2 * p.2) : ℚ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [hsub] using even_vandermonde (k - 1) (n - k - 1) i

end OMA.Motzkin

theorem OMA.solution : type_of% @OMA.S_mo_423958.main := OMA.Motzkin.main
