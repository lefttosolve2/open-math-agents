import OMAStatements.S_oeis_a107267

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a107267

private lemma card_finset_card_eq (n k : ℕ) :
    Fintype.card {p : Finset (Fin n) // p.card = k} = n.choose k := by
  have h1 : Fintype.card {p : Finset (Fin n) // p.card = k} =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, hp⟩⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, (Finset.mem_powersetCard.mp hp).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma succ_mul_catalan_eq_choose (j : ℕ) :
    (j + 1) * catalan j = (2 * j).choose j := by
  have h1 : (2 * j).choose (j + 1) * (j + 1) = (2 * j).choose j * j := by
    have := Nat.choose_succ_right_eq (2 * j) j
    have hsub : 2 * j - j = j := by omega
    rwa [hsub] at this
  have hle : (2 * j).choose (j + 1) ≤ (2 * j).choose j := by
    nlinarith
  have hdvd : (j + 1) ∣ (2 * j).choose j := by
    refine ⟨(2 * j).choose j - (2 * j).choose (j + 1), ?_⟩
    have h1' : ((2 * j).choose (j + 1) : ℤ) * (j + 1) = ((2 * j).choose j : ℤ) * j := by
      exact_mod_cast h1
    zify [hle]
    linarith
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Nat.mul_div_cancel' hdvd]

private lemma term_eq (n j : ℕ) (hj : j ≤ n) :
    n.choose (2 * j) * catalan j =
      n.choose (n - j) * (n - j + 1).choose (j + 1) / (n - j + 1) := by
  by_cases h : 2 * j ≤ n
  · have hnum : n.choose (n - j) * (n - j + 1).choose (j + 1) =
        (n - j + 1) * (n.choose (2 * j) * catalan j) := by
      have hpos : 0 < (n - j).factorial *
          ((j + 1) * j.factorial * j.factorial * (n - 2 * j).factorial) := by
        positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hc1 : n.choose (n - j) * (n - j).factorial * j.factorial = n.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n j)
        have hsub : n - (n - j) = j := by omega
        rwa [hsub] at this
      have hc2 : (n - j + 1).choose (j + 1) * (j + 1).factorial * (n - 2 * j).factorial =
          (n - j + 1).factorial := by
        have hle : j + 1 ≤ n - j + 1 := by omega
        have := Nat.choose_mul_factorial_mul_factorial hle
        have hsub : n - j + 1 - (j + 1) = n - 2 * j := by omega
        rwa [hsub] at this
      have hc3 : n.choose (2 * j) * (2 * j).factorial * (n - 2 * j).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial h
      have hc4 : (2 * j).choose j * j.factorial * j.factorial = (2 * j).factorial := by
        have hle : j ≤ 2 * j := by omega
        have := Nat.choose_mul_factorial_mul_factorial hle
        have hsub : 2 * j - j = j := by omega
        rwa [hsub] at this
      have hcat := succ_mul_catalan_eq_choose j
      have hf1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
      have hf2 : (n - j + 1).factorial = (n - j + 1) * (n - j).factorial :=
        Nat.factorial_succ (n - j)
      calc
        n.choose (n - j) * (n - j + 1).choose (j + 1) *
            ((n - j).factorial * ((j + 1) * j.factorial * j.factorial * (n - 2 * j).factorial))
          = (n.choose (n - j) * (n - j).factorial * j.factorial) *
              ((n - j + 1).choose (j + 1) * ((j + 1) * j.factorial) * (n - 2 * j).factorial) := by
              ring
        _ = n.factorial *
              ((n - j + 1).choose (j + 1) * (j + 1).factorial * (n - 2 * j).factorial) := by
              rw [hc1, ← hf1]
        _ = n.factorial * (n - j + 1).factorial := by rw [hc2]
        _ = (n - j + 1) * (n - j).factorial * n.factorial := by rw [hf2]; ring
        _ = (n - j + 1) * (n - j).factorial *
              (n.choose (2 * j) * (2 * j).factorial * (n - 2 * j).factorial) := by rw [← hc3]
        _ = (n - j + 1) * (n - j).factorial *
              (n.choose (2 * j) * ((2 * j).choose j * j.factorial * j.factorial) *
                (n - 2 * j).factorial) := by
              rw [← hc4]
        _ = (n - j + 1) * (n - j).factorial *
              (n.choose (2 * j) * ((j + 1) * catalan j * j.factorial * j.factorial) *
                (n - 2 * j).factorial) := by
              rw [← hcat]
        _ = (n - j + 1) * (n.choose (2 * j) * catalan j) *
              ((n - j).factorial * ((j + 1) * j.factorial * j.factorial * (n - 2 * j).factorial)) := by
              ring
    rw [hnum, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  · push_neg at h
    have h1 : n.choose (2 * j) = 0 := Nat.choose_eq_zero_of_lt h
    have hlt : n - j + 1 < j + 1 := by omega
    have h2 : (n - j + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [h1, h2]

end OMA.S_oeis_a107267

theorem OMA.solution : type_of% @OMA.S_oeis_a107267.main := by
  intro colors n
  unfold OMA.S_oeis_a107267.ColoredPath OMA.S_oeis_a107267.entry
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    OMA.S_oeis_a107267.card_finset_card_eq, DyckWord.card_dyckWord_semilength_eq_catalan]
  rw [Fin.sum_univ_eq_sum_range (fun j => n.choose (2 * j) * (catalan j * colors ^ (n - j))) (n + 1)]
  rw [← Finset.sum_range_reflect
    (fun i => colors ^ i * (n.choose i * (i + 1).choose (n - i + 1) / (i + 1))) (n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub1 : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) + 1 = j + 1 := by omega
  rw [hsub1, hsub2, ← OMA.S_oeis_a107267.term_eq n j hj']
  ring
