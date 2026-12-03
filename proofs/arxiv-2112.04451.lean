import OMAStatements.S_arxiv_2112_04451

open OMA.S_arxiv_2112_04451 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hmart hσ
  have hsum : ∀ (n : ℕ) (s : List Bool),
      ∑ τ : Fin n → Bool, d (s ++ List.ofFn τ) = 2 ^ n * d s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      have e : ∀ (b : Bool) (τ : Fin n → Bool),
          d (s ++ List.ofFn ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (b, τ))) =
            d ((s ++ [b]) ++ List.ofFn τ) := by
        intro b τ
        simp [Fin.consEquiv, List.ofFn_succ]
      simp only [e, ih]
      have := hmart.2 s
      rw [pow_succ, mul_assoc, this]
      ring
  set L := len δ k
  have hδr : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδpos : (0 : ℝ) < (δ : ℝ) := by linarith
  set A := Finset.univ.filter (fun τ : Fin L → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  set B := Finset.univ.filter (fun τ : Fin L → Bool => ¬ d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  have hcard : A.card + B.card = 2 ^ L := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hB : (B.card : ℝ) * ((δ : ℝ) * d σ) ≤ 2 ^ L * d σ := by
    calc (B.card : ℝ) * ((δ : ℝ) * d σ) = ∑ τ ∈ B, (δ : ℝ) * d σ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ B, d (σ ++ List.ofFn τ) := by
          refine Finset.sum_le_sum (fun τ hτ => ?_)
          have := (Finset.mem_filter.1 hτ).2
          push Not at this
          exact this
      _ ≤ ∑ τ, d (σ ++ List.ofFn τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun τ _ _ => hmart.1 _)
      _ = 2 ^ L * d σ := hsum L σ
  have hB' : (B.card : ℝ) * (δ : ℝ) ≤ 2 ^ L := by
    have := hB
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hσ
  have hcardr : (A.card : ℝ) + B.card = 2 ^ L := by exact_mod_cast hcard
  have hL2 : (L : ℝ) + 1 ≤ 2 ^ L := by
    have := Nat.lt_two_pow_self (n := L)
    exact_mod_cast this
  have hLq : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (L : ℚ) := Nat.le_ceil _
  have hden : (0 : ℚ) < 1 - 1 / δ := by
    have : 1 / δ < 1 := by rw [div_lt_one (by linarith)]; exact hδ
    linarith
  have hLk : ((k : ℚ) + 1) ≤ (L : ℚ) * (1 - 1 / δ) := by
    rwa [div_le_iff₀ hden] at hLq
  have hLkr : ((k : ℝ) + 1) ≤ (L : ℝ) * (1 - 1 / (δ : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).2 hLk
    push_cast at this
    exact this
  have hA : (2 : ℝ) ^ L * (1 - 1 / (δ : ℝ)) ≤ A.card := by
    have h1 : (B.card : ℝ) ≤ 2 ^ L / (δ : ℝ) := by
      rw [le_div_iff₀ hδpos]; exact hB'
    have : (2 : ℝ) ^ L * (1 - 1 / (δ : ℝ)) = 2 ^ L - 2 ^ L / (δ : ℝ) := by ring
    rw [this]
    linarith
  have hfac : (0 : ℝ) ≤ 1 - 1 / (δ : ℝ) := by
    have : 1 / (δ : ℝ) < 1 := by rw [div_lt_one hδpos]; exact hδr
    linarith
  have : (k : ℝ) ≤ A.card := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ 2 ^ L) hfac]
  exact_mod_cast this
