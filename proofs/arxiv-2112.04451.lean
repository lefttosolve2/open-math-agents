import OMAStatements.S_arxiv_2112_04451

-- Problem: Relativized depth
-- Upstream: formal-conjectures statements/arxiv-2112.04451.lean:0 (declaration OMA.S_arxiv_2112_04451.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2112_04451

lemma mart_sum (d : List Bool → ℝ) (hd : IsMartingale d) : ∀ (L : ℕ) (σ : List Bool),
    ∑ τ : Fin L → Bool, d (σ ++ List.ofFn τ) = 2 ^ L * d σ := by
  intro L
  induction L with
  | zero => intro σ; simp
  | succ L ih =>
    intro σ
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ b : Bool, ∑ y : Fin L → Bool, d (σ ++ b :: List.ofFn y) = 2 ^ L * d (σ ++ [b]) := by
      intro b
      rw [← ih (σ ++ [b])]
      simp
    rw [Fintype.sum_bool, this, this, pow_succ, mul_assoc, hd.2 σ]
    ring

lemma two_pow_ge (L : ℕ) : (L : ℝ) ≤ 2 ^ L := by
  have := Nat.lt_two_pow_self (n := L)
  exact_mod_cast this.le

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hd hσ
  set L := len δ k with hL
  set G := Finset.univ.filter fun τ : Fin L → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  set B := Finset.univ.filter fun τ : Fin L → Bool => ¬ (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  have hcard : (G.card : ℝ) + B.card = 2 ^ L := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L → Bool)))
      (fun τ : Fin L → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hδR : (1 : ℝ) < δ := by exact_mod_cast hδ
  have hB : (B.card : ℝ) * ((δ : ℝ) * d σ) ≤ 2 ^ L * d σ := by
    rw [← mart_sum d hd L σ]
    calc (B.card : ℝ) * ((δ : ℝ) * d σ) = ∑ τ ∈ B, (δ : ℝ) * d σ := by simp
      _ ≤ ∑ τ ∈ B, d (σ ++ List.ofFn τ) := by
          apply Finset.sum_le_sum
          intro τ hτ
          simp only [B, Finset.mem_filter] at hτ
          exact not_lt.mp hτ.2
      _ ≤ ∑ τ, d (σ ++ List.ofFn τ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro τ _ _; exact hd.1 _
  have hB2 : (B.card : ℝ) * δ ≤ 2 ^ L := by
    have := hB
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hσ
  -- L * (1 - 1/δ) ≥ k + 1
  have hLq : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (L : ℚ) := Nat.le_ceil _
  have hpos : (0 : ℚ) < 1 - 1 / δ := by
    have : 1 / δ < 1 := by rw [div_lt_one (by linarith)]; exact hδ
    linarith
  have hLk : (k : ℚ) + 1 ≤ L * (1 - 1 / δ) := by
    rwa [div_le_iff₀ hpos] at hLq
  have hLkR : (k : ℝ) + 1 ≤ L * (1 - 1 / (δ : ℝ)) := by exact_mod_cast hLk
  have h2L := two_pow_ge L
  have hδpos : (0 : ℝ) < δ := by linarith
  -- G.card ≥ 2^L (1 - 1/δ)
  have hG : (2 : ℝ) ^ L * (1 - 1 / (δ : ℝ)) ≤ G.card := by
    have hb : (B.card : ℝ) ≤ 2 ^ L / δ := by rw [le_div_iff₀ hδpos]; exact hB2
    have : (2 : ℝ) ^ L * (1 - 1 / (δ : ℝ)) = 2 ^ L - 2 ^ L / δ := by ring
    linarith
  have hfac : (0 : ℝ) ≤ 1 - 1 / (δ : ℝ) := by
    have : 1 / (δ : ℝ) < 1 := by rw [div_lt_one hδpos]; exact hδR
    linarith
  have : (L : ℝ) * (1 - 1 / (δ : ℝ)) ≤ 2 ^ L * (1 - 1 / (δ : ℝ)) :=
    mul_le_mul_of_nonneg_right h2L hfac
  have hfin : (k : ℝ) < G.card := by linarith
  exact_mod_cast hfin.le
