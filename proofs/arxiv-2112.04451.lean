import OMAStatements.S_arxiv_2112_04451

open OMA.S_arxiv_2112_04451

private lemma sum_martingale (d : List Bool → ℝ)
    (hd : ∀ s, 2 * d s = d (s ++ [false]) + d (s ++ [true])) :
    ∀ (L : ℕ) (σ : List Bool),
      (∑ τ : Fin L → Bool, d (σ ++ List.ofFn τ)) = (2 : ℝ) ^ L * d σ := by
  intro L
  induction L with
  | zero =>
    intro σ
    simp
  | succ L ih =>
    intro σ
    have hsplit : (∑ τ : Fin (L + 1) → Bool, d (σ ++ List.ofFn τ)) =
        ∑ p : Bool × (Fin L → Bool), d ((σ ++ [p.1]) ++ List.ofFn p.2) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (L + 1) => Bool))]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Fin.consEquiv, List.ofFn_succ, List.append_assoc]
    rw [hsplit, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    rw [ih, ih, ← mul_add, add_comm (d (σ ++ [true])), ← hd σ, pow_succ']
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hmart hdpos
  set L := len δ k
  set good : Finset (Fin L → Bool) :=
    Finset.univ.filter fun τ : Fin L → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  set bad : Finset (Fin L → Bool) :=
    Finset.univ.filter fun τ : Fin L → Bool => ¬ (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  have hpart : good.card + bad.card = 2 ^ L := by
    have hdisj : Disjoint good bad :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
    have hunion : good ∪ bad = Finset.univ := by
      ext τ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good, bad]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbad_sum : (bad.card : ℝ) * ((δ : ℝ) * d σ) ≤ (2 : ℝ) ^ L * d σ := by
    calc
      (bad.card : ℝ) * ((δ : ℝ) * d σ)
          = ∑ _τ ∈ bad, ((δ : ℝ) * d σ) := by simp
      _ ≤ ∑ τ ∈ bad, d (σ ++ List.ofFn τ) := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            have hge : ¬ (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ) := (Finset.mem_filter.1 hτ).2
            linarith
      _ ≤ ∑ τ : Fin L → Bool, d (σ ++ List.ofFn τ) :=
            Finset.sum_le_univ_sum_of_nonneg fun τ => hmart.1 _
      _ = (2 : ℝ) ^ L * d σ := sum_martingale d hmart.2 L σ
  have hbad_le : (bad.card : ℝ) * (δ : ℝ) ≤ (2 : ℝ) ^ L := by
    nlinarith
  have hδR : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδpos : (0 : ℝ) < (δ : ℝ) := by linarith
  have hfac_pos : (0 : ℝ) < 1 - 1 / (δ : ℝ) := by
    rw [sub_pos, div_lt_one hδpos]
    exact hδR
  have hceil_q : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (L : ℚ) := Nat.le_ceil _
  have hceil_r : ((k : ℝ) + 1) / (1 - 1 / (δ : ℝ)) ≤ (L : ℝ) := by
    exact_mod_cast hceil_q
  have hL_le_pow : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ L * (1 - 1 / (δ : ℝ)) := by
    have h2 : ((k : ℝ) + 1) / (1 - 1 / (δ : ℝ)) ≤ (2 : ℝ) ^ L := hceil_r.trans hL_le_pow
    exact (div_le_iff₀ hfac_pos).1 h2
  have hbad_div : (bad.card : ℝ) ≤ (2 : ℝ) ^ L / (δ : ℝ) :=
    (le_div_iff₀ hδpos).2 hbad_le
  have hpart_r : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ L := by
    exact_mod_cast hpart
  have hgood_r : (k : ℝ) ≤ (good.card : ℝ) := by
    have hmul : (2 : ℝ) ^ L * (1 - 1 / (δ : ℝ)) = (2 : ℝ) ^ L - (2 : ℝ) ^ L / (δ : ℝ) := by
      field_simp
    linarith
  exact_mod_cast hgood_r
