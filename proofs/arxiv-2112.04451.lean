import OMAStatements.S_arxiv_2112_04451

namespace OMA.P_arxiv_2112_04451

open OMA.S_arxiv_2112_04451

private lemma martingale_sum_len (d : List Bool → ℝ) (hd : IsMartingale d) :
    ∀ (n : ℕ) (σ : List Bool),
      ∑ τ : Fin n → Bool, d (σ ++ List.ofFn τ) = (2 : ℝ) ^ n * d σ := by
  intro n
  induction n with
  | zero =>
    intro σ
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext τ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim _ _
    rw [huniv, Finset.sum_singleton]
    simp
  | succ m ih =>
    intro σ
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun τ => (τ 0, τ ∘ Fin.succ)
        left_inv := fun ⟨b, τ⟩ => by ext <;> simp
        right_inv := fun τ => by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcons : ∀ (b : Bool) (τ : Fin m → Bool),
        σ ++ List.ofFn (Fin.cons b τ) = (σ ++ [b]) ++ List.ofFn τ := by
      intro b τ
      simp [List.ofFn_succ]
    simp_rw [e, Equiv.coe_fn_mk, hcons]
    rw [ih (σ ++ [true]), ih (σ ++ [false]), ← mul_add, add_comm (d (σ ++ [true])), ← hd.2 σ]
    ring

theorem solution : ∀ (δ : ℚ) (k : ℕ) (d : List Bool → ℝ) (σ : List Bool),
    1 < δ → 0 < k → IsMartingale d → 0 < d σ →
    k ≤ (Finset.univ.filter fun τ : Fin (len δ k) → Bool =>
      d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ).card := by
  intro δ k d σ hδ _ hd hpos
  let l : ℕ := len δ k
  let S : Finset (Fin l → Bool) :=
    Finset.univ.filter fun τ => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  let T : Finset (Fin l → Bool) := Sᶜ
  have hδ_real : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hT_bound : (T.card : ℝ) * ((δ : ℝ) * d σ) ≤ (2 : ℝ) ^ l * d σ := by
    calc (T.card : ℝ) * ((δ : ℝ) * d σ)
        = ∑ _τ ∈ T, ((δ : ℝ) * d σ) := by simp
      _ ≤ ∑ τ ∈ T, d (σ ++ List.ofFn τ) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          simp only [T, S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_lt] at hτ
          exact hτ
      _ ≤ ∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun τ _ _ => hd.1 _)
      _ = (2 : ℝ) ^ l * d σ := martingale_sum_len d hd l σ
  have hT_card : (T.card : ℝ) * (δ : ℝ) ≤ (2 : ℝ) ^ l := by
    nlinarith [hT_bound, hpos]
  have hST_sum : S.card + T.card = 2 ^ l := by
    have h1 := Finset.card_add_card_compl S
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1
  have hST_real : (S.card : ℝ) + (T.card : ℝ) = (2 : ℝ) ^ l := by
    exact_mod_cast hST_sum
  have hceil_q : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (l : ℚ) := Nat.le_ceil _
  have hceil_r : ((k : ℝ) + 1) / (1 - 1 / (δ : ℝ)) ≤ (l : ℝ) := by
    exact_mod_cast hceil_q
  have hlt_pow : (l : ℝ) < (2 : ℝ) ^ l := by
    exact_mod_cast Nat.lt_two_pow_self (n := l)
  have h1m_pos : (0 : ℝ) < 1 - 1 / (δ : ℝ) := by
    have : 1 / (δ : ℝ) < 1 := (div_lt_one (by linarith)).mpr hδ_real
    linarith
  have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) := by
    have h1 : ((k : ℝ) + 1) / (1 - 1 / (δ : ℝ)) ≤ (2 : ℝ) ^ l := hceil_r.trans hlt_pow.le
    exact (div_le_iff₀ h1m_pos).mp h1
  have hS_ge : (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) ≤ (S.card : ℝ) := by
    have hT_le : (T.card : ℝ) ≤ (2 : ℝ) ^ l / (δ : ℝ) :=
      (le_div_iff₀ (by linarith)).mpr hT_card
    have heq : (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) = (2 : ℝ) ^ l - (2 : ℝ) ^ l / (δ : ℝ) := by ring
    linarith
  have hk_real : (k : ℝ) ≤ (S.card : ℝ) := by linarith
  exact_mod_cast hk_real

end OMA.P_arxiv_2112_04451

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := OMA.P_arxiv_2112_04451.solution
