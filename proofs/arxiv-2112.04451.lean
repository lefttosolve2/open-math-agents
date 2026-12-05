import OMAStatements.S_arxiv_2112_04451
import Mathlib

lemma OMA.mart_sum (d : List Bool → ℝ)
    (hd : ∀ s, 2 * d s = d (s ++ [false]) + d (s ++ [true])) :
    ∀ (l : ℕ) (σ : List Bool), ∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ) = 2 ^ l * d σ := by
  intro l
  induction l with
  | zero =>
    intro σ
    simp
  | succ l ih =>
    intro σ
    rw [← (Fin.consEquiv (fun _ : Fin (l + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (a : Bool) (τ : Fin l → Bool),
        d (σ ++ List.ofFn ((Fin.consEquiv (fun _ : Fin (l + 1) => Bool)) (a, τ)))
          = d ((σ ++ [a]) ++ List.ofFn τ) := by
      intro a τ
      have e1 : (Fin.consEquiv (fun _ : Fin (l + 1) => Bool)) (a, τ) = Fin.cons a τ := rfl
      rw [e1, List.ofFn_cons, List.append_cons]
    simp only [e, ih]
    rw [Fintype.sum_bool, pow_succ, ← mul_add, add_comm, ← hd σ]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hd hσ
  obtain ⟨hnn, hmart⟩ := hd
  have hL : ((k : ℝ) + 1) / (1 - 1 / (δ : ℝ)) ≤ ((OMA.S_arxiv_2112_04451.len δ k : ℕ) : ℝ) := by
    have h : (((k : ℚ) + 1) / (1 - 1 / δ)) ≤ ((OMA.S_arxiv_2112_04451.len δ k : ℕ) : ℚ) :=
      Nat.le_ceil _
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  generalize OMA.S_arxiv_2112_04451.len δ k = l at hL ⊢
  have hsum := OMA.mart_sum d hmart l σ
  have hδR : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδ0 : (0 : ℝ) < (δ : ℝ) := by linarith
  have hinv : 1 / (δ : ℝ) < 1 := by
    rw [div_lt_one hδ0]
    exact hδR
  have hc : (0 : ℝ) < 1 - 1 / (δ : ℝ) := by linarith
  have hpow : (l : ℝ) ≤ 2 ^ l := by
    exact_mod_cast (Nat.lt_two_pow_self : l < 2 ^ l).le
  have hcard : (Finset.univ.filter fun τ : Fin l → Bool =>
        d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ).card
      + (Finset.univ.filter fun τ : Fin l → Bool =>
        ¬ (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)).card = 2 ^ l := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  generalize hGd : (Finset.univ.filter fun τ : Fin l → Bool =>
        d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ) = Gd at hcard ⊢
  generalize hB : (Finset.univ.filter fun τ : Fin l → Bool =>
        ¬ (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)) = B at hcard
  have hBsum : (B.card : ℝ) * ((δ : ℝ) * d σ) ≤ 2 ^ l * d σ := by
    rw [← hsum]
    calc (B.card : ℝ) * ((δ : ℝ) * d σ) = ∑ τ ∈ B, (δ : ℝ) * d σ := by simp
      _ ≤ ∑ τ ∈ B, d (σ ++ List.ofFn τ) := by
        apply Finset.sum_le_sum
        intro τ hτ
        rw [← hB, Finset.mem_filter] at hτ
        exact not_lt.mp hτ.2
      _ ≤ ∑ τ, d (σ ++ List.ofFn τ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun τ _ _ => hnn _)
  have hB2 : (B.card : ℝ) * (δ : ℝ) ≤ 2 ^ l := by
    have h1 : (B.card : ℝ) * (δ : ℝ) * d σ ≤ 2 ^ l * d σ := by
      rw [mul_assoc]
      exact hBsum
    exact le_of_mul_le_mul_right h1 hσ
  have hBle : (B.card : ℝ) ≤ 2 ^ l * (1 / (δ : ℝ)) := by
    have h1 : (B.card : ℝ) = (B.card : ℝ) * (δ : ℝ) * (1 / (δ : ℝ)) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right hB2 (by positivity)
  have hcardR : (Gd.card : ℝ) + (B.card : ℝ) = 2 ^ l := by exact_mod_cast hcard
  have hk1 : (k : ℝ) + 1 ≤ (l : ℝ) * (1 - 1 / (δ : ℝ)) := by rwa [div_le_iff₀ hc] at hL
  have h3 : (l : ℝ) * (1 - 1 / (δ : ℝ)) ≤ 2 ^ l * (1 - 1 / (δ : ℝ)) :=
    mul_le_mul_of_nonneg_right hpow hc.le
  have hfin : (k : ℝ) + 1 ≤ (Gd.card : ℝ) := by
    have h4 : (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) = 2 ^ l - 2 ^ l * (1 / (δ : ℝ)) := by ring
    linarith
  have hlt : (k : ℝ) < (Gd.card : ℝ) := by linarith
  exact_mod_cast hlt.le
