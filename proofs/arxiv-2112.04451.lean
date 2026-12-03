import OMAStatements.S_arxiv_2112_04451
import Mathlib

namespace Ax211204451

open OMA.S_arxiv_2112_04451

theorem sum_ext (d : List Bool → ℝ)
    (hm : ∀ s, 2 * d s = d (s ++ [false]) + d (s ++ [true])) :
    ∀ (L : ℕ) (σ : List Bool), ∑ τ : Fin L → Bool, d (σ ++ List.ofFn τ) = 2 ^ L * d σ := by
  intro L
  induction L with
  | zero =>
    intro σ
    simp
  | succ L ih =>
    intro σ
    rw [← (Fin.consEquiv (fun _ : Fin (L + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have e : ∀ (b : Bool) (τ : Fin L → Bool),
        d (σ ++ List.ofFn ((Fin.consEquiv (fun _ : Fin (L + 1) => Bool)) (b, τ)))
          = d ((σ ++ [b]) ++ List.ofFn τ) := by
      intro b τ
      congr 1
      show σ ++ List.ofFn (Fin.cons b τ) = (σ ++ [b]) ++ List.ofFn τ
      rw [List.ofFn_cons]
      simp
    simp only [e]
    rw [ih, ih]
    linear_combination (-(2:ℝ) ^ L) * hm σ

theorem main' (δ : ℚ) (k : ℕ) (d : List Bool → ℝ) (σ : List Bool) (hδ : 1 < δ)
    (hd : IsMartingale d) (hσ : 0 < d σ) :
    k ≤ (Finset.univ.filter fun τ : Fin (len δ k) → Bool =>
      d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ).card := by
  obtain ⟨hnn, hm⟩ := hd
  have hδ' : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδ0 : (0 : ℝ) < (δ : ℝ) := by linarith
  have hc : (0 : ℝ) < 1 - 1 / (δ : ℝ) := by
    have h1 : 1 / (δ : ℝ) < 1 := by
      rw [div_lt_one hδ0]
      exact hδ'
    linarith
  have hkL : (k : ℝ) + 1 ≤ (len δ k : ℝ) * (1 - 1 / (δ : ℝ)) := by
    have h := Nat.le_ceil (((k : ℚ) + 1) / (1 - 1 / δ))
    have h2 := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h2
    rw [div_le_iff₀ hc] at h2
    exact h2
  generalize len δ k = L at hkL ⊢
  have hsum := sum_ext d hm L σ
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin L → Bool)))
    (fun τ : Fin L → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  have huniv : (Finset.univ : Finset (Fin L → Bool)).card = 2 ^ L := by simp
  rw [huniv] at hcard
  obtain ⟨G, hG⟩ : ∃ G, G = (Finset.univ.filter fun τ : Fin L → Bool =>
      d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (Finset.univ.filter fun τ : Fin L → Bool =>
      ¬ d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ) := ⟨_, rfl⟩
  rw [← hG, ← hB] at hcard
  rw [← hG]
  have hB1 : ∑ τ ∈ B, ((δ : ℝ) * d σ) ≤ ∑ τ ∈ B, d (σ ++ List.ofFn τ) := by
    apply Finset.sum_le_sum
    intro τ hτ
    rw [hB, Finset.mem_filter] at hτ
    exact not_lt.mp hτ.2
  rw [Finset.sum_const, nsmul_eq_mul] at hB1
  have hB2 : ∑ τ ∈ B, d (σ ++ List.ofFn τ) ≤ ∑ τ : Fin L → Bool, d (σ ++ List.ofFn τ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun τ _ _ => hnn _)
  rw [hsum] at hB2
  have hb : (B.card : ℝ) * (δ : ℝ) ≤ 2 ^ L := by
    have h1 := hB1.trans hB2
    rw [← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hσ
  have hcardR : (G.card : ℝ) + (B.card : ℝ) = 2 ^ L := by exact_mod_cast hcard
  have h2L : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hu : (0:ℝ) < 1 / (δ : ℝ) := one_div_pos.mpr hδ0
  have hb' : (B.card : ℝ) ≤ 2 ^ L * (1 / (δ : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hb hu.le
    have e : (B.card : ℝ) * (δ : ℝ) * (1 / (δ : ℝ)) = B.card := by
      field_simp
    rw [e] at h1
    exact h1
  have h3 : (L : ℝ) * (1 - 1 / (δ : ℝ)) ≤ 2 ^ L * (1 - 1 / (δ : ℝ)) :=
    mul_le_mul_of_nonneg_right h2L hc.le
  have hfin : (k : ℝ) ≤ G.card := by linarith
  exact_mod_cast hfin

end Ax211204451

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := fun δ k d σ hδ _ hd hσ => Ax211204451.main' δ k d σ hδ hd hσ
