import OMAStatements.S_arxiv_2112_04451
import Mathlib

-- The Space Lemma (arXiv:2112.04451). By the martingale identity, the sum of d(στ) over the 2^l strings
-- τ of length l is 2^l d(σ). By Markov, at most 2^l/δ of them have d(στ) ≥ δ d(σ), so at least
-- 2^l (1 - 1/δ) ≥ l (1 - 1/δ) ≥ k + 1 have d(στ) < δ d(σ).

namespace OMA.Proof_arxiv_2112_04451

open OMA.S_arxiv_2112_04451

lemma sum_eq (d : List Bool → ℝ) (hd : IsMartingale d) :
    ∀ (n : ℕ) (s : List Bool), ∑ τ : Fin n → Bool, d (s ++ List.ofFn τ) = 2 ^ n * d s := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool]
    have e : ∀ b : Bool, ∀ τ : Fin n → Bool,
        s ++ b :: List.ofFn τ = (s ++ [b]) ++ List.ofFn τ := by
      intro b τ; simp
    simp only [e, ih]
    rw [pow_succ]
    have := hd.2 s
    linear_combination (2 ^ n : ℝ) * this.symm

theorem main_proof : ∀ (δ : ℚ) (k : ℕ) (d : List Bool → ℝ) (σ : List Bool),
    1 < δ → 0 < k → IsMartingale d → 0 < d σ →
    k ≤ (Finset.univ.filter fun τ : Fin (len δ k) → Bool =>
      d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ).card := by
  intro δ k d σ hδ hk hd hσ
  set l := len δ k
  set good := Finset.univ.filter fun τ : Fin l → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  set bad := Finset.univ.filter fun τ : Fin l → Bool => ¬ d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  have hcard : good.card + bad.card = 2 ^ l := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have hδr : (1 : ℝ) < δ := by exact_mod_cast hδ
  -- Markov
  have hbad : (bad.card : ℝ) * ((δ : ℝ) * d σ) ≤ 2 ^ l * d σ := by
    rw [← sum_eq d hd l σ]
    calc (bad.card : ℝ) * ((δ : ℝ) * d σ) = ∑ τ ∈ bad, (δ : ℝ) * d σ := by simp
      _ ≤ ∑ τ ∈ bad, d (σ ++ List.ofFn τ) := by
        apply Finset.sum_le_sum
        intro τ hτ
        simp only [bad, Finset.mem_filter] at hτ
        linarith [hτ.2]
      _ ≤ ∑ τ, d (σ ++ List.ofFn τ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun τ _ _ => hd.1 _)
  have hbad' : (bad.card : ℝ) * δ ≤ 2 ^ l := by
    have := hbad
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hσ
  -- the length
  have hq : (1 : ℚ) - 1 / δ > 0 := by
    have : 1 / δ < 1 := by rw [div_lt_one (by linarith)]; exact hδ
    linarith
  have hl : ((k : ℚ) + 1) ≤ l * (1 - 1 / δ) := by
    have := Nat.le_ceil (((k : ℚ) + 1) / (1 - 1 / δ))
    rw [div_le_iff₀ hq] at this
    exact this
  have hlr : ((k : ℝ) + 1) ≤ l * (1 - 1 / (δ : ℝ)) := by exact_mod_cast hl
  have hpow : (l : ℝ) ≤ 2 ^ l := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hgood : (good.card : ℝ) = 2 ^ l - bad.card := by
    have : ((good.card + bad.card : ℕ) : ℝ) = ((2 ^ l : ℕ) : ℝ) := by rw [hcard]
    push_cast at this; linarith
  have hu : 0 < 1 - 1 / (δ : ℝ) := by
    have : 1 / (δ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hδr
    linarith
  have hb2 : (bad.card : ℝ) ≤ 2 ^ l * (1 / (δ : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ (by linarith)]; exact hbad'
  have : (k : ℝ) + 1 ≤ good.card := by
    rw [hgood]
    have h1 : (l : ℝ) * (1 - 1 / (δ : ℝ)) ≤ 2 ^ l * (1 - 1 / (δ : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow hu.le
    nlinarith
  have : (k : ℝ) < good.card + 1 := by linarith
  exact_mod_cast Nat.lt_add_one_iff.1 (by exact_mod_cast this)

end OMA.Proof_arxiv_2112_04451

open OMA.Proof_arxiv_2112_04451 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := main_proof
