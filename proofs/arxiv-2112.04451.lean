import OMAStatements.S_arxiv_2112_04451
import Mathlib

namespace OMA.P_arxiv_2112_04451

open OMA.S_arxiv_2112_04451

private def boolConsEquiv (l : ℕ) : Bool × (Fin l → Bool) ≃ (Fin (l + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun τ := (τ 0, fun i => τ i.succ)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv τ := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp

private lemma sum_martingale (d : List Bool → ℝ)
    (hm : ∀ s, 2 * d s = d (s ++ [false]) + d (s ++ [true])) :
    ∀ (l : ℕ) (σ : List Bool),
      ∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ) = (2 : ℝ) ^ l * d σ
  | 0, σ => by
    rw [Fintype.sum_unique]
    simp
  | l + 1, σ => by
    rw [← Fintype.sum_equiv (boolConsEquiv l)
      (fun p => d (σ ++ List.ofFn (boolConsEquiv l p)))
      (fun τ => d (σ ++ List.ofFn τ)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (b : Bool) (τ : Fin l → Bool),
        σ ++ List.ofFn (boolConsEquiv l (b, τ)) = (σ ++ [b]) ++ List.ofFn τ := by
      intro b τ
      change σ ++ List.ofFn (Fin.cons b τ) = (σ ++ [b]) ++ List.ofFn τ
      rw [List.ofFn_succ]
      simp
    simp_rw [hstep, sum_martingale d hm l]
    rw [Fintype.sum_bool]
    calc
      (2 : ℝ) ^ l * d (σ ++ [true]) + (2 : ℝ) ^ l * d (σ ++ [false])
        = (2 : ℝ) ^ l * (d (σ ++ [false]) + d (σ ++ [true])) := by ring
      _ = (2 : ℝ) ^ l * (2 * d σ) := by rw [← hm σ]
      _ = (2 : ℝ) ^ (l + 1) * d σ := by ring

end OMA.P_arxiv_2112_04451

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ _ ⟨hnonneg, hmart⟩ hdσ
  classical
  set l := OMA.S_arxiv_2112_04451.len δ k
  set good : Finset (Fin l → Bool) :=
    Finset.univ.filter fun τ => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  set bad : Finset (Fin l → Bool) :=
    Finset.univ.filter fun τ => ¬ (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  have hcard_sum : good.card + bad.card = 2 ^ l := by
    have hunion : good ∪ bad = Finset.univ := by
      ext τ
      simp [good, bad, lt_or_ge]
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro τ h1 h2
      simp [good, bad] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbad_sum : (bad.card : ℝ) * ((δ : ℝ) * d σ) ≤ ∑ τ ∈ bad, d (σ ++ List.ofFn τ) := by
    have hle : ∀ τ ∈ bad, (δ : ℝ) * d σ ≤ d (σ ++ List.ofFn τ) := by
      intro τ hτ
      have hnot : ¬ (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ) := (Finset.mem_filter.mp hτ).2
      linarith
    calc
      (bad.card : ℝ) * ((δ : ℝ) * d σ) = ∑ _τ ∈ bad, ((δ : ℝ) * d σ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ bad, d (σ ++ List.ofFn τ) := Finset.sum_le_sum hle
  have hsum_le : ∑ τ ∈ bad, d (σ ++ List.ofFn τ) ≤ (2 : ℝ) ^ l * d σ := by
    calc
      ∑ τ ∈ bad, d (σ ++ List.ofFn τ) ≤ ∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => hnonneg _)
      _ = (2 : ℝ) ^ l * d σ := OMA.P_arxiv_2112_04451.sum_martingale d hmart l σ
  have hδR : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδpos : (0 : ℝ) < (δ : ℝ) := by linarith
  have hbad_le : (bad.card : ℝ) ≤ (2 : ℝ) ^ l / (δ : ℝ) := by
    have h1 : (bad.card : ℝ) * ((δ : ℝ) * d σ) ≤ (2 : ℝ) ^ l * d σ := hbad_sum.trans hsum_le
    have h2 : (bad.card : ℝ) * (δ : ℝ) ≤ (2 : ℝ) ^ l := by
      nlinarith
    exact (le_div_iff₀ hδpos).mpr h2
  have hgood_ge : (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) ≤ (good.card : ℝ) := by
    have hcardR : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ l := by
      exact_mod_cast hcard_sum
    linarith [show (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) = (2 : ℝ) ^ l - (2 : ℝ) ^ l / (δ : ℝ) by ring]
  have hceilQ : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (l : ℚ) := Nat.le_ceil _
  have hceilR : ((k : ℝ) + 1) / (1 - 1 / (δ : ℝ)) ≤ (l : ℝ) := by exact_mod_cast hceilQ
  have hpos_factor : 0 < 1 - 1 / (δ : ℝ) := by
    have : 1 / (δ : ℝ) < 1 := (div_lt_one hδpos).mpr hδR
    linarith
  have hk_le_l : (k : ℝ) + 1 ≤ (l : ℝ) * (1 - 1 / (δ : ℝ)) :=
    (div_le_iff₀ hpos_factor).mp hceilR
  have hl_le_pow : (l : ℝ) ≤ (2 : ℝ) ^ l := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hk_le_good : (k : ℝ) ≤ (good.card : ℝ) := by
    calc
      (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      _ ≤ (l : ℝ) * (1 - 1 / (δ : ℝ)) := hk_le_l
      _ ≤ (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) := by nlinarith
      _ ≤ (good.card : ℝ) := hgood_ge
  exact_mod_cast hk_le_good
