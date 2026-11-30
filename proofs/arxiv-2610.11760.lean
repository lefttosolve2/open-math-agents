import OMAStatements.S_arxiv_2610_11760
import Mathlib

open OMA.S_arxiv_2610_11760

namespace OMA.P_arxiv_2610_11760

theorem expand (m : ℕ) (hm : 2 ≤ m) (A B : Fin m → ℝ) (δ : ℝ) :
    ∏ ℓ, (A ℓ + δ * B ℓ) =
      ∏ ℓ, A ℓ + δ * ∑ r, B r * ∏ ℓ ∈ Finset.univ.erase r, A ℓ + remainder m A B δ := by
  classical
  have h1 : ∏ ℓ, (A ℓ + δ * B ℓ) = ∑ k ∈ Finset.range (m + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, δ ^ k * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
    simp_rw [add_comm (A _) (δ * B _)]
    rw [Finset.prod_add, Finset.powerset_card_biUnion, Finset.sum_biUnion
      (fun i _ j _ hij => Finset.pairwise_disjoint_powersetCard _ hij)]
    simp only [Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, hS.2, Finset.compl_eq_univ_sdiff]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
  have hR : remainder (n + 2) A B δ = ∑ k ∈ Finset.range (n + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin (n+2))).powersetCard (k + 1 + 1),
        δ ^ (k + 1 + 1) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
    unfold remainder
    rw [Finset.mul_sum]
    have : Finset.Icc 2 (n + 2) = Finset.Ico 2 (n + 3) := rfl
    rw [this, Finset.sum_Ico_eq_sum_range]
    simp only [show n + 3 - 2 = n + 1 by omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, show 2 + k = k + 1 + 1 by omega]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show k + 1 + 1 - 2 = k by omega]
    ring
  rw [hR]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, pow_zero, Finset.prod_empty,
    one_mul, Finset.compl_empty, zero_add, pow_one]
  rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
  have h2 : ∀ r : Fin (n+2), ({r} : Finset (Fin (n+2)))ᶜ = Finset.univ.erase r := by
    intro r; ext x; simp
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, h2]
  have h3 : ∑ x : Fin (n+2), δ * B x * ∏ ℓ ∈ Finset.univ.erase x, A ℓ =
      ∑ i : Fin (n+2), δ * (B i * ∏ ℓ ∈ Finset.univ.erase i, A ℓ) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h3]
  ring

theorem bound (m : ℕ) (A B : Fin m → ℝ) (MA MB δ : ℝ) (hA : ∀ ℓ, |A ℓ| ≤ MA)
    (hB : ∀ ℓ, |B ℓ| ≤ MB) (hδ : |δ| ≤ 1) :
    |remainder m A B δ| ≤
      δ ^ 2 * ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℝ) * MB ^ k * MA ^ (m - k) := by
  classical
  unfold remainder
  rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard : ((Finset.univ : Finset (Fin m)).powersetCard k).card = m.choose k := by
    simp
  have key : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      |δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ| ≤ MB ^ k * MA ^ (m - k) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [abs_mul, abs_mul, abs_pow, Finset.abs_prod, Finset.abs_prod]
    have e1 : |δ| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg δ) hδ
    have e2 : ∏ j ∈ S, |B j| ≤ MB ^ k := by
      rw [← hS.2, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hB j)
    have e3 : ∏ ℓ ∈ Sᶜ, |A ℓ| ≤ MA ^ (m - k) := by
      rw [show m - k = Sᶜ.card by rw [Finset.card_compl, Fintype.card_fin, hS.2],
        ← Finset.prod_const]
      exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hA j)
    have p1 : 0 ≤ ∏ j ∈ S, |B j| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    have p2 : 0 ≤ ∏ ℓ ∈ Sᶜ, |A ℓ| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    have p3 : 0 ≤ MB ^ k := p1.trans e2
    calc |δ| ^ (k - 2) * (∏ j ∈ S, |B j|) * ∏ ℓ ∈ Sᶜ, |A ℓ|
        ≤ 1 * MB ^ k * MA ^ (m - k) := by
          gcongr
      _ = MB ^ k * MA ^ (m - k) := by ring
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, MB ^ k * MA ^ (m - k) :=
        Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring

end OMA.P_arxiv_2610_11760

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760.main := by
  intro m hm A B MA MB δ _ _ hA hB hδ
  exact ⟨OMA.P_arxiv_2610_11760.expand m hm A B δ,
    OMA.P_arxiv_2610_11760.bound m A B MA MB δ hA hB hδ⟩
