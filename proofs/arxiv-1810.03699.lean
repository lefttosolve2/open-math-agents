import OMAStatements.S_arxiv_1810_03699
import Mathlib

open OMA.S_arxiv_1810_03699

namespace OMA.P_arxiv_1810_03699

open MvPolynomial Finset

/-- white stones `i ∈ W` with `i + 1 ∈ W`: the black stones that may be removed. -/
def adj (W : Finset ℕ) : Finset ℕ := W.filter (fun i => i + 1 ∈ W)

noncomputable def H (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ W ∈ (range k).powerset, X 0 ^ W.card * (1 + X 1) ^ (adj W).card

noncomputable def T (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ W ∈ (range k).powerset, X 0 ^ W.card * (1 + X 1) ^ (adj (insert k W)).card

lemma filter_eq (k : ℕ) (W : Finset ℕ) (hW : W ⊆ range k) :
    (range (k - 1)).powerset.filter (fun B => ∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W) = (adj W).powerset := by
  ext B
  simp only [mem_filter, mem_powerset, adj]
  constructor
  · rintro ⟨_, h⟩ i hi
    exact mem_filter.2 (h i hi)
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => mem_filter.1 (h hi)⟩
    have h2 := (mem_filter.1 (h hi)).2
    have := mem_range.1 (hW h2)
    exact mem_range.2 (by omega)

lemma pf_eq_H (k : ℕ) : partitionFunction k = H k := by
  unfold partitionFunction partitions H weight
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun W hW => ?_)
  have hW' : W ⊆ range k := mem_powerset.1 hW
  rw [← Finset.sum_filter, filter_eq k W hW']
  simp only []
  rw [← Finset.mul_sum]
  congr 1
  have := Finset.sum_pow_mul_eq_add_pow (X 1 : MvPolynomial (Fin 2) ℤ) 1 (adj W)
  simp only [one_pow, mul_one] at this
  rw [this, add_comm]

lemma adj_insert_succ (k : ℕ) (W : Finset ℕ) (hW : W ⊆ range k) :
    adj (insert (k + 1) W) = adj W := by
  ext i
  simp only [adj, mem_filter, mem_insert]
  have h1 : ∀ j ∈ W, j < k := fun j hj => mem_range.1 (hW hj)
  rcases em (i ∈ W) with hi | hi <;> rcases em (i + 1 ∈ W) with hi1 | hi1 <;>
    simp only [hi, hi1, or_true, or_false, and_true, and_false, true_and, false_and, iff_false, iff_true] <;>
    first | omega | (have := h1 _ hi; omega) | (have := h1 _ hi1; omega) |
      (have := h1 _ hi; have := h1 _ hi1; omega)

lemma adj_insert_succ_insert (k : ℕ) (W : Finset ℕ) (hW : W ⊆ range k) :
    adj (insert (k + 1) (insert k W)) = insert k (adj (insert k W)) := by
  ext i
  simp only [adj, mem_filter, mem_insert]
  have h1 : ∀ j ∈ W, j < k := fun j hj => mem_range.1 (hW hj)
  rcases em (i ∈ W) with hi | hi <;> rcases em (i + 1 ∈ W) with hi1 | hi1 <;>
    simp only [hi, hi1, or_true, or_false, and_true, and_false, true_and, false_and, iff_false, iff_true] <;>
    first | omega | (have := h1 _ hi; omega) | (have := h1 _ hi1; omega) |
      (have := h1 _ hi; have := h1 _ hi1; omega)

lemma not_mem_adj (k : ℕ) (W : Finset ℕ) (hW : W ⊆ range k) : k ∉ adj (insert k W) := by
  simp only [adj, mem_filter, mem_insert, not_and]
  intro _ h
  rcases h with h | h
  · omega
  · have := mem_range.1 (hW h); omega

lemma H_succ (k : ℕ) : H (k + 1) = H k + X 0 * T k := by
  unfold H T
  rw [range_add_one, sum_powerset_insert (by simp), mul_sum]
  congr 1
  refine sum_congr rfl (fun W hW => ?_)
  have hW' : W ⊆ range k := mem_powerset.1 hW
  have hk : k ∉ W := fun h => by have := mem_range.1 (hW' h); omega
  rw [card_insert_of_notMem hk]
  ring

lemma T_succ (k : ℕ) : T (k + 1) = H k + X 0 * (1 + X 1) * T k := by
  unfold H T
  rw [range_add_one, sum_powerset_insert (by simp), mul_sum]
  congr 1
  · refine sum_congr rfl (fun W hW => ?_)
    rw [adj_insert_succ k W (mem_powerset.1 hW)]
  · refine sum_congr rfl (fun W hW => ?_)
    have hW' : W ⊆ range k := mem_powerset.1 hW
    have hk : k ∉ W := fun h => by have := mem_range.1 (hW' h); omega
    rw [card_insert_of_notMem hk, adj_insert_succ_insert k W hW',
      card_insert_of_notMem (not_mem_adj k W hW')]
    ring

lemma H_zero : H 0 = 1 := by simp [H, adj]

lemma T_zero : T 0 = 1 := by simp [T, adj]

lemma H_one : H 1 = X 0 + 1 := by
  rw [H_succ, H_zero, T_zero]; ring

lemma H_rec (k : ℕ) : H (k + 2) = (1 + X 0 * (1 + X 1)) * H (k + 1) - X 0 * X 1 * H k := by
  have e1 := H_succ (k + 1)
  have e2 := T_succ k
  have e3 := H_succ k
  linear_combination e1 + X 0 * e2 - X 0 * (1 + X 1) * e3

lemma cassini (k : ℕ) : H (k + 2) * H k = X 0 ^ (k + 2) * X 1 ^ (k + 1) + H (k + 1) ^ 2 := by
  induction k with
  | zero =>
    have e := H_rec 0
    rw [H_one, H_zero] at e
    rw [e, H_one, H_zero]; ring
  | succ k ih =>
    have e1 := H_rec (k + 1)
    have e2 := H_rec k
    linear_combination (H (k + 1)) * e1 - H (k + 1 + 1) * e2 + X 0 * X 1 * ih

lemma constantCoeff_H (k : ℕ) : constantCoeff (H k) = 1 := by
  induction k with
  | zero => simp [H_zero]
  | succ k ih => rw [H_succ, map_add, map_mul, ih]; simp

lemma H_ne_zero (k : ℕ) : H k ≠ 0 := by
  intro h
  have := constantCoeff_H k
  rw [h, map_zero] at this
  exact zero_ne_one this

end OMA.P_arxiv_1810_03699

open OMA.P_arxiv_1810_03699 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03699.main := by
  have hG : ∀ k ≥ 2, partitionFunction k * partitionFunction (k - 2) =
      MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (k - 1) + partitionFunction (k - 1) ^ 2 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [pf_eq_H, show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
    rw [cassini]
  refine ⟨hG, fun F h0 h1 hrec => ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [h0, pf_eq_H, H_zero]
    | 1, _ => rw [h1, pf_eq_H, H_one]
    | m + 2, ih =>
      have e1 := hrec (m + 2) (by omega)
      have e2 := hG (m + 2) (by omega)
      simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at e1 e2
      rw [ih m (by omega), ih (m + 1) (by omega)] at e1
      have hne : partitionFunction m ≠ 0 := by rw [pf_eq_H]; exact H_ne_zero m
      exact mul_right_cancel₀ hne (e1.trans e2.symm)
