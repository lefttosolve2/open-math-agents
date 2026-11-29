import OMAStatements.S_arxiv_1810_03178
import Mathlib

-- Lemma 4.1 and Claim 4.2 of arXiv:1810.03178. Instead of the bubble sort argument of the paper we
-- count ranks: if the i-th sorted entry is at least v then at most i entries are below v, and if it
-- is at most v then at least i+1 entries are at most v. The pointwise bound follows at once. For
-- the strict count we compare, for each value v, the positions where both sorted sequences equal v
-- with the positions j where x j = y j = v.

namespace OMA.Proof_arxiv_1810_03178
open Finset OMA.S_arxiv_1810_03178

lemma mono {n : ℕ} (x : Fin n → ℚ) : Monotone (sorted x) := Tuple.monotone_sort x

lemma card_perm {n : ℕ} (x : Fin n → ℚ) (P : ℚ → Prop) [DecidablePred P] :
    (univ.filter (fun k => P (sorted x k))).card = (univ.filter (fun j => P (x j))).card := by
  apply Finset.card_bij (fun k _ => Tuple.sort x k)
  · intro k hk; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
  · intro a _ b _ hab; exact (Tuple.sort x).injective hab
  · intro j hj
    refine ⟨(Tuple.sort x).symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    show P (x ((Tuple.sort x) ((Tuple.sort x).symm j)))
    rw [Equiv.apply_symm_apply]; exact (mem_filter.mp hj).2

lemma rank_lt {n : ℕ} (x : Fin n → ℚ) (i : Fin n) (v : ℚ) (hv : v ≤ sorted x i) :
    (univ.filter (fun j => x j < v)).card ≤ i.val := by
  rw [← card_perm x (fun t => t < v)]
  calc _ ≤ (Finset.Iio i).card := by
        apply card_le_card
        intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        rw [mem_Iio]
        by_contra hc
        exact absurd (lt_of_le_of_lt (hv.trans (mono x (not_lt.mp hc))) hk) (lt_irrefl _)
    _ = i.val := Fin.card_Iio i

lemma rank_le {n : ℕ} (x : Fin n → ℚ) (i : Fin n) (v : ℚ) (hv : sorted x i ≤ v) :
    i.val + 1 ≤ (univ.filter (fun j => x j ≤ v)).card := by
  rw [← card_perm x (fun t => t ≤ v)]
  calc i.val + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
    _ ≤ _ := by
        apply card_le_card
        intro k hk
        rw [mem_Iic] at hk
        simp only [mem_filter, mem_univ, true_and]
        exact (mono x hk).trans hv

lemma pointwise {n : ℕ} (x y : Fin n → ℚ) (h : ∀ i, x i ≤ y i) (i : Fin n) :
    sorted x i ≤ sorted y i := by
  by_contra hc
  push Not at hc
  have h1 := rank_le y i (sorted y i) le_rfl
  have h2 : (univ.filter (fun j => y j ≤ sorted y i)).card ≤
      (univ.filter (fun j => x j < sorted x i)).card :=
    card_le_card (fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt ((h j).trans hj) hc)
  have h3 := rank_lt x i (sorted x i) le_rfl
  omega

lemma fiber {n : ℕ} (x y : Fin n → ℚ) (h : ∀ i, x i ≤ y i) (v : ℚ) :
    (univ.filter (fun i => sorted x i = sorted y i ∧ sorted x i = v)).card ≤
      (univ.filter (fun j => x j = y j ∧ x j = v)).card := by
  have hd : (univ.filter (fun j => y j ≤ v)).card ≤ (univ.filter (fun j => x j < v)).card +
      (univ.filter (fun j => x j = y j ∧ x j = v)).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    rcases lt_or_eq_of_le ((h j).trans hj) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨le_antisymm (h j) (by rw [h1]; exact hj), h1⟩
  have hS : (univ.filter (fun i => sorted x i = sorted y i ∧ sorted x i = v)).card ≤
      (Finset.Ico (univ.filter (fun j => x j < v)).card
        (univ.filter (fun j => y j ≤ v)).card).card := by
    apply card_le_card_of_injOn (fun i => i.val)
    · intro i hi
      have hi := (mem_filter.mp (mem_coe.mp hi)).2
      simp only [coe_Ico, Set.mem_Ico]
      exact ⟨rank_lt x i v hi.2.ge, rank_le y i v (by rw [← hi.1, hi.2])⟩
    · exact fun a _ b _ hab => Fin.val_injective hab
  rw [Nat.card_Ico] at hS
  omega

lemma eqcount {n : ℕ} (x y : Fin n → ℚ) (h : ∀ i, x i ≤ y i) :
    (univ.filter (fun i => sorted x i = sorted y i)).card ≤
      (univ.filter (fun j => x j = y j)).card := by
  have hx : ∀ i ∈ univ.filter (fun i => sorted x i = sorted y i), sorted x i ∈ univ.image x := by
    intro i _; simp [sorted]
  have hy : ∀ j ∈ univ.filter (fun j => x j = y j), x j ∈ univ.image x := by intro j _; simp
  rw [card_eq_sum_card_fiberwise hx, card_eq_sum_card_fiberwise hy]
  apply sum_le_sum
  intro v _
  simpa only [filter_filter] using fiber x y h v

lemma strict_eq {n : ℕ} (u w : Fin n → ℚ) (h : ∀ i, u i ≤ w i) :
    (univ.filter (fun i => u i < w i)).card + (univ.filter (fun i => u i = w i)).card = n := by
  have key : ∀ i, (if u i < w i then 1 else 0) + (if u i = w i then 1 else 0) = 1 := by
    intro i
    rcases (h i).lt_or_eq with h1 | h1
    · simp [h1, h1.ne]
    · simp [h1]
  rw [card_filter, card_filter, ← sum_add_distrib, sum_congr rfl (fun i _ => key i)]
  simp

end OMA.Proof_arxiv_1810_03178

open Finset OMA.S_arxiv_1810_03178 OMA.Proof_arxiv_1810_03178 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03178.main := by
  intro n x y h
  have hp := pointwise x y h
  have hc : (univ.filter (fun i => x i < y i)).card ≤
      (univ.filter (fun i => sorted x i < sorted y i)).card := by
    have h1 := strict_eq x y h
    have h2 := strict_eq (sorted x) (sorted y) hp
    have h3 := eqcount x y h
    omega
  refine ⟨hp, hc, fun hn => ?_⟩
  have hpos : (0 : ℚ) < (n : ℚ) - 2 := by
    have : (5 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨?_, fun h3 => ?_⟩
  · unfold tA; exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hp i) hpos.le
  · unfold tA
    apply div_lt_div_of_pos_right _ hpos
    apply sum_lt_sum (fun i _ => hp i)
    by_contra hne
    push Not at hne
    have h4 : (univ.filter (fun i => sorted x i < sorted y i)).card ≤
        ({0, n - 1} : Finset ℕ).card := by
      apply card_le_card_of_injOn (fun i => i.val)
      · intro i hi
        have hi := (mem_filter.mp (mem_coe.mp hi)).2
        have h5 := hne i
        simp only [mem_filter, mem_univ, true_and] at h5
        have hi2 := i.isLt
        by_contra hc2
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] at hc2
        exact absurd hi (not_lt.mpr (h5 ⟨by omega, by omega⟩))
      · exact fun a _ b _ hab => Fin.val_injective hab
    have h6 := card_le_two (a := 0) (b := n - 1)
    omega
