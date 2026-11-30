import OMAStatements.S_arxiv_2610_40531
import Mathlib

open OMA.S_arxiv_2610_40531

namespace OMA.P_arxiv_2610_40531
end OMA.P_arxiv_2610_40531

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40531.main := by
  intro n K hn Ahat D z
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ n := by omega
    push_cast [this]
    ring
  -- row sum over all j equals 0 at diagonal + sum over erase
  have hrow : ∀ (f : Fin n → ℝ) (i : Fin n), ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j := by
    intro f i
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hcorr_off : ∀ i j, i ≠ j → corr Ahat D i j =
      Ahat i j + (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) := by
    intro i j hij
    simp [corr, hij]
  have hsum_erase : ∀ i, ∑ j ∈ Finset.univ.erase i, corr Ahat D i j =
      D i := by
    intro i
    rw [Finset.sum_congr rfl (fun j hj => hcorr_off i j (Finset.ne_of_mem_erase hj).symm)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard i]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [corr]
  · intro i
    rw [hrow _ i, hsum_erase i]
    simp [corr]
  · intro i l
    unfold blockCount
    rw [← Finset.sum_sub_distrib]
    have hfil : Finset.univ.filter (fun j => j ≠ i ∧ z j = l) =
        (Finset.univ.filter (fun j => z j = l)).erase i := by
      ext j; simp [Finset.mem_erase, and_comm]
    have key : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ z j = l),
        corr Ahat D i j - Ahat i j =
          (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) := by
      intro j hj
      simp only [Finset.mem_filter] at hj
      rw [hcorr_off i j (Ne.symm hj.2.1)]
      ring
    rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, hfil]
    by_cases hzi : z i = l
    · have hmem : i ∈ Finset.univ.filter (fun j => z j = l) := by simp [hzi]
      rw [Finset.card_erase_of_mem hmem, if_pos hzi]
      have : 1 ≤ (Finset.univ.filter (fun j => z j = l)).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      push_cast [this]
      ring
    · have hmem : i ∉ Finset.univ.filter (fun j => z j = l) := by simp [hzi]
      rw [Finset.erase_eq_of_notMem hmem, if_neg hzi]
      ring
  · intro i
    unfold blockCount
    rw [← hsum_erase i]
    rw [← Finset.sum_fiberwise (Finset.univ.erase i) z (fun j => corr Ahat D i j)]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr
    · ext j; simp [Finset.mem_erase, and_comm]
    · intro _ _; rfl
  · intro w i
    simp only [Matrix.mulVec, dotProduct]
    set wb := (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1) with hwb
    rw [hrow (fun j => corr Ahat D i j * w j) i, hrow (fun j => Ahat i j * (w j - wb)) i]
    simp only [corr, if_true]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj).symm])]
    simp only [add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hw : ∑ j ∈ Finset.univ.erase i, w j = wb * ((n : ℝ) - 1) := by
      rw [hwb]; field_simp
    rw [hw]
    field_simp
    ring
  · intro i j
    simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [hrow (fun j => Ahat i j) i]
    by_cases hij : i = j
    · subst hij
      simp only [corr, if_true]
      field_simp
      ring
    · rw [hcorr_off i j hij, if_neg hij]
      field_simp
      ring
