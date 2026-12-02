import OMAStatements.S_arxiv_2610_40531

/-!
Proof of OMA.S_arxiv_2610_40531.main.

With `S_i = ∑_{j ≠ i} Â_ij` and `δ_i = (D_i - S_i)/(n-1)`, the off-diagonal entries are
`Â_ij + δ_i`. Every identity follows by splitting `∑_j` into the `j = i` term and
`∑_{j ≠ i}` (`Finset.add_sum_erase`), `#{j ≠ i} = n - 1`, and
`#{j ≠ i, z_j = ℓ} = n_ℓ - [z_i = ℓ]`.
-/

namespace OMA.P_arxiv_2610_40531

open OMA.S_arxiv_2610_40531

lemma corr_ne {n : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) {i j : Fin n}
    (h : i ≠ j) : corr Ahat D i j =
      Ahat i j + (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) := by
  simp [corr, h]

lemma card_erase {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hn, Nat.cast_one]

lemma sum_erase_corr {n : ℕ} (hn : 2 ≤ n) (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (i : Fin n) : ∑ j ∈ Finset.univ.erase i, corr Ahat D i j = D i := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Finset.sum_congr rfl (fun j hj => corr_ne Ahat D (Finset.ne_of_mem_erase hj).symm),
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_erase (by omega)]
  field_simp
  ring

end OMA.P_arxiv_2610_40531

open OMA.P_arxiv_2610_40531 OMA.S_arxiv_2610_40531 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40531.main := by
  intro n K hn Ahat D z
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hdiag : ∀ i, corr Ahat D i i = 0 := fun i => by simp [corr]
  have hrow : ∀ i, ∑ j, corr Ahat D i j = D i := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, zero_add,
      sum_erase_corr hn Ahat D i]
  have hfil : ∀ (i : Fin n) (l : Fin K), Finset.univ.filter (fun j => j ≠ i ∧ z j = l) =
      (Finset.univ.filter (fun j => z j = l)).erase i := by
    intro i l; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
  refine ⟨hdiag, hrow, ?_, ?_, ?_, ?_⟩
  · intro i l
    unfold blockCount
    rw [← Finset.sum_sub_distrib]
    have : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ z j = l),
        corr Ahat D i j - Ahat i j = (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [corr_ne Ahat D (Ne.symm hj.2.1)]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hfil, Finset.card_erase_eq_ite]
    by_cases hzi : z i = l
    · have hmem : i ∈ Finset.univ.filter (fun j => z j = l) := by simp [hzi]
      have hpos : 1 ≤ (Finset.univ.filter (fun j => z j = l)).card :=
        Finset.card_pos.2 ⟨i, hmem⟩
      rw [if_pos hmem, if_pos hzi, Nat.cast_sub hpos, Nat.cast_one]
      ring
    · have hmem : i ∉ Finset.univ.filter (fun j => z j = l) := by simp [hzi]
      rw [if_neg hmem, if_neg hzi]
      ring
  · intro i
    unfold blockCount
    have : ∀ l : Fin K, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ z j = l), corr Ahat D i j =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => z j = l), corr Ahat D i j := by
      intro l
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    simp_rw [this]
    rw [Finset.sum_fiberwise (Finset.univ.erase i) z (fun j => corr Ahat D i j),
      sum_erase_corr hn Ahat D i]
  · intro w i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, zero_mul, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [corr_ne Ahat D (Finset.ne_of_mem_erase hj).symm])]
    simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    ring
  · intro i j
    have hm : Ahat.mulVec (fun _ => 1) i = Ahat i i + ∑ j' ∈ Finset.univ.erase i, Ahat i j' := by
      simp only [Matrix.mulVec, dotProduct, mul_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hm]
    by_cases hij : i = j
    · subst hij
      rw [hdiag, if_pos rfl]
      field_simp
      ring
    · rw [corr_ne Ahat D hij, if_neg hij]
      field_simp
      ring
