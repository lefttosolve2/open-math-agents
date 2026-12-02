import OMAStatements.S_arxiv_2610_40531
import Mathlib

namespace OMA.S_arxiv_2610_40531

private lemma main_proof : ∀ (n K : ℕ), 2 ≤ n → ∀ (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (z : Fin n → Fin K),
    (∀ i, corr Ahat D i i = 0) ∧
    (∀ i, ∑ j, corr Ahat D i j = D i) ∧
    (∀ i l, blockCount (corr Ahat D) z i l - blockCount Ahat z i l =
      (((Finset.univ.filter (fun j => z j = l)).card : ℝ) - (if z i = l then 1 else 0)) /
        ((n : ℝ) - 1) * (D i - ∑ j ∈ Finset.univ.erase i, Ahat i j)) ∧
    (∀ i, ∑ l, blockCount (corr Ahat D) z i l = D i) ∧
    (∀ (w : Fin n → ℝ) (i : Fin n),
      (corr Ahat D).mulVec w i =
        Ahat.mulVec (fun j => w j - (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1)) i
        + D i * ((∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1))
        - Ahat i i * (w i - (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1))) ∧
    (∀ i j, corr Ahat D i j =
      (Ahat i j + (D i - Ahat.mulVec (fun _ => 1) i) / n)
      + (Ahat i i + (D i - Ahat.mulVec (fun _ => 1) i) / n) / ((n : ℝ) - 1)
      - (n : ℝ) / ((n : ℝ) - 1) * (if i = j then Ahat i i + (D i - Ahat.mulVec (fun _ => 1) i) / n
          else 0)) := by
  intro n K hn Ahat D z
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard_erase : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hdiag : ∀ i, corr Ahat D i i = 0 := fun i => by simp [corr]
  have hrow : ∀ i, ∑ j, corr Ahat D i j = D i := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_add]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        corr Ahat D i j = Ahat i j + (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [corr, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard_erase i]
    field_simp [hn1]
    ring
  refine ⟨hdiag, hrow, ?_, ?_, ?_, ?_⟩
  · intro i l
    unfold blockCount
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ z j = l),
        corr Ahat D i j - Ahat i j = (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_filter.mp hj).2.1.symm
      simp [corr, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hset : Finset.univ.filter (fun j => j ≠ i ∧ z j = l) =
        (Finset.univ.filter (fun j => z j = l)).erase i := by
      ext j
      simp [and_comm]
    rw [hset]
    have hcard : (((Finset.univ.filter (fun j => z j = l)).erase i).card : ℝ) =
        ((Finset.univ.filter (fun j => z j = l)).card : ℝ) - (if z i = l then 1 else 0) := by
      by_cases hzi : z i = l
      · have hmem : i ∈ Finset.univ.filter (fun j => z j = l) := by simp [hzi]
        have hpos : 1 ≤ (Finset.univ.filter (fun j => z j = l)).card := Finset.card_pos.mpr ⟨i, hmem⟩
        rw [Finset.card_erase_of_mem hmem, Nat.cast_sub hpos, Nat.cast_one, if_pos hzi]
      · have hnot : i ∉ Finset.univ.filter (fun j => z j = l) := by simp [hzi]
        rw [Finset.erase_eq_of_notMem hnot, if_neg hzi, sub_zero]
    rw [hcard]
    ring
  · intro i
    unfold blockCount
    have hfib : ∑ l : Fin K, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ z j = l), corr Ahat D i j =
        ∑ l : Fin K, ∑ j ∈ (Finset.univ.erase i).filter (fun j => z j = l), corr Ahat D i j := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    have := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_add] at this
    exact this
  · intro w i
    set wbar := (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1)
    have hsum_w : ∑ j ∈ Finset.univ.erase i, w j = ((n : ℝ) - 1) * wbar := by
      dsimp [wbar]; field_simp [hn1]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_mul, zero_add]
    have hL : ∑ j ∈ Finset.univ.erase i, corr Ahat D i j * w j =
        (∑ j ∈ Finset.univ.erase i, Ahat i j * w j) +
        (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') * wbar := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          corr Ahat D i j * w j =
            Ahat i j * w j + ((D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1)) * w j := by
        intro j hj
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [corr, hij, add_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w]
      field_simp [hn1]
    rw [hL]
    conv_rhs =>
      rw [← Finset.add_sum_erase (Finset.univ) (fun j => Ahat i j * (w j - wbar)) (Finset.mem_univ i)]
    have hR : ∑ j ∈ Finset.univ.erase i, Ahat i j * (w j - wbar) =
        (∑ j ∈ Finset.univ.erase i, Ahat i j * w j) -
        (∑ j ∈ Finset.univ.erase i, Ahat i j) * wbar := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hR]
    ring
  · intro i j
    have hmv : Ahat.mulVec (fun _ => 1) i = Ahat i i + ∑ j' ∈ Finset.univ.erase i, Ahat i j' := by
      simp only [Matrix.mulVec, dotProduct, mul_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hmv]
    unfold corr
    split_ifs with hij
    · subst hij; field_simp [hn0, hn1]; ring
    · field_simp [hn0, hn1]; ring

end OMA.S_arxiv_2610_40531

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40531.main := OMA.S_arxiv_2610_40531.main_proof
