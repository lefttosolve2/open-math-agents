import OMAStatements.S_mo_306305

namespace OMA.X_mo_306305

open MvPolynomial

lemma sep {K : Type} [Field K] (u w : Fin 3 → K) (hw : w ≠ 0) (hu : ∀ a : K, u ≠ a • w) :
    ∃ c : Fin 3 → K, ∑ k, c k * w k = 0 ∧ ∑ k, c k * u k ≠ 0 := by
  by_contra H
  push Not at H
  have m01 := H ![w 1, -w 0, 0] (by simp [Fin.sum_univ_three]; ring)
  have m02 := H ![w 2, 0, -w 0] (by simp [Fin.sum_univ_three]; ring)
  have m12 := H ![0, w 2, -w 1] (by simp [Fin.sum_univ_three]; ring)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at m01 m02 m12
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  apply hu (u k / w k)
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hk]
  fin_cases k <;> fin_cases i <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢) <;>
    (first | ring1 | linear_combination m01 | linear_combination (-1 : K) * m01 | linear_combination m02 | linear_combination (-1 : K) * m02 | linear_combination m12 | linear_combination (-1 : K) * m12)

end OMA.X_mo_306305

open MvPolynomial OMA.X_mo_306305 in
theorem OMA.solution : type_of% @OMA.S_mo_306305.main := by
  intro K _ s p hp0 hpp v
  classical
  have hsep : ∀ i j, i ≠ j → ∃ c : Fin 3 → K, ∑ k, c k * p j k = 0 ∧ ∑ k, c k * p i k ≠ 0 :=
    fun i j hij => sep (p i) (p j) (hp0 j) (hpp i j hij)
  choose! c hc using hsep
  let ℓ : Fin s → Fin s → MvPolynomial (Fin 3) K := fun i j => ∑ k, C (c i j k) * X k
  have evalℓ : ∀ i j q, eval q (ℓ i j) = ∑ k, c i j k * q k := by
    intro i j q; simp [ℓ]
  let g : Fin s → MvPolynomial (Fin 3) K := fun i => ∏ j ∈ Finset.univ.erase i, ℓ i j
  have hgi : ∀ i, eval (p i) (g i) ≠ 0 := by
    intro i
    simp only [g, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [evalℓ]
    exact (hc i j (Finset.ne_of_mem_erase hj).symm).2
  have hgk : ∀ i k, k ≠ i → eval (p k) (g i) = 0 := by
    intro i k hki
    simp only [g, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩) ?_
    rw [evalℓ]
    exact (hc i k (Ne.symm hki)).1
  refine ⟨∑ i, C (v i / eval (p i) (g i)) * g i, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.C_mul
    have := IsHomogeneous.prod (Finset.univ.erase i) (ℓ i) (fun _ => 1)
      (fun j _ => IsHomogeneous.sum _ _ _ (fun k _ => isHomogeneous_C_mul_X _ _))
    simpa [Finset.card_erase_of_mem] using this
  · intro i
    rw [map_sum, Finset.sum_eq_single i]
    · simp only [map_mul, eval_C]
      field_simp [hgi i]
    · intro b _ hb
      simp [hgk b i (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_univ i) h
