import OMAStatements.S_mo_306305

open MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_306305.main := by
  classical
  intro K _ s p hp hdist v
  have hsep (i j : Fin s) (hij : i ≠ j) :
      ∃ L : MvPolynomial (Fin 3) K,
        L.IsHomogeneous 1 ∧ eval (p j) L = 0 ∧ eval (p i) L = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, p j k ≠ 0 := by
      by_contra! hn
      exact hp j (funext hn)
    obtain ⟨l, hl⟩ : ∃ l, p j k * p i l - p j l * p i k ≠ 0 := by
      by_contra! hn
      apply hdist i j hij (p i k / p j k)
      funext l
      change p i l = (p i k / p j k) * p j l
      field_simp
      linear_combination hn l
    let L : MvPolynomial (Fin 3) K :=
      C (p j k) * X l + C (-p j l) * X k
    refine ⟨C ((p j k * p i l - p j l * p i k)⁻¹) * L, ?_, ?_, ?_⟩
    · exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).C_mul _
    · simp [L, mul_comm (p j k) (p j l)]
    · simp [L, ← sub_eq_add_neg, hl]
  choose L hL using hsep
  let Q (i : Fin s) := ∏ j ∈ univ.erase i, if h : i = j then 1 else L i j h
  have hQ (i : Fin s) : (Q i).IsHomogeneous (s - 1) := by
    have hcard : (univ.erase i).card = s - 1 := by simp
    rw [← hcard, Finset.card_eq_sum_ones]
    apply IsHomogeneous.prod
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simpa [hij] using (hL i j hij).1
  have hQeval (i j : Fin s) : eval (p j) (Q i) = if i = j then 1 else 0 := by
    simp only [Q, map_prod]
    split_ifs with hij
    · subst j
      apply Finset.prod_eq_one
      intro j hj
      have h : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simpa [h] using (hL i j h).2.2
    · have hj : j ∈ univ.erase i := by simp [Ne.symm hij]
      apply Finset.prod_eq_zero hj
      simpa [hij] using (hL i j hij).2.1
  refine ⟨∑ i, C (v i) * Q i, IsHomogeneous.sum _ _ _ (fun i _ => (hQ i).C_mul _), ?_⟩
  intro j
  simp only [map_sum, map_mul, eval_C, hQeval, mul_ite, mul_one, mul_zero]
  simp
