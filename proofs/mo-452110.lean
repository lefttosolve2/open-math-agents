import OMAStatements.S_mo_452110

open Finset MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  classical
  let I := Fin m × Fin n
  let J := Σ k : Fin (min m n + 1), (Fin k.val ↪ Fin m) × (Fin k.val ↪ Fin n)
  let P (j : J) : MvPolynomial I K :=
    (Matrix.of fun i l => X (j.2.1 i, j.2.2 l)).det
  have hp (j : J) : P j ≠ 0 := by
    let entry (i : Fin j.1.val) (l : Fin j.1.val) : I := (j.2.1 i, j.2.2 l)
    let v (a : I) : K := if ∃ i : Fin j.1.val, entry i i = a then 1 else 0
    have hv (i l : Fin j.1.val) :
        v (entry i l) = (1 : Matrix (Fin j.1.val) (Fin j.1.val) K) i l := by
      by_cases h : i = l
      · subst l
        simp [v]
      · have hn : ¬ ∃ t : Fin j.1.val, entry t t = entry i l := by
          rintro ⟨t, ht⟩
          exact h ((j.2.1.injective (congrArg Prod.fst ht)).symm.trans
            (j.2.2.injective (congrArg Prod.snd ht)))
        simp [v, hn, h]
    have he : (eval v) (P j) = 1 := by
      unfold P
      rw [RingHom.map_det]
      have hmat : (eval v).mapMatrix (Matrix.of fun i l => X (j.2.1 i, j.2.2 l)) = 1 := by
        ext i l
        simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X] using hv i l
      rw [hmat, Matrix.det_one]
    intro h
    rw [h, map_zero] at he
    exact zero_ne_one he
  let Q := ∏ j : J, P j
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hp j
  obtain ⟨v, hv⟩ : ∃ v : I → K, eval v Q ≠ 0 := by
    by_contra! h
    apply hQ
    apply MvPolynomial.funext
    intro x
    simpa using h x
  refine ⟨Matrix.of fun i l => v (i, l), ?_⟩
  intro k rows cols
  have hm : k ≤ m := by simpa using Fintype.card_le_of_embedding rows
  have hn : k ≤ n := by simpa using Fintype.card_le_of_embedding cols
  let j : J := ⟨⟨k, Nat.lt_succ_of_le (le_min hm hn)⟩, rows, cols⟩
  have hj : eval v (P j) ≠ 0 := by
    change eval v (∏ j : J, P j) ≠ 0 at hv
    rw [map_prod] at hv
    exact prod_ne_zero_iff.mp hv j (mem_univ _)
  unfold P at hj
  rw [RingHom.map_det] at hj
  convert hj using 2
  ext i l
  simp [j]
