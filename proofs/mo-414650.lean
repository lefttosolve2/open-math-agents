import OMAStatements.S_mo_414650

open OMA.S_mo_414650

private theorem exists_nonnegative_first_row {n : ℕ} (A : OrthogonalTernary (n + 1)) :
    ∃ B : OrthogonalTernary (n + 1),
      (∀ j, B.val 0 j = 0 ∨ B.val 0 j = 1) ∧ SignedPermutation A B := by
  let t : Fin (n + 1) → ℚ := fun j => if A.val 0 j = -1 then -1 else 1
  have ht j : t j = 1 ∨ t j = -1 := by
    dsimp [t]
    split <;> simp
  let B := A.val * Matrix.diagonal t
  have hB i j : B i j = A.val i j * t j := Matrix.mul_diagonal _ _ _ _
  have hdet : B.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero A.property.2.1
      (Finset.prod_ne_zero_iff.mpr fun j _ => (ht j).elim
        (fun h => by simp [h]) (fun h => by simp [h]))
  have hentry i j : B i j = -1 ∨ B i j = 0 ∨ B i j = 1 := by
    rw [hB]
    rcases A.property.1 i j with h | h | h <;>
      rcases ht j with h' | h' <;> norm_num [h, h']
  have horth i j (hij : i ≠ j) : ∑ k, B i k * B j k = 0 := by
    calc
      _ = ∑ k, A.val i k * A.val j k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hB, hB]
        rcases ht k with h | h <;> rw [h] <;> ring
      _ = 0 := A.property.2.2 i j hij
  refine ⟨⟨B, hentry, hdet, horth⟩, ?_, ?_⟩
  · intro j
    change B 0 j = 0 ∨ B 0 j = 1
    rw [hB]
    rcases A.property.1 0 j with h | h | h <;> norm_num [t, h]
  · refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 1, t, by simp, ht, ?_⟩
    intro i j
    simpa using hB i j

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  let R := {A : OrthogonalTernary (n + 1) // ∀ j, A.val 0 j = 0 ∨ A.val 0 j = 1}
  let encode (A : R) (j : Fin (n + 1)) : Fin 2 × (Fin n → Fin 3) :=
    (if A.val.val 0 j = 0 then 0 else 1,
      fun i => if A.val.val i.succ j = -1 then 0 else
        if A.val.val i.succ j = 0 then 1 else 2)
  have hinj : Function.Injective encode := by
    intro A B h
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · have e := congrArg (fun f => (f j).1.val) h
      change (if A.val.val 0 j = 0 then (0 : Fin 2) else 1).val =
        (if B.val.val 0 j = 0 then (0 : Fin 2) else 1).val at e
      rcases A.property j with ha | ha <;> rcases B.property j with hb | hb <;>
        (norm_num [ha, hb] at e <;> norm_num [ha, hb])
    · have e := congrArg (fun f => ((f j).2 k).val) h
      change (if A.val.val k.succ j = -1 then (0 : Fin 3) else
          if A.val.val k.succ j = 0 then 1 else 2).val =
        (if B.val.val k.succ j = -1 then (0 : Fin 3) else
          if B.val.val k.succ j = 0 then 1 else 2).val at e
      rcases A.val.property.1 k.succ j with ha | ha | ha <;>
        rcases B.val.property.1 k.succ j with hb | hb | hb <;>
        (norm_num [ha, hb] at e <;> norm_num [ha, hb])
  let : Finite R := Finite.of_injective encode hinj
  let quotient (A : R) := Quot.mk SignedPermutation A.val
  have hsurj : Function.Surjective quotient := by
    intro q
    induction q using Quot.inductionOn with
    | _ A =>
      obtain ⟨B, hB, hAB⟩ := exists_nonnegative_first_row A
      exact ⟨⟨B, hB⟩, (Quot.sound hAB).symm⟩
  calc
    _ ≤ Nat.card R := Nat.card_le_card_of_surjective quotient hsurj
    _ ≤ Nat.card (Fin (n + 1) → Fin 2 × (Fin n → Fin 3)) :=
      Nat.card_le_card_of_injective encode hinj
    _ = _ := by simp [Nat.card_eq_fintype_card, mul_pow, ← pow_mul]
