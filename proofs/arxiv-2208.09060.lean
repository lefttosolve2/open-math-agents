import OMAStatements.S_arxiv_2208_09060

open Set Matrix OMA.S_arxiv_2208_09060

noncomputable section

private theorem toral_card {n : ℕ} {P : Order n} (h : Toral n P) : 2 ≤ n := by
  induction h with
  | @start n P h =>
    have hc : (extreme P).ncard ≤ n := by simpa using (extreme P).ncard_le_card
    have hp : (extreme P).ncard = 2 ∨ (extreme P).ncard = 3 :=
      h.elim And.left And.left
    omega
  | @extend n m k Q S P _ _ hg ih =>
    obtain ⟨f, _, _⟩ := hg
    have hc : n ≤ k := by simpa using Fintype.card_le_of_injective f f.injective
    exact ih.trans hc

private abbrev exampleOrder : Order 3 where
  le i j := i = j ∨ (i = 0 ∧ j = 1)
  lt i j := (i = j ∨ (i = 0 ∧ j = 1)) ∧ ¬ (j = i ∨ (j = 0 ∧ i = 1))
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl i := Or.inl rfl
  le_trans := by
    intro a b c hab hbc
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (show (1 : Fin 3) ≠ 0 by decide) h |>.elim
  le_antisymm := by
    intro a b hab hba
    rcases hab with rfl | ⟨rfl, rfl⟩
    · rfl
    · rcases hba with h | ⟨h, _⟩
      · exact h.symm
      · exact (show (1 : Fin 3) ≠ 0 by decide) h |>.elim

private theorem order_entry (i j : Fin 3) :
    leRel exampleOrder i j ↔ i = j ∨ (i = 0 ∧ j = 1) := Iff.rfl

private theorem example_disconnected : ¬ (comparabilityGraph exampleOrder).Connected := by
  intro h
  have hreach := h.preconnected (2 : Fin 3) 0
  obtain ⟨v, hv⟩ := hreach.nonempty_neighborSet_left (by decide)
  change 2 ≠ v ∧ (leRel exampleOrder 2 v ∨ leRel exampleOrder v 2) at hv
  fin_cases v <;> simp [order_entry] at hv

private def exampleForm : Form 3 where
  toFun X := X 0 1 + X 2 2
  map_add' X Y := by simp [Matrix.add_apply]; ring
  map_smul' a X := by simp [Matrix.smul_apply, smul_eq_mul, mul_add]

private def centralMatrix : Mat 3 := fun i j =>
  if i = j then if i = 2 then -2 else 1 else 0
private def firstTest : Mat 3 := fun i j => if i = 0 ∧ j = 1 then 1 else 0
private def secondTest : Mat 3 := fun i j =>
  if i = j then if i = 0 then 1 else if i = 1 then -1 else 0 else 0

private theorem center_typeA : typeA exampleOrder centralMatrix := by
  constructor
  · intro i j hn
    fin_cases i <;> fin_cases j <;> simp [order_entry] at hn <;> simp [centralMatrix]
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_three, centralMatrix,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

private theorem firstTest_typeA : typeA exampleOrder firstTest := by
  constructor
  · intro i j hn
    fin_cases i <;> fin_cases j <;> simp [order_entry] at hn <;> simp [firstTest]
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_three, firstTest]

private theorem secondTest_typeA : typeA exampleOrder secondTest := by
  constructor
  · intro i j hn
    fin_cases i <;> fin_cases j <;> simp [order_entry] at hn <;> simp [secondTest]
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_three, secondTest,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem form_apply (X : Mat 3) : exampleForm X = X 0 1 + X 2 2 := rfl

private theorem entry_zero {X : Mat 3} (h : typeA exampleOrder X) (i j : Fin 3)
    (hij : ¬ (i = j ∨ (i = 0 ∧ j = 1))) : X i j = 0 :=
  h.1 i j (fun hle => hij ((order_entry i j).mp hle))

private theorem form_bracket (X Y : Mat 3) :
    exampleForm (bracket X Y) =
      (∑ i, X 0 i * Y i 1) - (∑ i, Y 0 i * X i 1) +
      ((∑ i, X 2 i * Y i 2) - (∑ i, Y 2 i * X i 2)) := by
  rw [form_apply]
  simp only [bracket, Matrix.sub_apply, Matrix.mul_apply]

private theorem example_radical (X : Mat 3) :
    radical exampleOrder exampleForm X ↔ ∃ z : ℂ, X = z • centralMatrix := by
  constructor
  · rintro ⟨hX, hrad⟩
    have hdiag : X 0 0 = X 1 1 := by
      have ht := hrad firstTest firstTest_typeA
      rw [form_bracket] at ht
      simpa [Fin.sum_univ_three, firstTest, sub_eq_zero] using ht
    have hoff : X 0 1 = 0 := by
      have ht := hrad secondTest secondTest_typeA
      rw [form_bracket] at ht
      simp [secondTest] at ht
      linear_combination -(1/2 : ℂ) * ht
    have htrace := hX.2
    change (∑ i : Fin 3, X i i) = 0 at htrace
    rw [Fin.sum_univ_three, ← hdiag] at htrace
    have hz : X 2 2 = X 0 0 * (-2) := by linear_combination htrace
    refine ⟨X 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centralMatrix, Matrix.smul_apply, smul_eq_mul, ← hdiag, hoff, hz]
    all_goals apply entry_zero hX; decide
  · rintro ⟨z, rfl⟩
    constructor
    · constructor
      · intro i j hij
        rw [Matrix.smul_apply, center_typeA.1 i j hij, smul_zero]
      · rw [Matrix.trace_smul, center_typeA.2, smul_zero]
    · intro Y _
      rw [form_bracket]
      simp [Matrix.smul_apply, smul_eq_mul, centralMatrix]
      ring

private theorem example_contact : contact exampleOrder := by
  refine ⟨exampleForm, centralMatrix, center_typeA, ?_, example_radical⟩
  rw [form_apply]
  norm_num [centralMatrix]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2208_09060.main) := by
  intro h
  have hc : Characterization := h
  have hn : naturallyLabeled exampleOrder := by
    intro i j hle
    rcases (order_entry i j).mp hle with rfl | ⟨rfl, rfl⟩
    · exact le_rfl
    · decide
  obtain ⟨a, b, A, B, _, ha, _, hb, e, _⟩ :=
    (hc.2 3 exampleOrder (by decide) hn example_disconnected).mp example_contact
  have hab : a + b = 3 := by simpa using Fintype.card_congr e
  have ha' := toral_card ha
  have hb' := toral_card hb
  omega
