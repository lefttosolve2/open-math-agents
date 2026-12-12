import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2

-- Credit: @ywd05
-- Every four consecutive translates contain at most three points of a fixed
-- color. Summing over the cyclic group counts each color-class point four times.

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2.H2 := by
  classical
  intro p q hp g hfree s
  let e : ZMod p → ℕ := fun x => if g x = s then 1 else 0
  have hnot (x : ZMod p) :
      ¬ (g x = s ∧ g (x + 1) = s ∧ g (x + 2) = s ∧ g (x + 3) = s) := by
    rintro ⟨h0, h1, h2, h3⟩
    apply hfree
    refine ⟨x, 1, one_ne_zero, ?_⟩
    intro i hi
    interval_cases i
    · simp
    · simpa using h1.trans h0.symm
    · simpa using h2.trans h0.symm
    · simpa using h3.trans h0.symm
  have hlocal (x : ZMod p) :
      e x + e (x + 1) + e (x + 2) + e (x + 3) ≤ 3 := by
    have hx := hnot x
    dsimp only [e]
    split_ifs <;> simp_all
  have hshift (t : ZMod p) :
      (∑ x : ZMod p, e (x + t)) = ∑ x : ZMod p, e x :=
    Equiv.sum_comp (Equiv.addRight t) e
  have hsum :
      (∑ x : ZMod p, (e x + e (x + 1) + e (x + 2) + e (x + 3))) ≤
        ∑ _x : ZMod p, (3 : ℕ) :=
    Finset.sum_le_sum (fun x _ => hlocal x)
  simp only [Finset.sum_add_distrib] at hsum
  rw [hshift 1, hshift 2, hshift 3] at hsum
  have hcount : (∑ x : ZMod p, e x) =
      (Finset.univ.filter (fun x : ZMod p => g x = s)).card := by
    simp only [e, Finset.card_filter]
  rw [hcount] at hsum
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id] at hsum
  omega
