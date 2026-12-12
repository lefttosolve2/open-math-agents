import OMAReductions.R_mo_114646_R3_H2_R1

/-!
# Coupling four binary exposures by a single-coordinate update

Credit: @tyagishubham177

At each level the possible next states are the all-zero extension
and the four extensions with one hit. The gain from any one hit
is bounded by the slack of the all-zero extension.
-/

open Finset

private lemma four_blend (a b p : Fin 4 → ℚ)
    (h0 : ∑ i, a i ≤ 1)
    (h1 : ∀ i, (∑ j, if j = i then b j else a j) ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    ∑ i, (a i + p i * (b i - a i)) ≤ 1 := by
  have gain (i : Fin 4) : b i - a i ≤ 1 - ∑ j, a j := by
    have heq : (∑ j, if j = i then b j else a j) =
        (∑ j, a j) + (b i - a i) := by
      calc
        _ = ∑ j, (a j + if j = i then b j - a j else 0) := by
          refine sum_congr rfl ?_
          intro j _
          by_cases h : j = i <;> simp [h] <;> ring
        _ = _ := by rw [sum_add_distrib]; simp
    linarith only [h1 i, heq]
  rw [sum_add_distrib]
  have hb : (∑ i, p i * (b i - a i)) ≤ 1 - ∑ j, a j := by
    calc
      _ ≤ ∑ i, p i * (1 - ∑ j, a j) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (gain i) (hp i))
      _ = (∑ i, p i) * (1 - ∑ j, a j) := (sum_mul _ _ _).symm
      _ ≤ 1 * (1 - ∑ j, a j) := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h0)
      _ = _ := one_mul _
  linarith only [hb]

theorem OMA.solution : OMA.R_mo_114646_R3_H2_R1.H1 := by
  intro D u p splitLaw budget terminal
  have bound (k : ℕ) : ∀ E ⊆ D, D.card ≤ E.card + k →
      ∀ X : Fin 4 → Finset (ℕ × ℕ), (∀ i, X i ⊆ E) →
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) → ∑ i, u E (X i) ≤ 1 := by
    induction k with
    | zero =>
      intro E hE hsize
      have he : E = D := eq_of_subset_of_card_le hE (by omega)
      rw [he]
      exact terminal
    | succ k ih =>
      intro E hE hsize X hx hd
      by_cases he : E = D
      · subst E
        exact terminal X hx hd
      obtain ⟨d, hdD, hdE⟩ : ∃ d ∈ D, d ∉ E := by
        by_contra! h
        exact he (Finset.Subset.antisymm hE (fun ⦃d⦄ hd' => h d hd'))
      have step := ih (insert d E) (insert_subset_iff.mpr ⟨hdD, hE⟩)
        (by rw [card_insert_of_notMem hdE]; omega)
      have extX (i : Fin 4) : X i ⊆ insert d E := (hx i).trans (subset_insert _ _)
      have law (i : Fin 4) := splitLaw E hE d hdD hdE (X i) (hx i)
      calc
        _ = ∑ i, (u (insert d E) (X i) + p E d (X i) *
            (u (insert d E) (insert d (X i)) - u (insert d E) (X i))) :=
          sum_congr rfl (fun i _ => (law i).2)
        _ ≤ 1 := by
          refine four_blend (fun i => u (insert d E) (X i))
            (fun i => u (insert d E) (insert d (X i))) (fun i => p E d (X i))
            (step X extX hd) ?_ (fun i => (law i).1) (budget E hE d hdD hdE X hx hd)
          intro i
          let Y := fun j : Fin 4 => if j = i then insert d (X j) else X j
          have hy (j : Fin 4) : Y j ⊆ insert d E := by
            by_cases h : j = i
            · rw [show Y j = insert d (X j) from if_pos h]
              exact insert_subset_iff.mpr ⟨mem_insert_self _ _, extX j⟩
            · rw [show Y j = X j from if_neg h]
              exact extX j
          have old (j : Fin 4) (z : ℕ × ℕ) (hz : z ∈ Y j) : z ∈ X j ∨ (z = d ∧ j = i) := by
            by_cases h : j = i
            · rw [show Y j = insert d (X j) from if_pos h] at hz
              rcases mem_insert.mp hz with e | e
              · exact Or.inr ⟨e, h⟩
              · exact Or.inl e
            · exact Or.inl (by simpa only [Y, if_neg h] using hz)
          have hy' (j l : Fin 4) (hjl : j ≠ l) : Disjoint (Y j) (Y l) := by
            refine disjoint_left.mpr ?_
            intro z hz hw
            rcases old j z hz with h | ⟨hz', eq⟩
            · rcases old l z hw with h' | ⟨hz', _⟩
              · exact disjoint_left.mp (hd j l hjl) h h'
              · subst z
                exact hdE (hx j h)
            · subst z
              rcases old l d hw with h' | ⟨_, eq'⟩
              · exact hdE (hx l h')
              · exact hjl (eq.trans eq'.symm)
          apply le_trans _ (step Y hy hy')
          apply le_of_eq
          refine sum_congr rfl ?_
          intro j _
          by_cases h : j = i <;> simp [Y, h]
  have h := bound D.card ∅ (empty_subset _) (by simp)
    (fun _ => ∅) (fun _ => empty_subset _) (by intros; simp)
  simpa [sum_const, nsmul_eq_mul] using h
