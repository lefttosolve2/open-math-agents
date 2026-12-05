import OMAStatements.S_mo_268774

open Finset OMA.S_mo_268774

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268774.main) := by
  intro h
  let f (i : Fin 2) (s : Fin 3) : ℚ := if s.val = i.val + 1 then 1 else 0
  let r (i : Fin 2) (s : Fin 3) : ℚ := if i = 0 ∧ s = 0 then 1 / 6 else 3
  have hbin : ∀ i s, f i s = 0 ∨ f i s = 1 := by
    intro i s
    simp only [f]
    split <;> simp
  have hmean (i : Fin 2) : mean (f i) = 1 / 3 := by
    fin_cases i <;> unfold mean <;> dsimp only [f] <;> decide +kernel
  have hunif : ∀ e : ℚ, 0 < e →
      lhs f (fun _ _ => e) ≤ rhs f (fun _ _ => e) := by
    intro e _
    by_cases he : e < 2
    · have half : e / 2 < 1 := by linarith
      have hl : lhs f (fun _ _ => e) ≤ 9 := by
        have hc := Finset.card_le_card
          (Finset.filter_subset (fun s : Fin 3 => ∃ i : Fin 2,
            e < |mean (f i) - f i s|) Finset.univ)
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        exact Nat.mul_le_mul_left 3 hc
      let off := (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≠ p.2)
      have hoff : off.card = 6 := by decide
      have hsub : off ⊆ Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
          ∃ i : Fin 2, e / 2 < |f i p.2 - f i p.1|) := by
        rintro ⟨s, t⟩ hp
        have hne : s ≠ t := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        fin_cases s <;> fin_cases t
        all_goals first
          | exact (hne rfl).elim
          | exact ⟨0, by simpa [f] using half⟩
          | exact ⟨1, by simpa [f] using half⟩
      have hc := Finset.card_le_card hsub
      rw [hoff] at hc
      have hR : 12 ≤ rhs f (fun _ _ => e) := Nat.mul_le_mul_left 2 hc
      exact hl.trans ((by decide : 9 ≤ 12).trans hR)
    · have hempty : (Finset.univ.filter (fun s : Fin 3 =>
          ∃ i : Fin 2, e < |mean (f i) - f i s|)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro s hs
        obtain ⟨i, hlt⟩ := (Finset.mem_filter.mp hs).2
        have hb : |mean (f i) - f i s| ≤ 1 := by
          rw [hmean i]
          rcases hbin i s with hv | hv <;> rw [hv] <;> norm_num
        linarith
      unfold lhs
      rw [hempty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  have hr : ∀ i s, 0 < r i s := by
    intro i s
    simp only [r]
    split <;> norm_num
  have hbad : ¬ lhs f r ≤ rhs f r := by
    unfold lhs rhs mean
    dsimp only [f, r]
    decide +kernel
  exact hbad (h 3 2 (by decide) (by decide) f hbin hunif r hr)
