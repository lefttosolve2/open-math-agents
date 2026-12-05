import OMAStatements.S_mo_279527

-- Proof against a statement another account has sent (pull request 129659); not merged yet.
-- Take an assignment with all four piles nonempty minimizing the sum of squared pile weights.
-- If some pile b could not drop to pile a's weight by removing one coin, moving a positive coin
-- of b to a would keep all piles nonempty and strictly decrease the sum of squares.

open OMA.S_mo_279527

theorem OMA.update_279527 {n : ℕ} (w : Fin n → ℝ) (f : Fin n → Fin 4) (c : Fin n) (a t : Fin 4) :
    pileWeight w (Function.update f c a) t =
      pileWeight w f t - (if f c = t then w c else 0) + (if a = t then w c else 0) := by
  unfold pileWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hrest : ∑ x ∈ Finset.univ.erase c, (if Function.update f c a x = t then w x else 0) =
      ∑ x ∈ Finset.univ.erase c, (if f x = t then w x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Function.update_self]
  ring

theorem OMA.nonneg_279527 {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Fin n → Fin 4)
    (t : Fin 4) : 0 ≤ pileWeight w f t := by
  unfold pileWeight
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact hw x
  · exact le_refl 0

theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  classical
  intro n hn w hw
  let S : Finset (Fin n → Fin 4) := Finset.univ.filter (fun f => ∀ t : Fin 4, ∃ c, f c = t)
  let Φ : (Fin n → Fin 4) → ℝ := fun f => ∑ t, (pileWeight w f t) ^ 2
  have hS : S.Nonempty := by
    refine ⟨fun i => ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t
    refine ⟨⟨t.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [Nat.mod_eq_of_lt t.isLt]
  obtain ⟨f, hfS, hmin⟩ := Finset.exists_min_image S Φ hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hfS
  refine ⟨f, fun a b => ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨c0, hc0⟩ := hfS b
  have hWa := OMA.nonneg_279527 w hw f a
  have hgt0 := hcon c0 hc0
  have hab : a ≠ b := by
    rintro rfl
    have := hw c0
    linarith
  -- some coin of b has positive weight
  have hpos : ∃ c, f c = b ∧ 0 < w c := by
    by_contra hno
    push_neg at hno
    have hzero : pileWeight w f b = 0 := by
      unfold pileWeight
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with hx
      · exact le_antisymm (hno x hx) (hw x)
      · rfl
    have := hw c0
    linarith
  obtain ⟨c, hcb, hcpos⟩ := hpos
  have hgt := hcon c hcb
  set f' := Function.update f c a with hf'
  have hW : ∀ t, pileWeight w f' t =
      pileWeight w f t - (if b = t then w c else 0) + (if a = t then w c else 0) := by
    intro t; rw [hf', OMA.update_279527, hcb]
  -- f' keeps all piles nonempty
  have hf'S : f' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t
    by_cases htb : t = b
    · subst htb
      by_contra hno
      push_neg at hno
      have hrest : pileWeight w f t = w c := by
        unfold pileWeight
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), if_pos hcb]
        have : ∑ x ∈ Finset.univ.erase c, (if f x = t then w x else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hxc := Finset.ne_of_mem_erase hx
          rw [if_neg]
          intro hfx
          apply hno x
          rw [hf', Function.update_of_ne hxc, hfx]
        rw [this, add_zero]
      linarith
    · obtain ⟨x, hx⟩ := hfS t
      have hxc : x ≠ c := by
        rintro rfl
        exact htb (hx.symm.trans hcb)
      exact ⟨x, by rw [hf', Function.update_of_ne hxc, hx]⟩
  have hle := hmin f' hf'S
  have hdiff : Φ f' - Φ f =
      ((pileWeight w f b - w c) ^ 2 - (pileWeight w f b) ^ 2) +
        ((pileWeight w f a + w c) ^ 2 - (pileWeight w f a) ^ 2) := by
    simp only [Φ]
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add b a (Ne.symm hab)]
    · rw [hW b, hW a]
      simp [hab, Ne.symm hab]
    · intro t ⟨htb, hta⟩
      rw [hW t, if_neg (Ne.symm htb), if_neg (Ne.symm hta)]
      ring
  have : Φ f' - Φ f < 0 := by
    rw [hdiff]
    nlinarith
  linarith
