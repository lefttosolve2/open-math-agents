import OMAStatements.S_mo_195303

open OMA.S_mo_195303

theorem OMA.solution : type_of% @OMA.S_mo_195303.main := by
  intro U J _ _ _ cover s
  classical
  have criterion (I : Finset J) :
      (∀ u : U, ∃ i ∈ I, u ∈ cover i) ↔
        (∑ x ∈ retained cover I, weight x) / (retained cover I).card ≤ 1 := by
    constructor
    · intro h
      have he : retained cover I = {none} := by
        ext x
        cases x with
        | none => simp [retained]
        | some u =>
          obtain ⟨i, hi, hui⟩ := h u
          simp [retained, show ¬ (∀ j ∈ I, u ∉ cover j) from fun H => H i hi hui]
      norm_num [he, weight]
    · intro h u
      by_contra! hu
      let T := retained cover I
      have hn : none ∈ T := by simp [T, retained]
      have hs : some u ∈ T := by simpa [T, retained] using hu
      have hpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hn⟩
      have hle := (div_le_iff₀ hpos).mp h
      have hlt : ∑ x ∈ T, (1 : ℝ) < ∑ x ∈ T, weight x := by
        refine Finset.sum_lt_sum (fun x _ => ?_) ⟨some u, hs, by norm_num [weight]⟩
        cases x <;> norm_num [weight]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hlt hle
      exact (not_lt_of_ge hle) hlt
  exact ⟨fun ⟨I, hn, hc, h⟩ => ⟨I, hn, hc, (criterion I).mp h⟩,
    fun ⟨I, hn, hc, h⟩ => ⟨I, hn, hc, (criterion I).mpr h⟩⟩
