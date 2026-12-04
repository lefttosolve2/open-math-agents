import OMAStatements.S_mo_252461

open OMA.S_mo_252461 Set

private theorem OMA.cont_square_left :
    Continuous (fun p : ℝ × ℝ => if 2 * p.2 ≤ p.1 then (p.1, 4 * p.2 - p.1)
      else (3 * p.1 - 4 * p.2, p.1)) := by
  apply Continuous.if
  · intro p hp
    have h : 2 * p.2 = p.1 :=
      frontier_le_subset_eq (by fun_prop : Continuous (fun p : ℝ × ℝ => 2 * p.2))
        continuous_fst hp
    apply Prod.ext <;> dsimp <;> linarith
  · fun_prop
  · fun_prop

private theorem OMA.cont_square_right :
    Continuous (fun p : ℝ × ℝ => if p.2 ≤ 2 * p.1 then (-p.2, 4 * p.1 - 3 * p.2)
      else (p.2 - 4 * p.1, -p.2)) := by
  apply Continuous.if
  · intro p hp
    have h : p.2 = 2 * p.1 :=
      frontier_le_subset_eq continuous_snd
        (by fun_prop : Continuous (fun p : ℝ × ℝ => 2 * p.1)) hp
    apply Prod.ext <;> dsimp <;> linarith
  · fun_prop
  · fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold squarePower
    dsimp only
    apply ContinuousOn.if
    · intro p hp
      have hp₀ : 0 ≤ p.1 := hp.1.1.1
      have h : p.2 = p.1 := frontier_le_subset_eq continuous_snd continuous_fst hp.2
      rw [h]
      split_ifs with h₁ h₂
      all_goals apply Prod.ext <;> dsimp <;> linarith
    · exact OMA.cont_square_left.continuousOn
    · exact OMA.cont_square_right.continuousOn
  · ext q
    rcases q with ⟨u, v⟩
    constructor
    · rintro ⟨⟨x,y⟩, hp, hq⟩
      rcases hp with ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
      unfold squarePower at hq
      dsimp only at hq
      split_ifs at hq <;> cases hq <;>
        exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
          ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
    · rintro ⟨⟨hu₀,hu₁⟩,⟨hv₀,hv₁⟩⟩
      change -1 ≤ u at hu₀
      change u ≤ 1 at hu₁
      change -1 ≤ v at hv₀
      change v ≤ 1 at hv₁
      by_cases h₁ : -u ≤ v ∧ v ≤ u
      · refine ⟨(u, (v + u) / 4), ⟨⟨?_, ?_⟩,⟨?_, ?_⟩⟩, ?_⟩
        all_goals try (dsimp; linarith [h₁.1, h₁.2])
        unfold squarePower
        dsimp only
        rw [if_pos (by linarith [h₁.1, h₁.2]), if_pos (by linarith [h₁.2])]
        apply Prod.ext <;> dsimp <;> ring
      · by_cases h₂ : -v ≤ u ∧ u ≤ v
        · have hs : u < v := by
            by_contra! hn
            exact h₁ ⟨by linarith [h₂.1], hn⟩
          refine ⟨(v, (3 * v - u) / 4), ⟨⟨?_, ?_⟩,⟨?_, ?_⟩⟩, ?_⟩
          all_goals try (dsimp; linarith [h₂.1, h₂.2])
          unfold squarePower
          dsimp only
          rw [if_pos (by linarith [h₂.1]), if_neg (by linarith)]
          apply Prod.ext <;> dsimp <;> ring
        · by_cases h₃ : u ≤ v ∧ v ≤ -u
          · have hs : v < -u := by
              by_contra! hn
              exact h₂ ⟨by linarith, h₃.1⟩
            refine ⟨((v - 3 * u) / 4, -u), ⟨⟨?_, ?_⟩,⟨?_, ?_⟩⟩, ?_⟩
            all_goals try (dsimp; linarith [h₃.1, h₃.2])
            unfold squarePower
            dsimp only
            rw [if_neg (by linarith), if_pos (by linarith [h₃.1])]
            apply Prod.ext <;> dsimp <;> ring
          · push Not at h₁ h₂ h₃
            have hs₁ : v < u := by
              by_contra! hn
              have hneg := h₃ hn
              exact (not_lt_of_ge hn) (h₂ (by linarith))
            have hs₂ : u ≤ -v := by
              by_contra! hn
              exact (not_lt_of_ge hs₁.le) (h₁ (by linarith))
            refine ⟨((-v - u) / 4, -v), ⟨⟨?_, ?_⟩,⟨?_, ?_⟩⟩, ?_⟩
            all_goals try (dsimp; linarith)
            unfold squarePower
            dsimp only
            rw [if_neg (by linarith), if_neg (by linarith)]
            apply Prod.ext <;> dsimp <;> ring
  · norm_num [squarePower]
  · intro t ht
    have ht₀ := ht.1
    by_cases hz : t = 0
    · simp [hz]
    have hp : 0 < t := lt_of_le_of_ne ht₀ (Ne.symm hz)
    simp [squarePower, ht₀, not_le.mpr hp]
