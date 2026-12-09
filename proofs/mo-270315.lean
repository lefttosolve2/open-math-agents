import OMAStatements.S_mo_270315

open OMA.S_mo_270315

theorem OMA.solution : type_of% @OMA.S_mo_270315.main := by
  intro N W I _ _ _ _ C push r d hne hcone flipped hflip
  have gen (i : I) : r i ∈ C ∧ push i (r i) = 0 :=
    (hcone i _).2 ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
  have hp := hflip _ (gen flipped).1 (gen flipped).2 (hne flipped)
  have hnot : ¬ RelPos C (push flipped) (-d) := fun h => lt_asymm hp (neg_pos.1 (h _ (gen flipped).1 (gen flipped).2 (hne flipped)))
  refine ⟨hnot, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    have hrel : RelPos C (push i) (-d) := by
      intro x hx hk hn
      obtain ⟨t, ht, rfl⟩ := (hcone i x).1 ⟨hx, hk⟩
      have ht' : t ≠ 0 := by
        intro h
        simp [h] at hn
      change 0 < -d (t • r i)
      rw [map_smul, smul_eq_mul, ← mul_neg]
      exact mul_pos (lt_of_le_of_ne ht (Ne.symm ht')) (neg_pos.mpr hi)
    refine ⟨hrel, ?_, ?_⟩
    · rintro rfl
      exact hnot hrel
    · intro x hx hk hk'
      by_contra hn
      exact lt_asymm (hflip x hx hk' hn) (neg_pos.1 (hrel x hx hk hn))
  · exact fun ⟨h, _, _⟩ => neg_pos.1 (h _ (gen i).1 (gen i).2 (hne i))
