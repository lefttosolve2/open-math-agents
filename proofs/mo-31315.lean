import OMAStatements.S_mo_31315

-- Credit: @Oceanswave
/-! Direct proof of `mo-31315`: every planar set of diameter at most `1` lies in a unit square, which has squared diameter at most `2`. -/

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨0, 0, Set.empty_subset _⟩
    · have hle : ∀ u v : OMA.S_mo_31315.Point, OMA.S_mo_31315.sqDist u v ≤ 1 →
          u.1 - 1 ≤ v.1 ∧ u.2 - 1 ≤ v.2 := fun u v h => by
        dsimp only [OMA.S_mo_31315.sqDist] at h
        refine ⟨by linarith [sq_nonneg (u.1 - v.1 - 1), sq_nonneg (u.2 - v.2),
            show (u.1 - v.1) ^ 2 = (u.1 - v.1 - 1) ^ 2 + 2 * (u.1 - v.1) - 1 by ring],
          by linarith [sq_nonneg (u.2 - v.2 - 1), sq_nonneg (u.1 - v.1),
            show (u.2 - v.2) ^ 2 = (u.2 - v.2 - 1) ^ 2 + 2 * (u.2 - v.2) - 1 by ring]⟩
      have hbd1 : BddBelow (Prod.fst '' S) := ⟨p.1 - 1, by rintro _ ⟨y, hy, rfl⟩; exact (hle p y (hS p hp y hy)).1⟩
      have hbd2 : BddBelow (Prod.snd '' S) := ⟨p.2 - 1, by rintro _ ⟨y, hy, rfl⟩; exact (hle p y (hS p hp y hy)).2⟩
      refine ⟨sInf (Prod.fst '' S), sInf (Prod.snd '' S), fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact csInf_le hbd1 (Set.mem_image_of_mem Prod.fst hx)
      · have h1 : x.1 - 1 ≤ sInf (Prod.fst '' S) := le_csInf (Set.Nonempty.image Prod.fst ⟨p, hp⟩) (by
          rintro _ ⟨y, hy, rfl⟩; exact (hle x y (hS x hx y hy)).1)
        linarith
      · exact csInf_le hbd2 (Set.mem_image_of_mem Prod.snd hx)
      · have h2 : x.2 - 1 ≤ sInf (Prod.snd '' S) := le_csInf (Set.Nonempty.image Prod.snd ⟨p, hp⟩) (by
          rintro _ ⟨y, hy, rfl⟩; exact (hle x y (hS x hx y hy)).2)
        linarith
  · rintro a b x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩
    have h1 : 0 ≤ (1 - (x.1 - y.1)) * (1 + (x.1 - y.1)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - (x.2 - y.2)) * (1 + (x.2 - y.2)) := mul_nonneg (by linarith) (by linarith)
    dsimp only [OMA.S_mo_31315.sqDist]
    linarith [show (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 =
      2 - (1 - (x.1 - y.1)) * (1 + (x.1 - y.1)) - (1 - (x.2 - y.2)) * (1 + (x.2 - y.2)) by ring]
