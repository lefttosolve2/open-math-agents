import OMAStatements.S_mo_31315

open OMA.S_mo_31315 in
theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    by_cases hne : S.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have h1 : ∀ x ∈ S, ∀ y ∈ S, x.1 - 1 ≤ y.1 ∧ x.2 - 1 ≤ y.2 := by
        intro x hx y hy
        have h := hS x hx y hy
        unfold sqDist at h
        have hd1 : (x.1 - y.1) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (x.2 - y.2)]
        have hd2 : (x.2 - y.2) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (x.1 - y.1)]
        have a1 := abs_le_of_sq_le_sq' hd1 (by norm_num)
        have a2 := abs_le_of_sq_le_sq' hd2 (by norm_num)
        constructor <;> linarith [a1.2, a2.2]
      have hb1 : BddBelow (Prod.fst '' S) := by
        refine ⟨p.1 - 1, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact (h1 p hp y hy).1
      have hb2 : BddBelow (Prod.snd '' S) := by
        refine ⟨p.2 - 1, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact (h1 p hp y hy).2
      refine ⟨sInf (Prod.fst '' S), sInf (Prod.snd '' S), ?_⟩
      intro x hx
      refine ⟨csInf_le hb1 ⟨x, hx, rfl⟩, ?_, csInf_le hb2 ⟨x, hx, rfl⟩, ?_⟩
      · have : x.1 - 1 ≤ sInf (Prod.fst '' S) := by
          refine le_csInf (Set.Nonempty.image _ ⟨p, hp⟩) ?_
          rintro _ ⟨y, hy, rfl⟩
          exact (h1 x hx y hy).1
        linarith
      · have : x.2 - 1 ≤ sInf (Prod.snd '' S) := by
          refine le_csInf (Set.Nonempty.image _ ⟨p, hp⟩) ?_
          rintro _ ⟨y, hy, rfl⟩
          exact (h1 x hx y hy).2
        linarith
    · refine ⟨0, 0, ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hne
  · intro a b x hx y hy
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
    unfold sqDist
    have d1 : 0 ≤ (1 - (x.1 - y.1)) * (1 + (x.1 - y.1)) :=
      mul_nonneg (by linarith) (by linarith)
    have d2 : 0 ≤ (1 - (x.2 - y.2)) * (1 + (x.2 - y.2)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
