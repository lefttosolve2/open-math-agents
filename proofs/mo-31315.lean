import OMAStatements.S_mo_31315

open OMA.S_mo_31315

lemma mo31315_fst_sub_le_one {p q : Point} (h : sqDist p q ≤ 1) :
    p.1 - q.1 ≤ 1 := by
  dsimp [sqDist] at h
  have hdy : 0 ≤ (p.2 - q.2) ^ 2 := sq_nonneg _
  have hdx_sq : (p.1 - q.1) ^ 2 ≤ 1 := by
    nlinarith [hdy]
  have hsq : 0 ≤ (p.1 - q.1 - 1) ^ 2 := sq_nonneg _
  nlinarith [hdx_sq, hsq]

lemma mo31315_snd_sub_le_one {p q : Point} (h : sqDist p q ≤ 1) :
    p.2 - q.2 ≤ 1 := by
  dsimp [sqDist] at h
  have hdx : 0 ≤ (p.1 - q.1) ^ 2 := sq_nonneg _
  have hdy_sq : (p.2 - q.2) ^ 2 ≤ 1 := by
    nlinarith [hdx]
  have hsq : 0 ≤ (p.2 - q.2 - 1) ^ 2 := sq_nonneg _
  nlinarith [hdy_sq, hsq]

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    by_cases hne : S.Nonempty
    · rcases hne with ⟨p0, hp0⟩
      let X : Set ℝ := Prod.fst '' S
      let Y : Set ℝ := Prod.snd '' S
      have hXne : X.Nonempty := ⟨p0.1, ⟨p0, hp0, rfl⟩⟩
      have hYne : Y.Nonempty := ⟨p0.2, ⟨p0, hp0, rfl⟩⟩
      have hXbdd : BddBelow X := by
        refine ⟨p0.1 - 1, ?_⟩
        rintro x ⟨q, hq, rfl⟩
        have hle : p0.1 - q.1 ≤ 1 :=
          mo31315_fst_sub_le_one (hS p0 hp0 q hq)
        linarith
      have hYbdd : BddBelow Y := by
        refine ⟨p0.2 - 1, ?_⟩
        rintro y ⟨q, hq, rfl⟩
        have hle : p0.2 - q.2 ≤ 1 :=
          mo31315_snd_sub_le_one (hS p0 hp0 q hq)
        linarith
      refine ⟨sInf X, sInf Y, ?_⟩
      intro p hp
      have ha_le : sInf X ≤ p.1 :=
        csInf_le hXbdd ⟨p, hp, rfl⟩
      have hp_upper : p.1 ≤ sInf X + 1 := by
        have h : p.1 - 1 ≤ sInf X := by
          apply le_csInf hXne
          rintro x ⟨q, hq, rfl⟩
          have hle : p.1 - q.1 ≤ 1 :=
            mo31315_fst_sub_le_one (hS p hp q hq)
          linarith
        linarith
      have hb_le : sInf Y ≤ p.2 :=
        csInf_le hYbdd ⟨p, hp, rfl⟩
      have hp_upper_y : p.2 ≤ sInf Y + 1 := by
        have h : p.2 - 1 ≤ sInf Y := by
          apply le_csInf hYne
          rintro y ⟨q, hq, rfl⟩
          have hle : p.2 - q.2 ≤ 1 :=
            mo31315_snd_sub_le_one (hS p hp q hq)
          linarith
        linarith
      exact ⟨ha_le, hp_upper, hb_le, hp_upper_y⟩
    · refine ⟨0, 0, ?_⟩
      intro p hp
      exact False.elim (hne ⟨p, hp⟩)
  · intro a b x hx y hy
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    dsimp [sqDist]
    have hdx : (x.1 - y.1) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 1 - (x.1 - y.1) := by linarith
      have h2 : 0 ≤ 1 + (x.1 - y.1) := by linarith
      have hmul : 0 ≤ (1 - (x.1 - y.1)) * (1 + (x.1 - y.1)) :=
        mul_nonneg h1 h2
      nlinarith [hmul]
    have hdy : (x.2 - y.2) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 1 - (x.2 - y.2) := by linarith
      have h2 : 0 ≤ 1 + (x.2 - y.2) := by linarith
      have hmul : 0 ≤ (1 - (x.2 - y.2)) * (1 + (x.2 - y.2)) :=
        mul_nonneg h1 h2
      nlinarith [hmul]
    nlinarith [hdx, hdy]
