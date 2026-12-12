import OMAStatements.S_mo_31315

open OMA.S_mo_31315 Set in
theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S h
    rcases S.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
    · exact ⟨0,0,empty_subset _⟩
    have strip (f : Point → ℝ) (H : ∀ x ∈ S, ∀ y ∈ S, f x - f y ≤ 1) :
        ∃ a, ∀ x ∈ S, a ≤ f x ∧ f x ≤ a+1 := by
      have low (x) (hx : x ∈ S) : f x-1 ∈ lowerBounds (f '' S) := by
        rintro _ ⟨y,hy,rfl⟩
        linarith [H x hx y hy]
      refine ⟨sInf (f '' S), fun x hx => ⟨csInf_le ⟨_, low z hz⟩ ⟨x,hx,rfl⟩, ?_⟩⟩
      have := le_csInf (s := f '' S) ⟨f x, x, hx, rfl⟩ (low x hx)
      linarith
    have D x hx y hy := h x hx y hy
    simp only [sqDist] at D
    obtain ⟨a,ha⟩ := strip Prod.fst fun x hx y hy =>
      le_of_sq_le_sq (by nlinarith [D x hx y hy, sq_nonneg (x.2-y.2)]) zero_le_one
    obtain ⟨b,hb⟩ := strip Prod.snd fun x hx y hy =>
      le_of_sq_le_sq (by nlinarith [D x hx y hy, sq_nonneg (x.1-y.1)]) zero_le_one
    exact ⟨a,b,fun x hx => ⟨(ha x hx).1,(ha x hx).2,hb x hx⟩⟩
  · rintro a b x ⟨h₁,h₂,h₃,h₄⟩ y ⟨h₅,h₆,h₇,h₈⟩
    unfold sqDist
    have u : (x.1-y.1)^2 ≤ (1:ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
    have v : (x.2-y.2)^2 ≤ (1:ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
    linarith
