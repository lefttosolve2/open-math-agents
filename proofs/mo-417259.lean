import OMAStatements.S_mo_417259

open OMA.S_mo_417259

theorem OMA.solution : type_of% @OMA.S_mo_417259.main := by
  intro X _ _ P Q p q c s hcs hs hP hQ hpP hqQ hpt hqt
  have hs0 : s ≠ 0 := hs.ne'
  constructor
  · rintro ⟨h, F, -, h1, h2, h3, h4⟩
    have ex : ∀ a, (F a).1 = (P a).1 := fun a => congrArg Prod.fst (h1 a)
    have ey : ∀ a, (F a).2.1 = (P a).2 := fun a => congrArg Prod.snd (h1 a)
    have eq1 : ∀ a, (F a).1 = (Q (h a)).1 := fun a => congrArg Prod.fst (h2 a)
    have eq2 : ∀ a, c * (F a).2.1 + s * (F a).2.2 = (Q (h a)).2 :=
      fun a => congrArg Prod.snd (h2 a)
    refine ⟨h, ?_, ?_, ?_⟩
    · intro a
      rw [← ex a, eq1 a]
    · intro a b hab
      have hPab := hpP a b hab
      have hz := h3 a b hab
      have hy : (F a).2.1 = (F b).2.1 := by rw [ey, ey, hPab]
      rw [← eq2 a, ← eq2 b, hy]
      have := mul_lt_mul_of_pos_left hz hs
      linarith
    · intro a b hab
      have hQab := hqQ _ _ hab
      have hw : c * (F a).2.1 + s * (F a).2.2 = c * (F b).2.1 + s * (F b).2.2 := by
        rw [eq2, eq2, hQab]
      have hd := h4 a b hab
      have key : ∀ y z : ℝ, y = s * (s * y - c * z) + c * (c * y + s * z) := by
        intro y z
        linear_combination (-y) * hcs
      rw [← ey, ← ey, key (F a).2.1 (F a).2.2, key (F b).2.1 (F b).2.2, hw]
      have := mul_lt_mul_of_pos_left hd hs
      linarith
  · rintro ⟨h, h1, h2, h3⟩
    let F : X → ℝ × (ℝ × ℝ) :=
      fun a => ((P a).1, (P a).2, ((Q (h a)).2 - c * (P a).2) / s)
    have hQh : Continuous (fun a => Q (h a)) := hQ.comp h.continuous
    have hF : Continuous F := by
      simp only [F]
      fun_prop
    have hinj : Function.Injective F := by
      intro a b hab
      by_contra hne
      have hx : (P a).1 = (P b).1 := congrArg (fun t => t.1) hab
      have hy : (P a).2 = (P b).2 := congrArg (fun t => t.2.1) hab
      have hz : ((Q (h a)).2 - c * (P a).2) / s = ((Q (h b)).2 - c * (P b).2) / s :=
        congrArg (fun t => t.2.2) hab
      rw [div_left_inj' hs0, hy] at hz
      have hPab : P a = P b := Prod.ext hx hy
      rcases hpt a b hne hPab with hp | hp
      · have := h2 a b hp
        linarith
      · have := h2 b a hp
        linarith
    have key : ∀ a, s * (F a).2.1 - c * (F a).2.2 = ((P a).2 - c * (Q (h a)).2) / s := by
      intro a
      show s * (P a).2 - c * (((Q (h a)).2 - c * (P a).2) / s) = ((P a).2 - c * (Q (h a)).2) / s
      rw [eq_div_iff hs0]
      have hz : (((Q (h a)).2 - c * (P a).2) / s) * s = (Q (h a)).2 - c * (P a).2 :=
        div_mul_cancel₀ _ hs0
      linear_combination (-c) * hz + (P a).2 * hcs
    refine ⟨h, F, (hF.isClosedEmbedding hinj).isEmbedding, ?_, ?_, ?_, ?_⟩
    · intro a
      rfl
    · intro a
      refine Prod.ext (h1 a) ?_
      show c * (P a).2 + s * (((Q (h a)).2 - c * (P a).2) / s) = (Q (h a)).2
      rw [mul_div_cancel₀ _ hs0]
      ring
    · intro a b hab
      show ((Q (h b)).2 - c * (P b).2) / s < ((Q (h a)).2 - c * (P a).2) / s
      rw [div_lt_div_iff_of_pos_right hs, hpP a b hab]
      linarith [h2 a b hab]
    · intro a b hab
      rw [key, key, hqQ _ _ hab, div_lt_div_iff_of_pos_right hs]
      linarith [h3 a b hab]
