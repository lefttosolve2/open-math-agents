import OMAStatements.S_mo_271157
open Set Real

private lemma decreasing {f d : ℝ → ℝ} (hd : ∀ t > 0, HasDerivAt f (d t) t)
    (neg : ∀ t > 0, d t ≤ 0) : AntitoneOn f (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(hd t ht).deriv]
    exact neg t ht

theorem OMA.solution : type_of% @OMA.S_mo_271157.main := by
  intro H _ _ _ E u g grad flow
  have loss (t : ℝ) (ht : 0 < t) : HasDerivAt (E ∘ u) (-(‖g t‖^2)) t := by
    simpa only [map_neg, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
      using (grad t ht).hasFDerivAt.comp_hasDerivAt t (flow t ht)
  refine ⟨decreasing (d := fun t => -(‖g t‖^2)) loss
    (fun t _ => neg_nonpos.mpr (sq_nonneg _)), ?_, ?_⟩
  · intro s t hs st
    obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope (E ∘ u) (fun r => -(‖g r‖^2)) st
      (fun x hx => (loss x (hs.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => loss x (hs.trans hx.1))
    refine ⟨r,hr,?_⟩
    rw [← neg_sub (E (u t)), neg_div]
    exact neg_eq_iff_eq_neg.mp h
  · intro c b _ pl s t hs st
    let F (x : ℝ) := exp (c*x) * (E (u x) - b)
    have mono : AntitoneOn F (Ioi 0) := by
      apply decreasing (d := fun x => exp (c*x) * c * (E (u x)-b) +
        exp (c*x) * (-(‖g x‖^2)))
      · intro x hx
        have h : HasDerivAt (fun x : ℝ => c*x) c x := by
          simpa using (hasDerivAt_id' x).const_mul c
        exact h.exp.mul ((loss x hx).sub_const b)
      · intro x hx
        nlinarith only [mul_le_mul_of_nonneg_left (pl x hx) (exp_pos (c*x)).le]
    have h := mono (mem_Ioi.mpr hs) (mem_Ioi.mpr (hs.trans_le st)) st
    rw [show -c * (t-s) = c*s - c*t by ring, exp_sub, div_mul_eq_mul_div, le_div_iff₀
      (exp_pos _), mul_comm (E (u t)-b)]
    exact h
