import OMAStatements.S_mo_495855

open OMA.S_mo_495855 in
theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG0
  have hchain : ∀ x : ℝ → V n, (∀ t, HasDerivAt x (F (x t)) t) →
      ∀ t, HasDerivAt (fun s => G (x s)) (fderiv ℝ G (x t) (F (x t))) t := by
    intro x hx t
    exact (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)
  constructor
  · rintro ⟨x, hx0, hx⟩ ⟨C, hC, hbound⟩
    refine ⟨x, ⟨hx0, hx⟩, fun t => ?_⟩
    have hd := hchain x hx
    have hcont : Continuous (fun s => G (x s)) := continuous_iff_continuousAt.2
      (fun s => (hd s).continuousAt)
    rcases le_total 0 t with ht | ht
    · have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s => G (x s))
        (f' := fun s => fderiv ℝ G (x s) (F (x s))) (K := C) (a := 0) (b := t)
        hcont.continuousOn (fun s _ => (hd s).hasDerivWithinAt)
        (by simp [hx0, hG0]) (fun s _ => hbound (x s))
      exact this t ⟨ht, le_rfl⟩
    · have hd' : ∀ s, HasDerivAt (fun s => G (x (-s))) (-(fderiv ℝ G (x (-s)) (F (x (-s))))) s := by
        intro s
        have := (hd (-s)).comp s (hasDerivAt_neg s)
        exact this.congr_deriv (by simp)
      have hcont' : Continuous (fun s => G (x (-s))) := continuous_iff_continuousAt.2
        (fun s => (hd' s).continuousAt)
      have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s => G (x (-s)))
        (f' := fun s => -(fderiv ℝ G (x (-s)) (F (x (-s))))) (K := C) (a := 0) (b := -t)
        hcont'.continuousOn (fun s _ => (hd' s).hasDerivWithinAt)
        (by simp [hx0, hG0]) (fun s _ => by rw [norm_neg]; exact hbound (x (-s)))
      have h2 := this (-t) ⟨by linarith, le_rfl⟩
      simpa using h2
  · intro hne ⟨x, ⟨hx0, hx⟩, hzero⟩
    have hd := hchain x hx 0
    have hconst : (fun s => G (x s)) = fun _ => (0 : ℝ) := funext hzero
    rw [hconst] at hd
    have := hd.unique (hasDerivAt_const 0 (0 : ℝ))
    rw [hx0] at this
    exact hne this
