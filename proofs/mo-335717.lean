import OMAStatements.S_mo_335717

open OMA.S_mo_335717

private lemma exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

theorem OMA.solution : type_of% @OMA.S_mo_335717.main := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, r⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨x', y'⟩, hxy⟩, hvis⟩
      simp only [visual, Prod.mk.injEq] at hvis
      rcases hvis with ⟨rfl, rfl⟩
      have hsq : ‖y'‖ ^ 2 = ‖f x'‖ := by
        rw [← norm_pow, hxy]
      rw [← hsq, Real.sqrt_sq (norm_nonneg y')]
    · intro hr
      obtain ⟨w, hw⟩ := exists_sq_eq (f x)
      refine ⟨⟨(x, w), hw⟩, ?_⟩
      simp only [visual, Prod.mk.injEq, true_and]
      have hsq : ‖w‖ ^ 2 = ‖f x‖ := by
        rw [← norm_pow, hw]
      rw [hr, ← hsq, Real.sqrt_sq (norm_nonneg w)]
  · intro x hfx
    obtain ⟨w, hw⟩ := exists_sq_eq (f x)
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hw
      exact hfx hw.symm
    let p : Curve f := ⟨(x, w), hw⟩
    let q : Curve f := ⟨(x, -w), by simp [hw]⟩
    refine ⟨p, q, rfl, rfl, ?_, ?_, ?_⟩
    · intro hpq
      have h2 : w = -w := congrArg (fun c : Curve f => c.1.2) hpq
      have h2w : (2 : ℂ) * w = 0 := by linear_combination h2
      exact hw_ne ((mul_eq_zero.mp h2w).resolve_left (by norm_num))
    · simp [visual, p, q]
    · intro r hr
      have hr2 : r.1.2 ^ 2 = w ^ 2 := by
        rw [r.2, hr, hw]
      have hfac : (r.1.2 - w) * (r.1.2 + w) = 0 := by linear_combination hr2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left
        exact Subtype.ext (Prod.ext hr (sub_eq_zero.mp h1))
      · right
        exact Subtype.ext (Prod.ext hr (eq_neg_of_add_eq_zero_left h2))
  · intro x hfx
    refine ⟨⟨(x, 0), by simp [hfx]⟩, rfl, ?_⟩
    intro p hp
    have hp2 : p.1.2 ^ 2 = 0 := by rw [p.2, hp, hfx]
    exact Subtype.ext (Prod.ext hp (sq_eq_zero_iff.mp hp2))
