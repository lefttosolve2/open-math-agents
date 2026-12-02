import OMAStatements.S_mo_480767

theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  intro n a
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ
    (fun s => |OMA.S_mo_480767.signedSum a s|) Finset.univ_nonempty
  refine ⟨s₀, fun s => hs₀ s (Finset.mem_univ s), by positivity, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_480767.rademacherExpectation
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.single_le_sum
      (f := fun s => Real.exp (-|OMA.S_mo_480767.signedSum a s| / 2))
      (fun s _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ s₀)
  · rw [OMA.S_mo_480767.rademacherExpectation, div_le_iff₀ (by positivity)]
    calc ∑ s : Fin n → Bool, Real.exp (-|OMA.S_mo_480767.signedSum a s| / 2)
        ≤ ∑ _s : Fin n → Bool, Real.exp (-|OMA.S_mo_480767.signedSum a s₀| / 2) :=
          Finset.sum_le_sum fun s _ =>
            Real.exp_le_exp.mpr (by linarith [hs₀ s (Finset.mem_univ s)])
      _ = (Fintype.card (Fin n → Bool) : ℝ) * Real.exp (-|OMA.S_mo_480767.signedSum a s₀| / 2) := by
          simp
      _ = Real.exp (-|OMA.S_mo_480767.signedSum a s₀| / 2) * (2 : ℝ) ^ n := by
          simp [Fintype.card_fun]; ring
  · have h1 : Real.exp (-|OMA.S_mo_480767.signedSum a s₀| / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
