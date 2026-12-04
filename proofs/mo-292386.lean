import OMAStatements.S_mo_292386

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hρ H
  have key : ∀ x : G, x ≠ 1 → x * x = 1 → ((ρ x : (Module.End K V)ˣ) : Module.End K V) = -1 := by
    intro x hx hxx
    have hA2 : ((ρ x : (Module.End K V)ˣ) : Module.End K V) * (ρ x : (Module.End K V)ˣ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hxx, map_one, Units.val_one]
    obtain ⟨c, k, hck⟩ := H x 1
    rw [map_one, Units.val_one] at hck
    have hBB : ((ρ k : (Module.End K V)ˣ) : Module.End K V) * ((ρ k)⁻¹ : (Module.End K V)ˣ) = 1 :=
      Units.mul_inv _
    set A : Module.End K V := ((ρ x : (Module.End K V)ˣ) : Module.End K V) with hAdef
    set B : Module.End K V := ((ρ k : (Module.End K V)ˣ) : Module.End K V) with hBdef
    set B' : Module.End K V := (((ρ k)⁻¹ : (Module.End K V)ˣ) : Module.End K V) with hB'def
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      have sq : (A + 1) * (A + 1) = 2 * (A + 1) := by
        have e : (A + 1) * (A + 1) = A * A + 2 * A + 1 := by noncomm_ring
        rw [e, hA2]
        noncomm_ring
      rw [hck] at sq
      have h1 := congrArg (· * B') sq
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, hBB, mul_one] at h1
      have hcB : c • B = 2 := by
        have h2 := congrArg (c⁻¹ • ·) h1
        simp only [inv_smul_smul₀ hc] at h2
        exact h2
      rw [hcB] at hck
      have hA1 : A = 1 := by
        rw [← one_add_one_eq_two] at hck
        exact add_right_cancel hck
      apply hx
      apply hρ
      rw [map_one]
      exact Units.ext hA1
  intro g h hg hh hgg hhh
  apply hρ
  apply Units.ext
  rw [key g hg hgg, key h hh hhh]
