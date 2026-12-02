import OMAStatements.S_mo_314038

-- Problem: When is G->G/H a trivial bundle (MathOverflow 314038)
-- Upstream: formal-conjectures statements/mo-314038.lean (declaration OMA.S_mo_314038.main)
-- Credit: @yhay81
-- Section: s(x, y) = [[1, x, 0], [0, 1, y], [0, 0, 1]], and [[1, a, b], [0, 1, c], [0, 0, 1]]
-- = s(a, c) * h(b). No complement: H is central in G. If a = k₁h₁ and b = k₂h₂ with kᵢ ∈ K,
-- then ab = k₁k₂(h₁h₂) and ba = k₂k₁(h₁h₂), while ab = c·ba for the nontrivial central c = h(1).
-- So c = k₁k₂(k₂k₁)⁻¹ ∈ K ∩ H.

namespace OMA.P314038

noncomputable def sM (x y : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, x, 0; 0, 1, y; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

noncomputable def hM (t : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, t; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem comm (h g : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hh : (h 0 0 = 1 ∧ h 1 1 = 1 ∧ h 2 2 = 1 ∧ h 1 0 = 0 ∧ h 2 0 = 0 ∧ h 2 1 = 0) ∧
      h 0 1 = 0 ∧ h 1 2 = 0)
    (hg : g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 2 2 = 1 ∧ g 1 0 = 0 ∧ g 2 0 = 0 ∧ g 2 1 = 0) :
    h * g = g * h := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := hh
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hg
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, a6, a7, a8,
      b1, b2, b3, b4, b5, b6, add_comm]

end OMA.P314038

open OMA.P314038 in
theorem OMA.solution : type_of% @OMA.S_mo_314038.main := by
  refine ⟨⟨fun p => sM p.1 p.2, ?_, ?_, ?_⟩, ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [sM] <;> fun_prop
  · intro p
    exact ⟨by simp [sM], by simp [sM], by simp [sM], by simp [sM], by simp [sM], by simp [sM]⟩
  · intro g hg
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hg
    refine ⟨(g 0 1, g 1 2), ⟨hM (g 0 2), ⟨⟨by simp [hM], by simp [hM], by simp [hM],
      by simp [hM], by simp [hM], by simp [hM]⟩, by simp [hM], by simp [hM]⟩, ?_⟩, ?_⟩
    · ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [sM, hM, Matrix.mul_apply, Fin.sum_univ_three, b1, b2, b3, b4, b5, b6]
    · rintro ⟨x, y⟩ ⟨h, ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩, hq⟩
      have e1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 0 1) hq
      have e2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 1 2) hq
      simp only [Matrix.SpecialLinearGroup.coe_mul] at e1 e2
      simp [sM, Matrix.mul_apply, Fin.sum_univ_three, a2, a3, a6, a7, a8] at e1 e2
      simp [e1, e2]
  · rintro ⟨K, hKG, hKH, hdec⟩
    have gA : ∀ x y : ℝ, (sM x y) 0 0 = 1 ∧ (sM x y) 1 1 = 1 ∧ (sM x y) 2 2 = 1 ∧
        (sM x y) 1 0 = 0 ∧ (sM x y) 2 0 = 0 ∧ (sM x y) 2 1 = 0 := by
      intro x y
      simp [sM]
    obtain ⟨k1, hk1, h1, hh1, e1⟩ := hdec (sM 1 0) (gA 1 0)
    obtain ⟨k2, hk2, h2, hh2, e2⟩ := hdec (sM 0 1) (gA 0 1)
    have c12 : h1 * k2 = k2 * h1 := comm h1 k2 hh1 (hKG k2 hk2)
    have c21 : h2 * h1 = h1 * h2 := comm h2 h1 hh2 hh1.1
    have hab : sM 1 0 * sM 0 1 = k1 * k2 * (h1 * h2) := by
      rw [e1, e2, mul_assoc k1 h1, ← mul_assoc h1 k2, c12]
      group
    have hba : sM 0 1 * sM 1 0 = k2 * k1 * (h1 * h2) := by
      rw [e1, e2, mul_assoc k2 h2, ← mul_assoc h2 k1, comm h2 k1 hh2 (hKG k1 hk1),
        ← c21]
      group
    have hc : sM 1 0 * sM 0 1 = hM 1 * (sM 0 1 * sM 1 0) := by
      ext i j
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;> simp [sM, hM, Matrix.mul_apply, Fin.sum_univ_three]
    have hc3 : k1 * k2 * (h1 * h2) = hM 1 * (k2 * k1) * (h1 * h2) := by
      rw [← hab, hc, hba]; group
    have hc4 : k1 * k2 = hM 1 * (k2 * k1) := mul_right_cancel hc3
    have hcK : hM 1 ∈ K := by
      have : hM 1 = k1 * k2 * (k2 * k1)⁻¹ := by rw [hc4]; group
      rw [this]
      exact K.mul_mem (K.mul_mem hk1 hk2) (K.inv_mem (K.mul_mem hk2 hk1))
    have h1' := hKH _ hcK ⟨⟨by simp [hM], by simp [hM], by simp [hM], by simp [hM],
      by simp [hM], by simp [hM]⟩, by simp [hM], by simp [hM]⟩
    have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 0 2) h1'
    simp [hM] at this
