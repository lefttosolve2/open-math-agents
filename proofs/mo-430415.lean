import OMAStatements.S_mo_430415

namespace OMA.P_mo_430415

open OMA.S_mo_430415
open scoped ContDiff

theorem disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  let x₀ : Space := 0
  let x₁ : Space := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hdist : dist x₀ x₁ = 1 := by
    simp [x₀, x₁, dist_zero_left]
  let a : (n : ℕ) → Fin n → Space := fun n i =>
    if i.val = 0 then x₀ else x₁
  obtain ⟨Z, _, hZ⟩ := h a
  let b₀ : ContDiffBump x₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b₁ : ContDiffBump x₁ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : Fin 2 → Space → ℝ := ![b₀, b₁]
  have hf_test : ∀ j : Fin 2, Test (f j) := fun j => by
    fin_cases j
    · exact ⟨b₀.contDiff, b₀.hasCompactSupport⟩
    · exact ⟨b₁.contDiff, b₁.hasCompactSupport⟩
  obtain ⟨hdiff, hiter⟩ := hZ 2 f hf_test
  have hb₀_0 : b₀ x₀ = 1 := b₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hb₀_1 : b₀ x₁ = 0 := b₀.zero_of_le_dist (by rw [dist_comm, hdist]; norm_num)
  have hb₁_1 : b₁ x₁ = 1 := b₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hb₁_0 : b₁ x₀ = 0 := b₁.zero_of_le_dist (by rw [hdist]; norm_num)
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have hsymm : iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 ![e₀, e₁] =
      iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 ![e₁, e₀] := by
    have hle : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    have hs := hdiff.isSymmSndFDerivAt hle
    have h1 := hs.eq e₀ e₁
    simpa [iteratedFDeriv_two_apply] using h1
  have hv1 := hiter 2 ![e₀, e₁]
  have hv2 := hiter 2 ![e₁, e₀]
  rw [hv1, hv2] at hsymm
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    a, f, e₀, e₁, Fin.val_zero, Fin.val_one, ite_true, ite_false, one_ne_zero,
    hb₀_0, hb₀_1, hb₁_0, hb₁_1] at hsymm
  norm_num at hsymm

end OMA.P_mo_430415

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) :=
  OMA.P_mo_430415.disproof
