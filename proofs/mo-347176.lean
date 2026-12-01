import OMAStatements.S_mo_347176

-- Problem: a four-dimensional subspace avoided by the curve (MathOverflow 347176).
-- Witness: f₁ = f₃ = 0 (so the curve is the single point v = (1,0,-1,0,1,0)) and H = Uᗮ with
-- U = span {u₁, u₂}, u₁ = (1,0,2,0,4,0), u₂ = (0,1,0,2,0,4). Then dim H = 4, Hᗮ = U, and
-- ⟪u₁, v⟫ = 3 ≠ 0, so v ∉ H. For each pair of planes, a vector orthogonal to both planes and to
-- u₁, u₂ is zero (six linear equations), so planes i ⊔ planes j ⊔ U = ⊤.

namespace OMA.P347176

open OMA.S_mo_347176

noncomputable def u1 : EuclideanSpace ℝ (Fin 6) := !₂[1, 0, 2, 0, 4, 0]
noncomputable def u2 : EuclideanSpace ℝ (Fin 6) := !₂[0, 1, 0, 2, 0, 4]

theorem inner_vec (a0 a1 a2 a3 a4 a5 : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (!₂[a0, a1, a2, a3, a4, a5] : EuclideanSpace ℝ (Fin 6)) x =
      a0 * x 0 + a1 * x 1 + a2 * x 2 + a3 * x 3 + a4 * x 4 + a5 * x 5 := by
  simp [PiLp.inner_apply, Fin.sum_univ_six]
  ring

theorem li : LinearIndependent ℝ ![u1, u2] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 1) h
  simp [u1, u2] at h0 h1
  exact ⟨h0, h1⟩

noncomputable def U : Submodule ℝ (EuclideanSpace ℝ (Fin 6)) := Submodule.span ℝ (Set.range ![u1, u2])

theorem U_finrank : Module.finrank ℝ U = 2 := by
  unfold U
  rw [finrank_span_eq_card li]
  simp

theorem mem_U1 : u1 ∈ U := Submodule.subset_span ⟨0, rfl⟩
theorem mem_U2 : u2 ∈ U := Submodule.subset_span ⟨1, rfl⟩

theorem sup_top (i j : Fin 4) (hij : i ≠ j) : planes i ⊔ planes j ⊔ U = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  have hi : ∀ g ∈ planes i, inner ℝ g x = 0 := fun g hg =>
    hx g (Submodule.mem_sup_left (Submodule.mem_sup_left hg))
  have hj : ∀ g ∈ planes j, inner ℝ g x = 0 := fun g hg =>
    hx g (Submodule.mem_sup_left (Submodule.mem_sup_right hg))
  have h1 := hx u1 (Submodule.mem_sup_right mem_U1)
  have h2 := hx u2 (Submodule.mem_sup_right mem_U2)
  simp only [u1, u2, inner_vec] at h1 h2
  fin_cases i <;> fin_cases j <;> simp only [planes] at hi hj <;>
    simp only [ne_eq, not_true_eq_false] at hij <;>
    · have a1 := hi _ (Submodule.subset_span (Set.mem_insert _ _))
      have a2 := hi _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have b1 := hj _ (Submodule.subset_span (Set.mem_insert _ _))
      have b2 := hj _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      simp only [inner_vec] at a1 a2 b1 b2
      ext k
      fin_cases k <;> simp <;> linarith

end OMA.P347176

open OMA.P347176 in
theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  refine ⟨fun _ => 0, fun _ => 0, Uᗮ, differentiable_const _, differentiable_const _, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_finrank_orthogonal U
    rw [U_finrank, finrank_euclideanSpace_fin] at this
    omega
  · intro i j hij
    rw [Submodule.orthogonal_orthogonal]
    exact sup_top i j hij
  · intro z
    dsimp only
    intro hz
    have := Submodule.inner_right_of_mem_orthogonal mem_U1 hz
    simp only [u1, inner_vec] at this
    norm_num at this
    simp [Matrix.cons_val] at this
    norm_num at this
