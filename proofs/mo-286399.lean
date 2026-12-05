import OMAStatements.S_mo_286399
open OMA.S_mo_286399
open Matrix
namespace OMAAux_S_mo_286399
open scoped Topology
theorem main_aux :
    let Rz := fun t : ℝ => !![Real.cos t, -Real.sin t, 0;
      Real.sin t, Real.cos t, 0; 0, 0, 1]
    let Ry := fun t : ℝ => !![Real.cos t, 0, Real.sin t;
      0, 1, 0; -Real.sin t, 0, Real.cos t]
    let euler := fun a : ℝ × ℝ × ℝ => Rz a.1 * Ry a.2.1 * Rz a.2.2
    let SO := (specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
    (∀ a, euler a ∈ SO) ∧
      ∃ f : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
        Continuous f ∧ (∀ R ∈ SO, 0 ≤ f R) ∧ IsLocalMin (f ∘ euler) 0 ∧
        ¬ IsLocalMinOn f SO 1  := by
  intro Rz Ry euler SO
  have hz : ∀ t, Rz t ∈ SO := by
    intro t
    show Rz t ∈ specialOrthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    have h := Real.cos_sq_add_sin_sq t
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_three] <;> first
        | linear_combination h
        | ring
    · simp [Rz, Matrix.det_fin_three]; linear_combination h
  have hy : ∀ t, Ry t ∈ SO := by
    intro t
    show Ry t ∈ specialOrthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    have h := Real.cos_sq_add_sin_sq t
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;> first
        | linear_combination h
        | ring
    · simp [Ry, Matrix.det_fin_three]; linear_combination h
  have he : ∀ a, euler a ∈ SO := fun a =>
    mul_mem (mul_mem (show Rz a.1 ∈ specialOrthogonalGroup (Fin 3) ℝ from hz _)
      (show Ry a.2.1 ∈ specialOrthogonalGroup (Fin 3) ℝ from hy _))
      (show Rz a.2.2 ∈ specialOrthogonalGroup (Fin 3) ℝ from hz _)
  obtain ⟨f, hf⟩ : ∃ f : Matrix (Fin 3) (Fin 3) ℝ → ℝ, ∀ R, f R = 1 + (R 0 2)^2 - (R 1 2)^2 := ⟨_, fun _ => rfl⟩
  have hfc : Continuous f := by
    rw [funext hf]
    exact (continuous_const.add ((continuous_id.matrix_elem 0 2).pow 2)).sub ((continuous_id.matrix_elem 1 2).pow 2)
  have hfe : ∀ a : ℝ × ℝ × ℝ, f (euler a) = 1 + Real.sin a.2.1 ^ 2 * Real.cos (2 * a.1) := by
    intro a
    have h02 : euler a 0 2 = Real.cos a.1 * Real.sin a.2.1 := by
      simp [euler, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_three]
    have h12 : euler a 1 2 = Real.sin a.1 * Real.sin a.2.1 := by
      simp [euler, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hf, h02, h12, Real.cos_two_mul']
    ring
  refine ⟨he, f, hfc, ?_, ?_, ?_⟩
  · intro R hR
    have h1 : R ∈ specialOrthogonalGroup (Fin 3) ℝ := hR
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at h1
    have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h1.1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h2
    rw [hf]
    nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 0 2)]
  · have hev : ∀ᶠ a : ℝ × ℝ × ℝ in 𝓝 0, 0 < Real.cos (2 * a.1) := by
      have hc : Continuous (fun a : ℝ × ℝ × ℝ => Real.cos (2 * a.1)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_fst)
      exact hc.continuousAt.eventually (lt_mem_nhds (by simp))
    refine hev.mono (fun a ha => ?_)
    show f (euler 0) ≤ f (euler a)
    rw [hfe, hfe]
    have : 0 ≤ Real.sin a.2.1 ^ 2 * Real.cos (2 * a.1) := mul_nonneg (sq_nonneg _) ha.le
    simpa using this
  · intro hmin
    obtain ⟨Rx, hRx⟩ : ∃ Rx : ℝ → Matrix (Fin 3) (Fin 3) ℝ, ∀ t, Rx t =
        !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] := ⟨_, fun _ => rfl⟩
    have hx : ∀ t, Rx t ∈ SO := by
      intro t
      show Rx t ∈ specialOrthogonalGroup (Fin 3) ℝ
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff, hRx]
      have h := Real.cos_sq_add_sin_sq t
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first
        | linear_combination h
        | ring
      · simp [Matrix.det_fin_three]; linear_combination h
    have hx0 : Rx 0 = 1 := by
      rw [hRx]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hxc : Continuous Rx := by
      rw [funext hRx]
      refine continuous_matrix (fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp <;>
        first
          | exact continuous_const
          | exact Real.continuous_cos
          | exact Real.continuous_sin
          | exact Real.continuous_sin.neg
    have ht : Filter.Tendsto Rx (𝓝[>] 0) (𝓝[SO] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall hx⟩
      rw [← hx0]
      exact (hxc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), f 1 ≤ f (Rx t) := ht.eventually hmin
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨t, h3, h4⟩ := (h1.and h2).exists
    have hs : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi h4.1 (lt_trans h4.2 (by have := Real.pi_gt_three; linarith))
    have e1 : f 1 = 1 := by rw [hf]; simp
    have e2 : f (Rx t) = 1 - Real.sin t ^ 2 := by
      rw [hf, hRx]; simp
    rw [e1, e2] at h3
    nlinarith
end OMAAux_S_mo_286399

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by exact @OMAAux_S_mo_286399.main_aux
