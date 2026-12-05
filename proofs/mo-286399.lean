import OMAStatements.S_mo_286399

open Matrix Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  dsimp only
  let Rz := fun t : ℝ => !![Real.cos t, -Real.sin t, 0;
    Real.sin t, Real.cos t, 0; 0, 0, 1]
  let Ry := fun t : ℝ => !![Real.cos t, 0, Real.sin t;
    0, 1, 0; -Real.sin t, 0, Real.cos t]
  let Rx := fun t : ℝ => !![1, 0, 0; 0, Real.cos t, -Real.sin t;
    0, Real.sin t, Real.cos t]
  let SO := specialOrthogonalGroup (Fin 3) ℝ
  have hz (t : ℝ) : Rz t ∈ SO := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Rz, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Rz, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hy (t : ℝ) : Ry t ∈ SO := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Ry, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Ry, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hx (t : ℝ) : Rx t ∈ SO := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Rx, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Rx, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  constructor
  · intro a
    exact SO.mul_mem (SO.mul_mem (hz _) (hy _)) (hz _)
  let f (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (1 + (R 0 2) ^ 2 - (R 1 2) ^ 2) ^ 2
  have hf : Continuous f := by
    unfold f
    exact ((continuous_const.add ((continuous_id.matrix_elem 0 2).pow 2)).sub
      ((continuous_id.matrix_elem 1 2).pow 2)).pow 2
  refine ⟨f, hf, fun R _ => sq_nonneg _, ?_, ?_⟩
  let E (a : ℝ × ℝ × ℝ) := Rz a.1 * Ry a.2.1 * Rz a.2.2
  have he (a : ℝ × ℝ × ℝ) :
      f (E a) = (1 + (Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2) * Real.sin a.2.1 ^ 2) ^ 2 := by
    simp [E, f, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  · change IsLocalMin (f ∘ E) 0
    change ∀ᶠ a in 𝓝 (0 : ℝ × ℝ × ℝ), f (E 0) ≤ f (E a)
    have hc : Continuous (fun a : ℝ × ℝ × ℝ => Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2) :=
      ((Real.continuous_cos.comp continuous_fst).pow 2).sub
        ((Real.continuous_sin.comp continuous_fst).pow 2)
    have hp : ∀ᶠ a : ℝ × ℝ × ℝ in 𝓝 0, 0 < Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 := by
      have hlim : Tendsto (fun a : ℝ × ℝ × ℝ => Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2)
          (𝓝 0) (𝓝 (Real.cos 0 ^ 2 - Real.sin 0 ^ 2)) := hc.continuousAt
      exact hlim.eventually (eventually_gt_nhds (by simp))
    filter_upwards [hp] with a ha
    rw [he, he]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.sin_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, one_pow]
    have h := mul_nonneg ha.le (sq_nonneg (Real.sin a.2.1))
    nlinarith
  · intro h
    have hc : Continuous Rx := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Rx] <;> fun_prop
    have h0 : Rx 0 = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.one_apply]
    have hconv : Tendsto Rx (𝓝[>] (0 : ℝ)) (𝓝[SO] (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Filter.Eventually.of_forall hx⟩
      have hR : Tendsto Rx (𝓝[>] (0 : ℝ)) (𝓝 (Rx 0)) :=
        (hc.continuousAt : ContinuousAt Rx 0).mono_left nhdsWithin_le_nhds
      simpa only [h0] using hR
    change ∀ᶠ R in 𝓝[SO] (1 : Matrix (Fin 3) (Fin 3) ℝ), f 1 ≤ f R at h
    have hπ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < Real.pi :=
      (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, ht0, htπ⟩ := ((hconv.eventually h).and (hpos.and hπ)).exists
    have hs := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    have hsin := Real.sin_sq_add_cos_sq t
    have hv : f (Rx t) = Real.cos t ^ 4 := by
      simp [f, Rx]
      nlinarith
    rw [hv] at ht
    have ht' : 1 ≤ Real.cos t ^ 4 := by simpa [f, Matrix.one_apply] using ht
    have ha : Real.cos t ^ 2 < 1 := by nlinarith
    have hb : (Real.cos t ^ 2) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ ha (sq_nonneg _) (by decide)
    nlinarith
