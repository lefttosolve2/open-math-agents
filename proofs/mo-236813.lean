import OMAStatements.S_mo_236813
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hx_pos : (0 : ℝ) < (n : ℝ) * ε := mul_pos hn_pos hε
  let f : ℝ → ℝ := fun E => ((n : ℝ) - 1) * Real.log E - E
  let g : ℝ → ℝ := fun E => ((n : ℝ) - 1) * E⁻¹ - 1
  have hf_eq : ∀ E ∈ Set.Ioi (0 : ℝ), deriv f E = g E := by
    intro E hE
    have hlog : HasDerivAt Real.log E⁻¹ E := Real.hasDerivAt_log hE.ne'
    have h1 : HasDerivAt f (((n : ℝ) - 1) * E⁻¹ - 1) E :=
      (hlog.const_mul ((n : ℝ) - 1)).sub (hasDerivAt_id E)
    exact h1.deriv
  have heq : deriv f =ᶠ[nhds ((n : ℝ) * ε)] g :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx_pos) hf_eq
  have hg_deriv : HasDerivAt g (((n : ℝ) - 1) * -(((n : ℝ) * ε) ^ 2)⁻¹) ((n : ℝ) * ε) := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(((n : ℝ) * ε) ^ 2)⁻¹) ((n : ℝ) * ε) :=
      hasDerivAt_inv hx_pos.ne'
    simpa [g] using (hinv.const_mul ((n : ℝ) - 1)).sub_const 1
  have hdd : deriv (deriv f) ((n : ℝ) * ε) = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [heq.deriv_eq, hg_deriv.deriv]
    ring
  refine ⟨hdd, ?_⟩
  rw [hdd]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hden_pos : 0 < ((n : ℝ) * ε) ^ 2 := sq_pos_of_pos hx_pos
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hn1 hden_pos.le)]
  calc ((n : ℝ) - 1) / ((n : ℝ) * ε) ^ 2
      ≤ (n : ℝ) / ((n : ℝ) * ε) ^ 2 := by
        gcongr
        linarith
    _ = 1 / ((n : ℝ) * ε ^ 2) := by
        field_simp
