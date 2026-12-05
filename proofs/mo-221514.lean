import OMAStatements.S_mo_221514

-- Problem: Equations of the form $((\Delta)^{2}+\lambda\Delta+\gamma)(f)=0$
-- Upstream: formal-conjectures statements/mo-221514.lean:0 (declaration OMA.S_mo_221514.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1: apply a separating coefficient functional to `L² f + p L f + q f = 0` to get
`t² + p t + q = 0`; conversely an eigenvector for `t` solves the equation.
Part 2: if `u = 0` the system forces `v = 0`. Otherwise eliminating `v` (`2 c v = c d u + a u`
and `c` of the second equation) gives `(cd)² u + (a + b - 4) (cd) u + a b u = 0`, so by part 1
some `t` has `t² + (a + b - 4) t + a b = 0`, i.e. `(t + a)(t + b) = 4 t`, and `t ≠ 0` as `a b ≠ 0`.
Conversely, for an eigenvector `u` of `cd` with eigenvalue `t > 0`, take
`v = ((t + a) / (2 t)) • d u`.
-/

namespace OMA.MO221514

open OMA.S_mo_221514

theorem part1 {U : Type*} [AddCommGroup U] [Module ℝ U] {I : Type*} (t : I → ℝ)
    (L : U →ₗ[ℝ] U) (hS : Spectral L I t) (p q : ℝ) :
    (∃ f ≠ 0, L (L f) + p • L f + q • f = 0) ↔ ∃ i, t i ^ 2 + p * t i + q = 0 := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨i, hi⟩ := hS.separates f hf
    refine ⟨i, ?_⟩
    have h' := congrArg (hS.coeff i) h
    simp only [map_add, map_smul, hS.diagonal, smul_eq_mul, map_zero] at h'
    have h2 : (t i ^ 2 + p * t i + q) * hS.coeff i f = 0 := by linear_combination h'
    exact (mul_eq_zero.mp h2).resolve_right hi
  · rintro ⟨i, hi⟩
    obtain ⟨u, hu, hLu⟩ := hS.modes i
    refine ⟨u, hu, ?_⟩
    rw [hLu, map_smul, hLu, smul_smul, smul_smul, ← add_smul, ← add_smul]
    have : t i * t i + p * t i + q = 0 := by linear_combination hi
    rw [this, zero_smul]

end OMA.MO221514

open OMA.S_mo_221514 OMA.MO221514 in
theorem OMA.solution : type_of% @OMA.S_mo_221514.main := by
  intro U _ _ I t
  refine ⟨fun L hS p q => part1 t L hS p q, ?_⟩
  intro V _ _ d c hS a b ha hb
  constructor
  · rintro ⟨u, v, hne, h1, h2⟩
    by_cases hu : u = 0
    · exfalso
      subst hu
      simp only [map_zero, smul_zero, zero_add] at h1
      have hcv : c v = 0 := by
        have := h1.symm
        rcases smul_eq_zero.mp this with h | h
        · norm_num at h
        · exact h
      rw [hcv, map_zero, zero_add] at h2
      simp only [map_zero, smul_zero] at h2
      have hv : v = 0 := (smul_eq_zero.mp h2).resolve_left hb
      rcases hne with h | h
      · exact h rfl
      · exact h hv
    · have hA : (2 : ℝ) • c (d (c v)) = c (d (c (d u))) + a • c (d u) := by
        rw [← map_smul, ← map_smul, ← h1, map_add, map_add, map_smul, map_smul]
      have hB : c (d (c v)) + b • c v = (2 : ℝ) • c (d u) := by
        have := congrArg c h2
        simpa only [map_add, map_smul] using this
      have hC : (2 : ℝ) • c v = c (d u) + a • u := h1.symm
      have key : (c.comp d) ((c.comp d) u) + (a + b - 4) • (c.comp d) u + (a * b) • u = 0 := by
        simp only [LinearMap.comp_apply]
        linear_combination (norm := module) (-1 : ℝ) • hA + (2 : ℝ) • hB + (-b) • hC
      obtain ⟨i, hi⟩ := (part1 t (c.comp d) hS (a + b - 4) (a * b)).mp ⟨u, hu, key⟩
      refine ⟨i, ?_, by linear_combination hi⟩
      rcases (hS.nonneg i).lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h] at hi
        have : a * b = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact ha h'
        · exact hb h'
  · rintro ⟨i, hti, hi⟩
    obtain ⟨u, hu, hLu⟩ := hS.modes i
    have hLu' : c (d u) = t i • u := hLu
    have htne : t i ≠ 0 := ne_of_gt hti
    refine ⟨u, ((t i + a) / (2 * t i)) • d u, Or.inl hu, ?_, ?_⟩
    · rw [map_smul, hLu', smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
    · rw [map_smul, map_smul, hLu', map_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      linear_combination hi
