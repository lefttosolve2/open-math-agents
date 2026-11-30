import OMAStatements.S_mo_420637

open OMA.S_mo_420637 Set
open scoped Matrix

private theorem closureCriterion (w : ℂ → Mat) (hw : Continuous w)
    (hinv : ∀ x ≠ 0, (w x).det ≠ 0) :
    w 0 ∈ zariskiClosure (orbit 1) := by
  intro f hf
  let F : ℂ → ℂ := fun x => MvPolynomial.eval (fun ij => w x ij.1 ij.2) f
  have he : Continuous (fun x (ij : Fin 2 × Fin 2) => w x ij.1 ij.2) :=
    continuous_pi fun ij => (continuous_pi_iff.mp (continuous_pi_iff.mp hw ij.1)) ij.2
  have hF : Continuous F := (MvPolynomial.continuous_eval (p := f)).comp he
  have hc : IsClosed {x | F x = 0} := isClosed_eq hF continuous_const
  have hsub : ({0}ᶜ : Set ℂ) ⊆ {x | F x = 0} := by
    intro x hx
    change x ≠ 0 at hx
    apply hf
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (w x) (hinv x hx), by simp⟩
  exact (closure_minimal hsub hc) ((dense_compl_singleton (0 : ℂ)) 0)

theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  constructor
  · let w : ℂ → Mat := fun x => !![x, 0; 0, x]
    have hw : Continuous w := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      fin_cases i <;> fin_cases j <;> simp [w] <;> fun_prop
    have hz : w 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w]
    rw [← hz]
    apply closureCriterion w hw
    intro x hx
    simpa [w, Matrix.det_fin_two] using mul_ne_zero hx hx
  · let w : ℂ → ℂ → Mat := fun t x => !![1, t; 0, x]
    refine ⟨fun t => w t 0, ?_, ?_⟩
    · intro t
      apply closureCriterion (w t)
      · apply continuous_pi
        intro i
        apply continuous_pi
        intro j
        fin_cases i <;> fin_cases j <;> simp [w] <;> fun_prop
      · intro x hx
        simpa [w, Matrix.det_fin_two] using hx
    · rintro s t ⟨g, hg⟩
      have h0 : (g : Mat) 0 0 = 1 := by
        simpa [w, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Mat => M 0 0) hg
      simpa [w, Matrix.mul_apply, Fin.sum_univ_two, h0] using congrArg (fun M : Mat => M 0 1) hg
