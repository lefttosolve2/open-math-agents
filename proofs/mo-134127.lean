import OMAStatements.S_mo_134127
import Mathlib

theorem opus37_Jmul (x : Fin 3 → ℂ) :
    OMA.S_mo_134127.J.mulVec x = ![x 1, x 2, 0] := by
  ext i
  fin_cases i <;> simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  refine ⟨fun x => ?_, fun T h1 h2 => ?_, ?_⟩
  · rw [opus37_Jmul]
    constructor
    · rintro ⟨c, hc⟩
      have e0 : x 1 = c * x 0 := by simpa using congrFun hc 0
      have e1 : x 2 = c * x 1 := by simpa using congrFun hc 1
      have e2 : (0 : ℂ) = c * x 2 := by simpa using congrFun hc 2
      by_cases hc0 : c = 0
      · subst hc0
        simp at e0 e1
        exact ⟨e0, e1⟩
      · have hx2 : x 2 = 0 := by
          rcases mul_eq_zero.mp e2.symm with h | h
          · exact absurd h hc0
          · exact h
        have hx1 : x 1 = 0 := by
          rw [hx2] at e1
          rcases mul_eq_zero.mp e1.symm with h | h
          · exact absurd h hc0
          · exact h
        exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨0, ?_⟩
      ext i
      fin_cases i <;> simp [hx1, hx2]
  · have hJ : OMA.S_mo_134127.J.conjTranspose = !![0, 0, 0; 1, 0, 0; 0, 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_134127.J, Matrix.conjTranspose_apply]
    rw [hJ] at h2
    refine ⟨T 0 0, ?_⟩
    have q := fun i j => congrFun (congrFun h1 i) j
    have r := fun i j => congrFun (congrFun h2 i) j
    simp only [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] at q r
    have q00 := q 0 0; have q01 := q 0 1; have q02 := q 0 2
    have q10 := q 1 0; have q11 := q 1 1; have q12 := q 1 2
    have q20 := q 2 0; have q21 := q 2 1; have q22 := q 2 2
    have r00 := r 0 0; have r01 := r 0 1; have r02 := r 0 2
    have r10 := r 1 0; have r11 := r 1 1; have r12 := r 1 2
    have r20 := r 2 0; have r21 := r 2 1; have r22 := r 2 2
    simp at q00 q01 q02 q10 q11 q12 q20 q21 q22 r00 r01 r02 r10 r11 r12 r20 r21 r22
    clear q r h1 h2 hJ
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · refine ⟨LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2), ?_, ?_, ?_⟩
    · constructor
      · intro x hx
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        exact hx.2
      · intro h
        have := h (show (![0, 1, 0] : Fin 3 → ℂ) ∈ _ by simp)
        simp [OMA.S_mo_134127.axis] at this
    · constructor
      · exact Set.subset_univ _
      · intro h
        have := h (Set.mem_univ (![0, 0, 1] : Fin 3 → ℂ))
        simp at this
    · intro x hx
      simp only [LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
      rw [opus37_Jmul]
      simp
