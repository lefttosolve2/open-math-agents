import OMAStatements.S_mo_134127
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  open OMA.S_mo_134127 in
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hJ : ∀ c : ℂ, J.mulVec x = c • x ↔
        (x 1 = c * x 0 ∧ x 2 = c * x 1 ∧ 0 = c * x 2) := by
      intro c
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
        exact ⟨h0, h1, by rcases h2 with h | h <;> simp [h]⟩
      · rintro ⟨h0, h1, h2⟩
        funext i
        fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> first | assumption | exact mul_eq_zero.mp h2.symm
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨h0, h1, h2⟩ := (hJ c).mp hc
      by_cases hc0 : c = 0
      · subst hc0
        simp at h0 h1
        exact ⟨h0, h1⟩
      · have e2 : x 2 = 0 := by
          rcases mul_eq_zero.mp h2.symm with h | h
          · exact absurd h hc0
          · exact h
        have e1 : x 1 = 0 := by
          rw [e2] at h1
          rcases mul_eq_zero.mp h1.symm with h | h
          · exact absurd h hc0
          · exact h
        exact ⟨e1, e2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨0, (hJ 0).mpr ⟨?_, ?_, ?_⟩⟩ <;> simp [h1, h2]
  · intro T h1 h2
    refine ⟨T 0 0, ?_⟩
    have ka := fun i j => congrFun (congrFun h1 i) j
    have kb := fun i j => congrFun (congrFun h2 i) j
    have a00 := ka 0 0
    have a01 := ka 0 1
    have a02 := ka 0 2
    have a10 := ka 1 0
    have a11 := ka 1 1
    have a12 := ka 1 2
    have a20 := ka 2 0
    have a21 := ka 2 1
    have a22 := ka 2 2
    have b00 := kb 0 0
    have b01 := kb 0 1
    have b02 := kb 0 2
    have b10 := kb 1 0
    have b11 := kb 1 1
    have b12 := kb 1 2
    have b20 := kb 2 0
    have b21 := kb 2 1
    have b22 := kb 2 2
    clear ka kb h1 h2
    simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply] at a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> first | assumption | exact a00.symm | exact b22.symm | exact a12.symm.trans b10
  · refine ⟨LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2), ?_, ?_, ?_⟩
    · constructor
      · intro x hx
        exact hx.2
      · intro h
        have := h (show (Pi.single 1 1 : V) ∈ _ from by simp)
        simp [axis] at this
    · constructor
      · exact Set.subset_univ _
      · intro h
        have := h (Set.mem_univ (Pi.single 2 1 : V))
        simp at this
    · intro x hx
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
