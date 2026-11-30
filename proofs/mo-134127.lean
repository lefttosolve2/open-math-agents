import OMAStatements.S_mo_134127
import Mathlib

namespace OMA.X_mo_134127
open OMA.S_mo_134127

lemma Jmul (x : V) : J.mulVec x = ![x 1, x 2, 0] := by
  ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end OMA.X_mo_134127

open OMA.X_mo_134127 OMA.S_mo_134127 in
theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  refine ⟨fun x => ?_, fun T h1 h2 => ?_, ?_⟩
  · rw [Jmul]
    constructor
    · rintro ⟨c, hc⟩
      have e0 := congrFun hc 0
      have e1 := congrFun hc 1
      have e2 := congrFun hc 2
      simp at e0 e1 e2
      by_cases hc0 : c = 0
      · subst hc0; simp at e0 e1; exact ⟨e0, e1⟩
      · have hx2 : x 2 = 0 := by simpa [hc0] using e2
        have hx1 : x 1 = 0 := by
          rw [hx2] at e1
          have : c * x 1 = 0 := by simpa [eq_comm] using e1
          simpa [hc0] using this
        exact ⟨hx1, hx2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨0, ?_⟩
      ext i; fin_cases i <;> simp [h1, h2]
  · have k1 : ∀ i j, (T * J) i j = (J * T) i j := fun i j => by rw [h1]
    have k2 : ∀ i j, (T * J.conjTranspose) i j = (J.conjTranspose * T) i j :=
      fun i j => by rw [h2]
    have a1 := k1 0 0; have a2 := k1 0 1; have a3 := k1 0 2
    have a4 := k1 1 0; have a5 := k1 1 1; have a6 := k1 1 2
    have a7 := k1 2 0; have a8 := k1 2 1; have a9 := k1 2 2
    have b1 := k2 0 0; have b2 := k2 0 1; have b3 := k2 0 2
    have b4 := k2 1 0; have b5 := k2 1 1; have b6 := k2 1 2
    have b7 := k2 2 0; have b8 := k2 2 1; have b9 := k2 2 2
    simp [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply] at a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9
    refine ⟨T 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · refine ⟨LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2), ?_, ?_, ?_⟩
    · refine ⟨fun x hx => by simp [axis] at hx; simp [hx.2], fun h => ?_⟩
      have : (![0, 1, 0] : V) ∈ axis := h (by simp)
      simp [axis] at this
    · refine ⟨Set.subset_univ _, fun h => ?_⟩
      have : (![0, 0, 1] : V) ∈ (LinearMap.ker (LinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 3 => ℂ) 2) : Set V) := h (Set.mem_univ _)
      simp at this
    · intro x _
      simp [Jmul]
