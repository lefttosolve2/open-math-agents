import OMAStatements.S_mo_168721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168721.main := by
  intro k n hkn A
  let ext : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun j => if h : (j : ℕ) < k + 1 then LinearMap.proj ⟨j, h⟩ else 0
  have hext : ∀ w j, ext w j = if h : (j : ℕ) < k + 1 then w ⟨j, h⟩ else 0 := by
    intro w j
    simp only [ext, LinearMap.pi_apply]
    split_ifs <;> simp
  let f := (Matrix.mulVecLin A).comp ext
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hf
  refine ⟨ext w, ?_, ?_, ?_⟩
  · intro h
    apply hw0
    funext i
    have := congrFun h ⟨i, by omega⟩
    rw [hext] at this
    simpa [i.isLt] using this
  · simpa [f] using hw
  · intro j hj
    rw [hext]
    simp [show ¬ ((j : ℕ) < k + 1) by omega]
