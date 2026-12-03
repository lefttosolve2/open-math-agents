import OMAStatements.S_mo_425670
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  open OMA.S_mo_425670 Matrix in
  intro k m A B
  let F (M : Matrix (Fin m) (Fin k) ℝ) :=
    (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) M).mulVecLin
  have hL (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) (j : Fin k) :
      F M v (Sum.inl j) = v j := by simp [F,fromRows_mulVec]
  have hR (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) (i : Fin m) :
      F M v (Sum.inr i) = (M *ᵥ v) i := by simp [F,fromRows_mulVec]
  have hinj : Function.Injective (F A) := by
    intro v w h
    funext j
    simpa only [hL] using congrFun h (Sum.inl j)
  constructor
  · exact (LinearEquiv.ofInjective (F A) hinj).symm.finrank_eq.trans (by simp)
  · intro h
    ext i j
    let e : Fin k → ℝ := Pi.single j (1 : ℝ)
    have he : F A e ∈ colSpace A := ⟨e,rfl⟩
    rw [h] at he
    obtain ⟨v,hv⟩ : ∃ v, F B v = F A e := he
    have hv' : v = e := by
      funext l
      simpa only [hL] using congrFun hv (Sum.inl l)
    subst v
    have hr := congrFun hv (Sum.inr i)
    simpa [hR,e,mulVec_single_one] using hr.symm
