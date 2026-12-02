import OMAStatements.S_mo_410566
import Mathlib

open OMA.S_mo_410566 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A a b α hA hdet v
  let M := blockA A a b α
  have hTop (w : Fin m ⊕ Unit → ℝ) :
      (M *ᵥ w) ∘ Sum.inl = A *ᵥ (w ∘ Sum.inl) + (w (.inr ())) • a := by
    unfold M blockA
    rw [Matrix.fromBlocks_mulVec]
    funext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hInj := Matrix.mulVec_injective_of_det_ne_zero hA
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hwlast : w (.inr ()) ≠ 0 := by
    intro h
    have hz : A *ᵥ (w ∘ Sum.inl) = 0 := by
      have he := hTop w
      change M *ᵥ w = 0 at hw0
      rw [hw0,h,zero_smul,add_zero] at he
      exact he.symm
    have hleft : w ∘ Sum.inl = 0 :=
      hInj (by simpa using hz)
    apply hw
    funext i
    cases i with
    | inl i => exact congrFun hleft i
    | inr i => cases i; exact h
  let v₀ := (w (.inr ()))⁻¹ • (w ∘ Sum.inl)
  have heq : Sum.elim v₀ (fun _ : Unit => (1:ℝ)) = (w (.inr ()))⁻¹ • w := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => cases i; simp [hwlast]
  have hnull : M *ᵥ Sum.elim v₀ (fun _ => 1) = 0 := by
    rw [heq, Matrix.mulVec_smul, hw0, smul_zero]
  have hiff (z : Fin m → ℝ) (hz : M *ᵥ Sum.elim z (fun _ => 1) = 0) :
      A *ᵥ z + a = 0 := by
    have he := hTop (Sum.elim z (fun _ => 1))
    rw [hz] at he
    change (0 : Fin m → ℝ) = A *ᵥ z + (1:ℝ) • a at he
    simpa using he.symm
  change M *ᵥ Sum.elim v (fun _ => 1) = 0 ↔ _
  refine ⟨hiff v,fun h => ?_⟩
  have hh : v=v₀ := hInj (add_right_cancel (h.trans (hiff v₀ hnull).symm))
  rwa [hh]
