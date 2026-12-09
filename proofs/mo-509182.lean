import OMAStatements.S_mo_509182
import Mathlib

-- Problem: mo-509182
-- Upstream: https://mathoverflow.net/questions/509182
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux509182

open HopfAlgebra Coalgebra WithConv TensorProduct

variable {B : Type} [Ring B] [HopfAlgebra ℂ B] [StarRing B] [StarModule ℂ B]

noncomputable def T : B →ₗ[ℂ] B where
  toFun b := star (antipode ℂ (star b))
  map_add' x y := by simp
  map_smul' c x := by simp [star_smul]

theorem key (hc : ∀ b : B, comul (R := ℂ) (star b) = star (comul (R := ℂ) b))
    (he : ∀ b : B, counit (R := ℂ) (star b) = star (counit (R := ℂ) b)) (b : B) :
    antipode ℂ (star (antipode ℂ (star b))) = b := by
  have h : (LinearMap.id : B →ₗ[ℂ] B) = antipode ℂ ∘ₗ T := by
    apply WithConv.toConv_injective
    apply left_inv_eq_right_inv (a := toConv (antipode ℂ (A := B)))
    · exact LinearMap.id_mul_antipode
    · ext x
      let r := Coalgebra.Repr.arbitrary ℂ x
      let r' : Coalgebra.Repr ℂ (star x) _ :=
        { index := r.index
          left := fun i => star (r.left i)
          right := fun i => star (r.right i)
          eq := by
            rw [hc, ← r.eq, star_sum]
            simp }
      rw [r.convMul_apply]
      have e : ∀ i ∈ r.index, antipode ℂ (r.left i) * (antipode ℂ ∘ₗ T) (r.right i)
          = antipode ℂ (star (r'.left i * antipode ℂ (r'.right i))) := by
        intro i _
        simp [T, r', antipode_mul_antidistrib]
      rw [Finset.sum_congr rfl e, ← map_sum, ← star_sum,
        sum_mul_antipode_eq_algebraMap_counit r', he, ← algebraMap_star_comm, star_star]
      simp [Algebra.algebraMap_eq_smul_one]
  have := congrArg (fun f : B →ₗ[ℂ] B => f b) h
  exact this.symm

end OMA.Aux509182

open HopfAlgebra Coalgebra OMA.Aux509182 in
theorem OMA.solution : type_of% @OMA.S_mo_509182.main := by
  intro A B _ _ _ _ _ _ _ _ hc he φ hstd hnd
  have hk := key hc he
  constructor
  · intro halt b
    have h1 : ∀ b : B, star (antipode ℂ b) = antipode ℂ (star b) := by
      intro b
      have : star (antipode ℂ b) - antipode ℂ (star b) = 0 := by
        apply hnd
        intro a
        have := (hstd a b).symm.trans (halt a b)
        have := star_injective this
        rw [map_sub, this, sub_self]
      exact sub_eq_zero.1 this
    have := hk b
    rw [h1 (star b), star_star] at this
    exact this
  · intro h2 a b
    have h3 : ∀ b : B, star (antipode ℂ (star b)) = antipode ℂ b := by
      intro b
      have := congrArg (antipode ℂ) (hk b)
      rw [h2] at this
      exact this
    have h4 := h3 (star b)
    rw [star_star] at h4
    rw [hstd, h4]
