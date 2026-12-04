import OMAStatements.S_mo_389165

namespace OMA.P_mo_389165

open OMA.S_mo_389165

theorem solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q φ hq hφ htr
  constructor
  · rintro ⟨ψ, _, hψ⟩ a x y
    rw [← hψ]
    have hzero : q (a * (x * y - y * x)) = 0 := by
      rw [map_mul, map_sub, map_mul, map_mul, mul_comm (q x) (q y), sub_self, mul_zero]
    rw [hzero, map_zero]
  · intro hcomm
    have hker : ∀ a : A, q a = 0 → φ a = 0 := by
      intro a hqa
      let I : Submodule ℂ A :=
        { carrier := {z : A | φ z = 0 ∧ ∀ w : A, φ (w * z) = 0}
          add_mem' := by
            rintro x y ⟨hx0, hxw⟩ ⟨hy0, hyw⟩
            refine ⟨by rw [map_add, hx0, hy0, add_zero], fun w => ?_⟩
            rw [mul_add, map_add, hxw w, hyw w, add_zero]
          zero_mem' := ⟨map_zero φ, fun w => by rw [mul_zero, map_zero]⟩
          smul_mem' := by
            rintro c x ⟨hx0, hxw⟩
            refine ⟨by rw [map_smul, hx0, smul_zero], fun w => ?_⟩
            rw [mul_smul_comm, map_smul, hxw w, smul_zero] }
      have hI_closed : IsClosed (I : Set A) := by
        have hcar : (I : Set A) = (φ ⁻¹' {0}) ∩ ⋂ w : A, ((fun z => φ (w * z)) ⁻¹' {0}) := by
          ext z
          simp [I]
        rw [hcar]
        refine (isClosed_singleton.preimage φ.continuous).inter ?_
        exact isClosed_iInter fun w =>
          isClosed_singleton.preimage (φ.continuous.comp (continuous_const_mul w))
      have haI : a ∈ I := (hq.2.2 a).mp hqa I hI_closed
        (fun x y hy => ⟨hy.2 x, fun w => by rw [← mul_assoc]; exact hy.2 (w * x)⟩)
        (fun x y hy => ⟨by rw [htr]; exact hy.2 x, fun w => by
          rw [← mul_assoc, htr (w * y) x, ← mul_assoc]; exact hy.2 (x * w)⟩)
        (fun x y => ⟨by rw [map_sub, htr x y, sub_self], fun w => hcomm w x y⟩)
      exact haI.1
    have hsurj : Function.Surjective q := fun b => by
      obtain ⟨a, ha, _⟩ := hq.2.1 b 1 zero_lt_one
      exact ⟨a, ha⟩
    choose lift hlift using hsurj
    have hwell : ∀ a : A, φ a = φ (lift (q a)) := by
      intro a
      have h0 : q (a - lift (q a)) = 0 := by rw [map_sub, hlift, sub_self]
      have hφ0 := hker _ h0
      rw [map_sub] at hφ0
      exact sub_eq_zero.mp hφ0
    let ψ_lin : B →ₗ[ℂ] ℂ :=
      { toFun := fun b => φ (lift b)
        map_add' := fun b₁ b₂ => by
          have hqeq : q (lift b₁ + lift b₂) = b₁ + b₂ := by rw [map_add, hlift, hlift]
          rw [← hqeq, ← hwell, map_add]
        map_smul' := fun c b => by
          have hqeq : q (c • lift b) = c • b := by rw [map_smul, hlift]
          rw [RingHom.id_apply, ← hqeq, ← hwell, map_smul] }
    have hbound : ∀ b : B, ‖ψ_lin b‖ ≤ 1 * ‖b‖ := by
      intro b
      rw [one_mul]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨a, ha, hna⟩ := hq.2.1 b ε hε
      have hval : ψ_lin b = φ a := by
        show φ (lift b) = φ a
        rw [← ha, ← hwell]
      rw [hval]
      calc ‖φ a‖ ≤ ‖φ‖ * ‖a‖ := φ.le_opNorm a
        _ = ‖a‖ := by rw [hφ.1, one_mul]
        _ ≤ ‖b‖ + ε := hna
    let ψ : B →L[ℂ] ℂ := ψ_lin.mkContinuous 1 hbound
    have hψ_comp : ∀ a : A, ψ (q a) = φ a := fun a => (hwell a).symm
    refine ⟨ψ, ⟨?_, ?_⟩, hψ_comp⟩
    · apply le_antisymm
      · exact LinearMap.mkContinuous_norm_le ψ_lin zero_le_one hbound
      · rw [← hφ.1]
        refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg ψ) fun a => ?_
        rw [← hψ_comp a]
        calc ‖ψ (q a)‖ ≤ ‖ψ‖ * ‖q a‖ := ψ.le_opNorm (q a)
          _ ≤ ‖ψ‖ * ‖a‖ := mul_le_mul_of_nonneg_left (hq.1 a) (norm_nonneg ψ)
    · intro b
      have hqstar : q (star (lift b) * lift b) = star b * b := by
        rw [map_mul, map_star, hlift]
      rw [← hqstar, hψ_comp]
      exact hφ.2 (lift b)

end OMA.P_mo_389165

theorem OMA.solution : type_of% @OMA.S_mo_389165.main :=
  OMA.P_mo_389165.solution
