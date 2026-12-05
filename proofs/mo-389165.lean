import OMAStatements.S_mo_389165

/-!
# Proof for MO 389165

For a tracial state `φ` on a (possibly nonunital) `C*`-algebra `A` with abelianization
`q : A →⋆ₙₐ[ℂ] B`:
- If `φ = ψ ∘ q` with `ψ` a state on commutative `B`, then `q (a * (x * y - y * x)) = 0`
  forces `φ (a * (x * y - y * x)) = 0`.
- Conversely, if `φ (a * (x * y - y * x)) = 0` for all `a, x, y`, then
  `I = {u : A | φ u = 0 ∧ ∀ c, φ (c * u) = 0}` is a closed two-sided ideal containing all
  commutators, so `ker q ⊆ I ⊆ ker φ`. Using `IsAbelianization`, `q` is surjective and
  `ψ (q a) := φ a` is well-defined, `ℂ`-linear, has norm `1`, and is positive on `star y * y`.
-/

open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q φ hq_ab hφ htrace
  constructor
  · rintro ⟨ψ, _, hcomp⟩ a x y
    rw [← hcomp]
    have hq : q (a * (x * y - y * x)) = 0 := by
      simp [mul_comm (q x) (q y)]
    rw [hq, map_zero]
  · intro hvanish
    let I : Submodule ℂ A :=
      { carrier := {u : A | φ u = 0 ∧ ∀ c : A, φ (c * u) = 0}
        add_mem' := fun {u v} hu hv =>
          ⟨by simp [hu.1, hv.1], fun c => by simp [mul_add, hu.2 c, hv.2 c]⟩
        zero_mem' := ⟨map_zero φ, fun c => by simp⟩
        smul_mem' := fun r {u} hu =>
          ⟨by simp [hu.1], fun c => by simp [mul_smul_comm, hu.2 c]⟩ }
    have hI_closed : IsClosed (I : Set A) := by
      have heq : (I : Set A) =
          (φ ⁻¹' ({0} : Set ℂ)) ∩ ⋂ c : A, ((fun u : A => φ (c * u)) ⁻¹' ({0} : Set ℂ)) := by
        ext u
        simp [I]
      rw [heq]
      refine (isClosed_singleton.preimage φ.continuous).inter (isClosed_iInter fun c => ?_)
      exact isClosed_singleton.preimage (φ.continuous.comp (continuous_const.mul continuous_id))
    have hI_left : ∀ x y : A, y ∈ I → x * y ∈ I := by
      intro x y hy
      refine ⟨hy.2 x, fun c => ?_⟩
      rw [← mul_assoc]
      exact hy.2 (c * x)
    have hI_right : ∀ x y : A, y ∈ I → y * x ∈ I := by
      intro x y hy
      refine ⟨by rw [htrace y x]; exact hy.2 x, fun c => ?_⟩
      calc
        φ (c * (y * x)) = φ ((c * y) * x) := by rw [mul_assoc]
        _ = φ (x * (c * y)) := htrace (c * y) x
        _ = φ ((x * c) * y) := by rw [mul_assoc]
        _ = 0 := hy.2 (x * c)
    have hI_comm : ∀ x y : A, x * y - y * x ∈ I :=
      fun x y => ⟨by simp [htrace x y], fun c => hvanish c x y⟩
    have hker : ∀ a : A, q a = 0 → φ a = 0 :=
      fun a ha => ((hq_ab.2.2 a).mp ha I hI_closed hI_left hI_right hI_comm).1
    have hq_surj : Function.Surjective q := fun b =>
      let ⟨a, ha, _⟩ := hq_ab.2.1 b 1 zero_lt_one
      ⟨a, ha⟩
    let s : B → A := fun b => Classical.choose (hq_surj b)
    have hs : ∀ b : B, q (s b) = b := fun b => Classical.choose_spec (hq_surj b)
    have hwell : ∀ a : A, φ (s (q a)) = φ a := fun a => by
      rw [← sub_eq_zero, ← map_sub]
      exact hker _ (by simp [hs])
    let ψ0 : B →ₗ[ℂ] ℂ :=
      { toFun := fun b => φ (s b)
        map_add' := fun x y => by
          obtain ⟨a₁, rfl⟩ := hq_surj x
          obtain ⟨a₂, rfl⟩ := hq_surj y
          rw [← map_add, hwell (a₁ + a₂), map_add, hwell a₁, hwell a₂]
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := hq_surj x
          rw [← map_smul, hwell (r • a), map_smul, hwell a]
          rfl }
    let ψ : B →L[ℂ] ℂ := LinearMap.mkContinuous ψ0 1 fun b => by
      rw [one_mul]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨a, rfl, ha_norm⟩ := hq_ab.2.1 b ε hε
      have hval : ψ0 (q a) = φ a := hwell a
      rw [hval]
      calc
        ‖φ a‖ ≤ ‖φ‖ * ‖a‖ := φ.le_opNorm a
        _ = ‖a‖ := by rw [hφ.1, one_mul]
        _ ≤ ‖q a‖ + ε := ha_norm
    have hcomp : ∀ a : A, ψ (q a) = φ a := fun a => hwell a
    have hnorm_le : ‖ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le ψ0 zero_le_one _
    have hnorm_ge : 1 ≤ ‖ψ‖ := by
      rw [← hφ.1]
      refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg ψ) fun a => ?_
      rw [← hcomp a]
      calc
        ‖ψ (q a)‖ ≤ ‖ψ‖ * ‖q a‖ := ψ.le_opNorm (q a)
        _ ≤ ‖ψ‖ * ‖a‖ := mul_le_mul_of_nonneg_left (hq_ab.1 a) (norm_nonneg ψ)
    refine ⟨ψ, ⟨le_antisymm hnorm_le hnorm_ge, fun y => ?_⟩, hcomp⟩
    obtain ⟨x, rfl⟩ := hq_surj y
    rw [← map_star, ← map_mul, hcomp]
    exact hφ.2 x
