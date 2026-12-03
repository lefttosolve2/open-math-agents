import OMAStatements.S_mo_466097
import Mathlib

open OMA.S_mo_466097 in
theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, hk, hb⟩
    refine ⟨c, fun hmem => ?_⟩
    let φ : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ j, v j * d j
        map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [Finset.mul_sum, mul_assoc] }
    have hle : Submodule.span (ZMod 2) (Set.range fun k => row (a k) c) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hk k
    have h0 : φ (row b c) = 0 := hle hmem
    have h1 : φ (row b c) = 1 := hb
    rw [h0] at h1
    exact zero_ne_one h1
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
    have key : ∀ v : Fin q → ZMod 2,
        ∑ j, v j * f (fun k => if j = k then 1 else 0) = f v := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp [smul_eq_mul]
    refine ⟨c, fun j => f (fun k => if j = k then 1 else 0), fun k => ?_, ?_⟩
    · rw [key]
      have hm : f (row (a k) c) ∈ (Submodule.span (ZMod 2) (Set.range fun k => row (a k) c)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
      rw [hf2, Submodule.mem_bot] at hm
      exact hm
    · rw [key]
      generalize f (row b c) = z at hf1 ⊢
      fin_cases z
      · exact absurd rfl hf1
      · rfl
