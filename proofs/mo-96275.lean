import OMAStatements.S_mo_96275

namespace OMA.P_mo_96275

open OMA.S_mo_96275
open scoped InnerProductSpace

universe u v

theorem solution : type_of% @OMA.S_mo_96275.main.{u, v} := by
  intro E _ _ _ F _ _ A B i hAsymm hi hcomm r hBr hBmin
  have hAr : isEigenvalue A r := by
    obtain ⟨y, hy, hBy⟩ := hBr
    refine ⟨i y, fun h0 => hy (hi (by rw [h0, map_zero])), ?_⟩
    have h1 : A (i y) = i (B y) := congrFun (congrArg DFunLike.coe hcomm) y
    rw [h1, hBy, map_smul]
  constructor
  · rintro ⟨_, hAmin⟩ s x _ hx hAx
    exact hAmin s ⟨x, hx, hAx⟩
  · intro horth
    refine ⟨hAr, fun s hs => ?_⟩
    obtain ⟨v, hv, hAv⟩ := hs
    have hcomp : LinearMap.range i ⊔ (LinearMap.range i)ᗮ = ⊤ :=
      Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hv_mem : v ∈ LinearMap.range i ⊔ (LinearMap.range i)ᗮ := by
      rw [hcomp]; trivial
    obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp hv_mem
    have hAu : A u ∈ LinearMap.range i := by
      obtain ⟨y, rfl⟩ := hu
      exact ⟨B y, (congrFun (congrArg DFunLike.coe hcomm) y).symm⟩
    have hAw : A w ∈ (LinearMap.range i)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro z ⟨y, rfl⟩
      rw [← hAsymm (i y) w]
      have hAy : A (i y) ∈ LinearMap.range i :=
        ⟨B y, (congrFun (congrArg DFunLike.coe hcomm) y).symm⟩
      exact (Submodule.mem_orthogonal _ _).mp hw (A (i y)) hAy
    have hdiff_eq : A u - s • u = s • w - A w := by
      have h1 : A u + A w = s • u + s • w := by
        rw [← map_add, huv, hAv, ← huv, smul_add]
      rw [sub_eq_iff_eq_add]
      calc A u = (A u + A w) - A w := (add_sub_cancel_right _ _).symm
        _ = (s • u + s • w) - A w := by rw [h1]
        _ = s • w - A w + s • u := by abel
    have hdiff_mem1 : A u - s • u ∈ LinearMap.range i :=
      Submodule.sub_mem _ hAu (Submodule.smul_mem _ s hu)
    have hdiff_mem2 : A u - s • u ∈ (LinearMap.range i)ᗮ := by
      rw [hdiff_eq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ s hw) hAw
    have hdiff0 : A u - s • u = 0 := by
      have hmem : A u - s • u ∈ (⊥ : Submodule ℝ E) := by
        rw [← Submodule.inf_orthogonal_eq_bot (LinearMap.range i)]
        exact ⟨hdiff_mem1, hdiff_mem2⟩
      exact (Submodule.mem_bot ℝ).mp hmem
    have hAu_eq : A u = s • u := sub_eq_zero.mp hdiff0
    have hAw_eq : A w = s • w := (sub_eq_zero.mp (hdiff_eq.symm.trans hdiff0)).symm
    by_cases hu0 : u = 0
    · have hw0 : w ≠ 0 := fun h0 => hv (by rw [← huv, hu0, h0, add_zero])
      exact horth s w hw hw0 hAw_eq
    · obtain ⟨y, rfl⟩ := hu
      have hy0 : y ≠ 0 := fun h0 => hu0 (by rw [h0, map_zero])
      have hBy : B y = s • y := by
        apply hi
        have h1 : A (i y) = i (B y) := congrFun (congrArg DFunLike.coe hcomm) y
        rw [← h1, hAu_eq, map_smul]
      exact hBmin s ⟨y, hy0, hBy⟩

end OMA.P_mo_96275

theorem OMA.solution : type_of% @OMA.S_mo_96275.main :=
  OMA.P_mo_96275.solution
