import OMAStatements.S_mo_333880

open OMA.S_mo_333880

theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H V _ _ _ _ E O ρ μ hEO hE hO
  dsimp only
  set W := weight ρ μ
  set U := E.comap W.subtype
  set D := O.comap W.subtype
  have hW : ∀ x, x ∈ W ↔ ∀ h, ρ h x = μ h • x := by
    intro x
    simp [W, weight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hUD : IsCompl U D := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxD
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hEO.disjoint x.1 hxU hxD
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : (x : V) ∈ E ⊔ O := by
        rw [hEO.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hx with ⟨e, heE, o, hoO, heo⟩
      have heW : e ∈ W := by
        rw [hW]
        intro h
        have h1 : ρ h e + ρ h o = μ h • e + μ h • o := by
          rw [← map_add, heo, ← smul_add, heo]
          exact (hW x.1).mp x.2 h
        have hdiff : ρ h e - μ h • e = μ h • o - ρ h o := by
          calc
            ρ h e - μ h • e = (ρ h e + ρ h o) - ρ h o - μ h • e := by abel
            _ = (μ h • e + μ h • o) - ρ h o - μ h • e := by rw [h1]
            _ = μ h • o - ρ h o := by abel
        have hmemE : ρ h e - μ h • e ∈ E :=
          E.sub_mem (hE h e heE) (E.smul_mem (μ h) heE)
        have hmemO : ρ h e - μ h • e ∈ O := by
          rw [hdiff]
          exact O.sub_mem (O.smul_mem (μ h) hoO) (hO h o hoO)
        have hzero : ρ h e - μ h • e = 0 :=
          Submodule.disjoint_def.mp hEO.disjoint _ hmemE hmemO
        exact sub_eq_zero.mp hzero
      have hoW : o ∈ W := by
        have ho_eq : o = x.1 - e := eq_sub_of_add_eq' heo
        rw [ho_eq]
        exact W.sub_mem x.2 heW
      refine Submodule.mem_sup.mpr ⟨⟨e, heW⟩, heE, ⟨o, hoW⟩, hoO, ?_⟩
      exact Subtype.ext heo
  refine ⟨hW, hUD, ?_⟩
  intro hfin
  let P : Module.End ℂ W := U.projection D hUD - D.projection U hUD.symm
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [P, LinearMap.sub_apply]
    rw [Submodule.projection_apply_of_mem_left hUD hx,
      Submodule.projection_apply_of_mem_right hUD.symm hx, sub_zero]
  · intro x hx
    simp only [P, LinearMap.sub_apply]
    rw [Submodule.projection_apply_of_mem_right hUD hx,
      Submodule.projection_apply_of_mem_left hUD.symm hx, zero_sub]
  · exact LinearMap.trace_id ℂ W
  · simp only [strace, mul_one, P, map_sub]
    have htrU : LinearMap.trace ℂ W (U.projection D hUD) = (Module.finrank ℂ U : ℂ) := by
      change LinearMap.trace ℂ W (U.subtype ∘ₗ U.projectionOnto D hUD) = _
      rw [LinearMap.trace_comp_comm']
      have hid : U.projectionOnto D hUD ∘ₗ U.subtype = LinearMap.id :=
        LinearMap.ext fun u => Submodule.projectionOnto_apply_left hUD u
      rw [hid, LinearMap.trace_id]
    have htrD : LinearMap.trace ℂ W (D.projection U hUD.symm) = (Module.finrank ℂ D : ℂ) := by
      change LinearMap.trace ℂ W (D.subtype ∘ₗ D.projectionOnto U hUD.symm) = _
      rw [LinearMap.trace_comp_comm']
      have hid : D.projectionOnto U hUD.symm ∘ₗ D.subtype = LinearMap.id :=
        LinearMap.ext fun d => Submodule.projectionOnto_apply_left hUD.symm d
      rw [hid, LinearMap.trace_id]
    rw [htrU, htrD]
  · intro A B hPA
    simp only [strace, mul_sub, map_sub]
    have h1 : P * (A * B) = A * (P * B) := by
      rw [← mul_assoc, hPA, mul_assoc]
    have h2 : P * (B * A) = (P * B) * A := by
      rw [← mul_assoc]
    rw [h1, h2, LinearMap.trace_mul_comm ℂ A (P * B), sub_self]
  · intro A B hPA
    simp only [strace, mul_add, map_add]
    have h1 : P * (A * B) = -(A * (P * B)) := by
      rw [← mul_assoc, hPA]
      exact LinearMap.ext fun x => by simp [Module.End.mul_apply]
    have h2 : P * (B * A) = (P * B) * A := by
      rw [← mul_assoc]
    rw [h1, h2, map_neg, LinearMap.trace_mul_comm ℂ A (P * B), neg_add_cancel]
