import OMAStatements.S_mo_323390
import Mathlib

open OMA.S_mo_323390

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  rintro M hM ⟨u, v, huv⟩
  wlog h : M u < M v generalizing u v
  · exact this v u huv.symm (lt_of_le_of_ne (not_lt.1 h) huv.symm)
  obtain ⟨α, hα⟩ := Circle.exp_surjective u
  obtain ⟨β0, hβ0⟩ := Circle.exp_surjective v
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = toIocMod h2pi α β0 := ⟨_, rfl⟩
  have hβmem : β ∈ Set.Ioc α (α + 2 * Real.pi) := by
    rw [hβdef]
    exact toIocMod_mem_Ioc h2pi α β0
  have hβ : Circle.exp β = v := by
    rw [← hβ0, Circle.exp_eq_exp]
    refine ⟨-(toIocDiv h2pi α β0), ?_⟩
    have h1 := self_sub_toIocMod h2pi α β0
    rw [← hβdef, zsmul_eq_mul] at h1
    push_cast
    linarith
  have hβlt : β < α + 2 * Real.pi := by
    refine lt_of_le_of_ne hβmem.2 ?_
    intro heq
    have h1 : Circle.exp β = u := by rw [heq, Circle.exp_add_two_pi, hα]
    rw [hβ] at h1
    exact huv (by rw [h1])
  have hg : Continuous (fun θ : ℝ => M (Circle.exp θ)) := hM.comp Circle.exp.continuous
  have hsub : Set.Ioo (M u) (M v) ⊆ {p : ℝ | IsDoublePoint M p} := by
    intro p hp
    have h1 : p ∈ (fun θ : ℝ => M (Circle.exp θ)) '' Set.Ioo α β := by
      apply intermediate_value_Ioo hβmem.1.le hg.continuousOn
      show p ∈ Set.Ioo (M (Circle.exp α)) (M (Circle.exp β))
      rw [hα, hβ]
      exact hp
    have h2 : p ∈ (fun θ : ℝ => M (Circle.exp θ)) '' Set.Ioo β (α + 2 * Real.pi) := by
      apply intermediate_value_Ioo' hβlt.le hg.continuousOn
      show p ∈ Set.Ioo (M (Circle.exp (α + 2 * Real.pi))) (M (Circle.exp β))
      rw [Circle.exp_add_two_pi, hα, hβ]
      exact hp
    obtain ⟨θ1, hθ1, hv1⟩ := h1
    obtain ⟨θ2, hθ2, hv2⟩ := h2
    refine ⟨Circle.exp θ1, Circle.exp θ2, ?_, hv1, hv2⟩
    intro heq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 heq
    have hd1 : 0 < θ2 - θ1 := by linarith [hθ1.2, hθ2.1]
    have hd2 : θ2 - θ1 < 2 * Real.pi := by linarith [hθ1.1, hθ2.2]
    have hm' : (-(m : ℝ)) * (2 * Real.pi) = θ2 - θ1 := by linarith
    have h3 : (0 : ℝ) < -(m : ℝ) := by
      by_contra hc
      have hc' : -(m : ℝ) ≤ 0 := not_lt.1 hc
      nlinarith
    have h4 : -(m : ℝ) < 1 := by
      by_contra hc
      have hc' : (1 : ℝ) ≤ -(m : ℝ) := not_lt.1 hc
      nlinarith
    have h5 : (0 : ℤ) < -m := by exact_mod_cast h3
    have h6 : -m < (1 : ℤ) := by exact_mod_cast h4
    omega
  exact (Set.Ioo_infinite h).mono hsub
