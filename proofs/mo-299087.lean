import OMAStatements.S_mo_299087
import Mathlib
open OMA.S_mo_299087

theorem OMA.solution : type_of% @OMA.S_mo_299087.main := by
  let A : V [⋀^Fin 2]→ₗ[ℂ] ℂ := Matrix.detRowAlternating.compLinearMap (LinearMap.pi ![LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ])
  have formula (m : Fin 2 → V) : A m = (m 0).1 * (m 1).2 - (m 0).2 * (m 1).1 := Matrix.det_fin_two _
  have bound (m : Fin 2 → V) : ‖A m‖ ≤ 2 * ∏ i, ‖m i‖ := by
    rw [formula, Fin.prod_univ_two]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ‖m 0‖ * ‖m 1‖ + ‖m 0‖ * ‖m 1‖ := by
        simp only [norm_mul]
        gcongr
        · exact norm_fst_le _
        · exact norm_snd_le _
        · exact norm_snd_le _
        · exact norm_fst_le _
      _ = _ := by ring
  let S := A.mkContinuous 2 bound
  have evalS (v w : V) : S ![v,w] = v.1 * w.2 - v.2 * w.1 := formula ![v,w]
  refine ⟨Metric.isOpen_ball.prod Metric.isOpen_ball, ⟨(0,0), ?_, ?_⟩, fun _ => S, fun _ => evalS, differentiable_const _, ?_, ?_, ?_, ?_, fun _ => hasFDerivAt_fst, ?_, ?_⟩
  · simp [disk]
  · simp [disk]
  · intro p
    ext m
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  · intro p v h
    have h0 := h (1,0)
    have h1 := h (0,1)
    simp [evalS] at h0 h1
    exact Prod.ext h1 h0
  · intro a ha
    ext p
    constructor
    · rintro ⟨hp, e⟩
      exact ⟨p.2, hp.2, Prod.ext e.symm rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨ha,hz⟩,rfl⟩
  · intro a z
    exact (hasFDerivAt_const a z).prodMk (hasFDerivAt_id z)
  · intro p hp v
    constructor
    · intro h
      simpa [evalS] using h (0,1) rfl
    · intro hv w hw
      simp [evalS,hv,hw]
  · intro f hf hr z
    apply hf.apply_eq_apply_of_bounded _ z 0
    apply (Metric.isBounded_ball (x := (0 : V)) (r := 1)).subset
    intro p hp
    obtain ⟨h1,h2⟩ := hr hp
    simpa [Metric.mem_ball,Prod.norm_def,max_lt_iff] using (show ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 by simpa [disk,Metric.mem_ball] using And.intro h1 h2)
