import OMAStatements.S_mo_474741

-- Problem: Function composition inside implicit function equation
-- Upstream: formal-conjectures statements/mo-474741.lean:0 (declaration OMA.S_mo_474741.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof. Take `n = 1` and `f(x, y, z) = x₀² · (1)`. It is analytic (a polynomial) with `f(0) = 0`,
and all three partial derivatives at `0` vanish, so `X = 0` solves `f'₁ + f'₂ X + f'₃ X² = 0`.
But `f(x, φ(x), φ(φ(x))) = x₀²` is nonzero at every `x = t·(1)` with `t ≠ 0`, whatever `φ` is,
so no `φ` satisfies the equation on a neighbourhood of `0`.
-/

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_474741.main := by
  intro h
  let c : OMA.S_mo_474741.V 1 := fun _ => 1
  let p0 : OMA.S_mo_474741.V 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let f : OMA.S_mo_474741.V 1 × OMA.S_mo_474741.V 1 × OMA.S_mo_474741.V 1 →
      OMA.S_mo_474741.V 1 := fun p => (p.1 0) ^ 2 • c
  have hlin : AnalyticAt ℝ (fun p : OMA.S_mo_474741.V 1 × OMA.S_mo_474741.V 1 ×
      OMA.S_mo_474741.V 1 => p.1 0) 0 :=
    (p0.comp (ContinuousLinearMap.fst ℝ (OMA.S_mo_474741.V 1) (OMA.S_mo_474741.V 1 × OMA.S_mo_474741.V 1))).analyticAt _
  have hf : AnalyticAt ℝ f 0 := (hlin.pow 2).smul analyticAt_const
  have hf0 : f 0 = 0 := by simp [f]
  have hd1 : fderiv ℝ (fun x => f (x, 0, 0)) 0 = 0 := by
    have h1 : HasFDerivAt (fun x : OMA.S_mo_474741.V 1 => x 0) p0 0 := p0.hasFDerivAt
    have h2 := (h1.pow 2).smul_const c
    have h3 := h2.congr_fderiv
      (show _ = (0 : OMA.S_mo_474741.V 1 →L[ℝ] OMA.S_mo_474741.V 1) by ext; simp)
    exact h3.fderiv
  have hd2 : fderiv ℝ (fun y => f (0, y, 0)) 0 = 0 := by simp [f]
  have hd3 : fderiv ℝ (fun z => f (0, 0, z)) 0 = 0 := by simp [f]
  obtain ⟨φ, -, -, hev⟩ := h 1 f hf hf0 ⟨0, by simp [hd1, hd2, hd3]⟩
  have ht : Tendsto (fun t : ℝ => t • c) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • c) (𝓝 0) (𝓝 ((0:ℝ) • c)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htt, ht0⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
  have := congrFun htt 0
  simp [f, c] at this
  exact ht0 this
