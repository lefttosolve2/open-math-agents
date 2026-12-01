import OMAStatements.S_mo_216034

-- Counterexample (a resonance 2 = 2·1): V(x, y) = (2x + y², y) on ℝ², p = 0.
-- Along the x-axis, 2s χ'(s) = A χ(s) gives A c = 2c for c = Dφ(0)e₁. Along the y-axis,
-- s² w(s) + s ψ'(s) = A ψ(s); differentiating twice at 0 gives A b = b for b = Dφ(0)e₂ and
-- 2c + 2d = A d for d = ψ''(0). Writing d = v₀c + v₁b yields 2c + v₁b = 0, contradicting the
-- injectivity of Dφ(0).

namespace OMA.P_mo_216034

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def e (i : Fin 2) : E := EuclideanSpace.single i (1 : ℝ)

noncomputable def p0 : E →L[ℝ] ℝ := EuclideanSpace.proj 0
noncomputable def p1 : E →L[ℝ] ℝ := EuclideanSpace.proj 1

noncomputable def L : E →L[ℝ] E := (2 : ℝ) • p0.smulRight (e 0) + p1.smulRight (e 1)

noncomputable def V (z : E) : E := L z + (p1 z) ^ 2 • e 0

theorem e00 : e 0 0 = 1 := by simp [e]
theorem e01 : e 0 1 = 0 := by simp [e]
theorem e10 : e 1 0 = 0 := by simp [e]
theorem e11 : e 1 1 = 1 := by simp [e]

theorem p0_apply (z : E) : p0 z = z 0 := rfl
theorem p1_apply (z : E) : p1 z = z 1 := rfl

theorem L_apply (z : E) : L z = (2 * z 0) • e 0 + z 1 • e 1 := by
  simp [L, p0_apply, p1_apply, mul_smul]

theorem decomp (z : E) : z = z 0 • e 0 + z 1 • e 1 := by
  ext i; fin_cases i <;> simp [e00, e01, e10, e11]

theorem V_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V := by
  unfold V; fun_prop

theorem V_zero : V 0 = 0 := by simp [V]

theorem V_hasFDerivAt : HasFDerivAt V L 0 := by
  have h1 := (p1.hasFDerivAt (x := (0 : E))).pow 2
  have h2 := h1.smul_const (e 0)
  have h := L.hasFDerivAt.add h2
  have hz : ((2 • p1 0 ^ (2 - 1)) • p1).smulRight (e 0) = 0 := by
    ext z i
    simp [p1_apply]
  rw [hz, add_zero] at h
  exact h

theorem L_bij : Function.Bijective L := by
  constructor
  · intro z w h
    rw [L_apply, L_apply] at h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    simp [e00, e01, e10, e11] at h0 h1
    rw [decomp z, decomp w, h0, h1]
  · intro z
    refine ⟨(z 0 / 2) • e 0 + z 1 • e 1, ?_⟩
    rw [L_apply]
    conv_rhs => rw [decomp z]
    simp [e00, e01, e10, e11]
    ring_nf

theorem V_axis1 (s : ℝ) : V (s • e 0) = (2 * s) • e 0 := by
  simp [V, L_apply, e00, e01, p1_apply, smul_smul, mul_comm]

theorem V_axis2 (s : ℝ) : V (s • e 1) = s ^ 2 • e 0 + s • e 1 := by
  simp [V, L_apply, e00, e01, e10, e11, p1_apply]
  abel

end OMA.P_mo_216034

open OMA.P_mo_216034 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216034.main) := by
  intro h
  obtain ⟨U, φ, A, hU, h0U, hφ, hbij, hid⟩ :=
    h 2 V 0 V_smooth V_zero (by rw [V_hasFDerivAt.fderiv]; exact L_bij)
  have hφat : ∀ z ∈ U, ContDiffAt ℝ 3 φ z := fun z hz =>
    (hφ.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hev : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), s • e i ∈ U := by
    intro i
    have ht : Tendsto (fun s : ℝ => s • e i) (𝓝 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const :
        Continuous fun s : ℝ => s • e i)).tendsto' 0 0 (by simp)
    exact ht (hU.mem_nhds h0U)
  have hcurve : ∀ i (s : ℝ), HasDerivAt (fun s : ℝ => s • e i) (e i) s := by
    intro i s
    simpa using (hasDerivAt_id s).smul_const (e i)
  have hsm : ∀ i (s : ℝ), s • e i ∈ U → ContDiffAt ℝ 3 (fun s : ℝ => φ (s • e i)) s := by
    intro i s hs
    exact (hφat _ hs).comp s (contDiffAt_id.smul contDiffAt_const)
  have hder : ∀ i (s : ℝ), s • e i ∈ U →
      HasDerivAt (fun s : ℝ => φ (s • e i)) (fderiv ℝ φ (s • e i) (e i)) s := by
    intro i s hs
    have hd := ((hφat _ hs).differentiableAt (by norm_num)).hasFDerivAt
    exact hd.comp_hasDerivAt s (hcurve i s)
  set χ : ℝ → E := fun s => φ (s • e 0) with hχdef
  set ψ : ℝ → E := fun s => φ (s • e 1) with hψdef
  set w : ℝ → E := fun s => fderiv ℝ φ (s • e 1) (e 0) with hwdef
  have h00 : (0 : ℝ) • e 0 ∈ U := by simpa using h0U
  have h01 : (0 : ℝ) • e 1 ∈ U := by simpa using h0U
  -- the x-axis
  have Eχ : (fun s => (2 * s) • deriv χ s) =ᶠ[𝓝 0] fun s => A (χ s) := by
    filter_upwards [hev 0] with s hs
    rw [(hder 0 s hs).deriv]
    have := hid _ hs
    rw [V_axis1, map_smul] at this
    exact this
  have hχ2 : ContDiffAt ℝ 2 (deriv χ) 0 := (hsm 0 0 h00).derivWithin (by norm_num)
  have hFχ : HasDerivAt (fun s => (2 * s) • deriv χ s)
      ((2 * (0 : ℝ)) • deriv (deriv χ) 0 + (2 : ℝ) • deriv χ 0) 0 := by
    have hc : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact hc.smul (hχ2.differentiableAt (by norm_num)).hasDerivAt
  have hGχ : HasDerivAt (fun s => A (χ s)) (A (deriv χ 0)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0
      ((hsm 0 0 h00).differentiableAt (by norm_num)).hasDerivAt
  have hAc : A (deriv χ 0) = (2 : ℝ) • deriv χ 0 := by
    have := Eχ.deriv_eq
    rw [hFχ.deriv, hGχ.deriv] at this
    simpa using this.symm
  -- the y-axis
  have Eψ : (fun s => s ^ 2 • w s + s • deriv ψ s) =ᶠ[𝓝 0] fun s => A (ψ s) := by
    filter_upwards [hev 1] with s hs
    rw [(hder 1 s hs).deriv]
    have := hid _ hs
    rw [V_axis2, map_add, map_smul, map_smul] at this
    exact this
  have hwsm : ∀ s : ℝ, s • e 1 ∈ U → ContDiffAt ℝ 2 w s := by
    intro s hs
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ φ) (s • e 1) := (hφat _ hs).fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 2 (fun s : ℝ => fderiv ℝ φ (s • e 1)) s :=
      h1.comp s (contDiffAt_id.smul contDiffAt_const)
    exact h2.clm_apply contDiffAt_const
  have E2 : (fun s => (s ^ 2 • deriv w s + (2 * s) • w s) + (s • deriv (deriv ψ) s + deriv ψ s))
      =ᶠ[𝓝 0] fun s => A (deriv ψ s) := by
    filter_upwards [Eψ.deriv, hev 1] with s hs hs1
    have hψ3 := hsm 1 s hs1
    have hψd : HasDerivAt (deriv ψ) (deriv (deriv ψ) s) s :=
      ((hψ3.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hwd : HasDerivAt w (deriv w s) s :=
      ((hwsm s hs1).differentiableAt (by norm_num)).hasDerivAt
    have hl : HasDerivAt (fun s => s ^ 2 • w s + s • deriv ψ s)
        ((s ^ 2 • deriv w s + (2 * s) • w s) + (s • deriv (deriv ψ) s + deriv ψ s)) s := by
      have h1 := ((hasDerivAt_pow 2 s).smul hwd).add ((hasDerivAt_id s).smul hψd)
      exact h1.congr_deriv (by simp)
    have hr : HasDerivAt (fun s => A (ψ s)) (A (deriv ψ s)) s :=
      A.hasFDerivAt.comp_hasDerivAt s (hψ3.differentiableAt (by norm_num)).hasDerivAt
    rw [hl.deriv, hr.deriv] at hs
    exact hs
  have hAb : A (deriv ψ 0) = deriv ψ 0 := by
    have := E2.eq_of_nhds
    simpa using this.symm
  have hψ3 := hsm 1 0 h01
  have hψ2 : ContDiffAt ℝ 2 (deriv ψ) 0 := hψ3.derivWithin (by norm_num)
  have hψ1 : ContDiffAt ℝ 1 (deriv (deriv ψ)) 0 := hψ2.derivWithin (by norm_num)
  have hw2 := hwsm 0 h01
  have hw1 : ContDiffAt ℝ 1 (deriv w) 0 := hw2.derivWithin (by norm_num)
  have hL2 : HasDerivAt
      (fun s => (s ^ 2 • deriv w s + (2 * s) • w s) + (s • deriv (deriv ψ) s + deriv ψ s))
      ((2 : ℝ) • w 0 + (deriv (deriv ψ) 0 + deriv (deriv ψ) 0)) 0 := by
    have h1 := (((hasDerivAt_pow 2 (0 : ℝ)).smul
        (hw1.differentiableAt (by norm_num)).hasDerivAt).add
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2)).smul
        (hw2.differentiableAt (by norm_num)).hasDerivAt)).add
      (((hasDerivAt_id (0 : ℝ)).smul (hψ1.differentiableAt (by norm_num)).hasDerivAt).add
        (hψ2.differentiableAt (by norm_num)).hasDerivAt)
    exact h1.congr_deriv (by simp)
  have hR2 : HasDerivAt (fun s => A (deriv ψ s)) (A (deriv (deriv ψ) 0)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (hψ2.differentiableAt (by norm_num)).hasDerivAt
  have heq : (2 : ℝ) • w 0 + (deriv (deriv ψ) 0 + deriv (deriv ψ) 0) = A (deriv (deriv ψ) 0) := by
    have := E2.deriv_eq
    rw [hL2.deriv, hR2.deriv] at this
    exact this
  -- identify c and b
  set P := fderiv ℝ φ 0 with hP
  have hc : deriv χ 0 = P (e 0) := by
    rw [(hder 0 0 h00).deriv]; simp [hP]
  have hw0 : w 0 = P (e 0) := by simp [hwdef, hP]
  have hb : deriv ψ 0 = P (e 1) := by
    rw [(hder 1 0 h01).deriv]; simp [hP]
  rw [hc] at hAc
  rw [hb] at hAb
  rw [hw0] at heq
  obtain ⟨v, hv⟩ := hbij.2 (deriv (deriv ψ) 0)
  have hd : deriv (deriv ψ) 0 = v 0 • P (e 0) + v 1 • P (e 1) := by
    rw [← hv]; conv_lhs => rw [decomp v]
    rw [map_add, map_smul, map_smul]
  rw [hd, map_add, map_smul, map_smul, hAc, hAb] at heq
  have key : P ((2 : ℝ) • e 0 + v 1 • e 1) = 0 := by
    rw [map_add, map_smul, map_smul]
    linear_combination (norm := module) heq
  have hz := hbij.1 (key.trans (map_zero P).symm)
  have := congrArg (fun z : E => z 0) hz
  simp [e00, e10] at this
