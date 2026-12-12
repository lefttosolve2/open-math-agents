import OMAStatements.S_mo_484449
import Mathlib

-- Problem: mo-484449
-- Upstream: https://mathoverflow.net/questions/484449
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section


namespace OMA.Aux_mo_484449

open OMA.S_mo_484449

variable {n : ℕ} {k : WithTop ℕ∞}

private theorem firstDifferentiable (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) :
    Differentiable ℝ (fderiv ℝ g) :=
  (hg.fderiv_right (m := 1) (show 1 + 1 ≤ k by rwa [one_add_one_eq_two])).differentiable one_ne_zero

private theorem hessContinuous (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) :
    Continuous (hess g) := by
  have hd : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    ((hg.fderiv_right (m := 1) (show 1 + 1 ≤ k by rwa [one_add_one_eq_two])).fderiv_right
      (m := 0) (by simp)).continuous
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin n => ℝ)).comp
  apply continuous_pi
  intro ij
  exact (hd.clm_apply continuous_const).clm_apply continuous_const

private theorem hessZero : hess (0 : E n → ℝ) = 0 := by
  funext x
  ext ij
  simp [hess]

private theorem hessAdd (hk : 2 ≤ k) {g h : E n → ℝ}
    (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h) :
    hess (g + h) = hess g + hess h := by
  have hk' : k ≠ 0 := (lt_of_lt_of_le (by norm_num : 0 < (2 : WithTop ℕ∞)) hk).ne'
  have hfirst : fderiv ℝ (g + h) = fderiv ℝ g + fderiv ℝ h := by
    funext x
    exact fderiv_add (hg.differentiable hk' x) (hh.differentiable hk' x)
  funext x
  ext ij
  simp [hess, hfirst, fderiv_add (firstDifferentiable hk hg x) (firstDifferentiable hk hh x)]

private theorem hessSmul (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) (c : ℝ) :
    hess (c • g) = c • hess g := by
  have hk' : k ≠ 0 := (lt_of_lt_of_le (by norm_num : 0 < (2 : WithTop ℕ∞)) hk).ne'
  have hfirst : fderiv ℝ (c • g) = c • fderiv ℝ g := by
    funext x
    exact fderiv_const_smul (hg.differentiable hk' x) c
  funext x
  ext ij
  simp [hess, hfirst, fderiv_const_smul (firstDifferentiable hk hg x) c]

private theorem energyEq (μ : Measure (E n)) (g : E n → ℝ) :
    energy μ g = eLpNorm (hess g) 2 μ ^ (2 : ℕ) := by
  unfold energy
  simp_rw [← EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := hess g) (μ := μ) (p := 2) (by norm_num)
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2),
    ENNReal.rpow_natCast] using h.symm

private theorem memLpOfEnergy (μ : Measure (E n)) (hk : 2 ≤ k) {g : E n → ℝ}
    (hg : ContDiff ℝ k g) (he : energy μ g ≠ ⊤) : MemLp (hess g) 2 μ := by
  refine ⟨(hessContinuous hk hg).aestronglyMeasurable, lt_top_iff_ne_top.mpr ?_⟩
  intro h
  exact he (by simp [energyEq, h])

private def finiteEnergy (μ : Measure (E n)) (k : WithTop ℕ∞) (hk : 2 ≤ k) :
    Submodule ℝ (E n → ℝ) where
  carrier := {g | ContDiff ℝ k g ∧ MemLp (hess g) 2 μ}
  zero_mem' := ⟨contDiff_const, by rw [hessZero]; exact MemLp.zero⟩
  add_mem' := by
    rintro g h ⟨hg, hgm⟩ ⟨hh, hhm⟩
    exact ⟨hg.add hh, by rw [hessAdd hk hg hh]; exact hgm.add hhm⟩
  smul_mem' := by
    rintro c g ⟨hg, hgm⟩
    exact ⟨hg.const_smul c, by rw [hessSmul hk hg c]; exact hgm.const_smul c⟩

private noncomputable def hessSeminorm (μ : Measure (E n)) (k : WithTop ℕ∞) (hk : 2 ≤ k) :
    Seminorm ℝ (finiteEnergy μ k hk) where
  toFun g := lpNorm (hess g.val) 2 μ
  map_zero' := by change lpNorm (hess 0) 2 μ = 0; rw [hessZero, lpNorm_zero]
  add_le' g h := by
    change lpNorm (hess (g.val + h.val)) 2 μ ≤ _
    rw [hessAdd hk g.property.1 h.property.1]
    exact lpNorm_add_le g.property.2 (by norm_num)
  neg' g := by
    change lpNorm (hess (-g.val)) 2 μ = _
    rw [← neg_one_smul ℝ g.val, hessSmul hk g.property.1, neg_one_smul, lpNorm_neg]
  smul' c g := by
    change lpNorm (hess (c • g.val)) 2 μ = _
    rw [hessSmul hk g.property.1, lpNorm_const_smul]
    rfl

private theorem energyOfSeminorm (μ : Measure (E n)) (hk : 2 ≤ k)
    (g : finiteEnergy μ k hk) :
    energy μ g.val = ENNReal.ofReal (hessSeminorm μ k hk g ^ 2) := by
  change energy μ g.val = ENNReal.ofReal (lpNorm (hess g.val) 2 μ ^ 2)
  rw [energyEq, ENNReal.ofReal_pow lpNorm_nonneg, ofReal_lpNorm g.property.2]

private theorem dominatedLoad {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (p : Seminorm ℝ V)
    (f : W) {r : ℝ} (hr : 0 ≤ r) (h : ∀ g, T g = f → r ≤ p g) :
    ∃ L : W →ₗ[ℝ] ℝ, L f = r ∧ ∀ g, |L (T g)| ≤ p g := by
  let fst := LinearMap.fst ℝ V ℝ
  let snd := LinearMap.snd ℝ V ℝ
  -- The kernel consists of pairs whose trace is a scalar multiple of f.
  let A : V × ℝ →ₗ[ℝ] W := T.comp fst - snd.smulRight f
  let B : V × ℝ →ₗ[ℝ] ℝ := snd.smulRight r
  have bound (z : A.ker) : (B.comp A.ker.subtype) z ≤ (p.comp fst) z.val := by
    obtain ⟨⟨g, a⟩, hz⟩ := z
    have hg : T g = a • f := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
    change a * r ≤ p g
    by_cases ha : 0 < a
    · have hga : T (a⁻¹ • g) = f := by
        rw [map_smul, hg, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      have hp := h _ hga
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)] at hp
      calc
        a * r ≤ a * (a⁻¹ * p g) := mul_le_mul_of_nonneg_left hp ha.le
        _ = p g := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) hr).trans (apply_nonneg p g)
  obtain ⟨D, hDB, hD⟩ :=
    Module.Dual.exists_extension_of_le_seminorm_real A.ker (B.comp A.ker.subtype) bound
  -- The difference vanishes on the kernel and descends to the range of A.
  let C := D - B
  have hC : A.ker ≤ C.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change D x - B x = 0
    exact sub_eq_zero.mpr (hDB ⟨x, hx⟩)
  let F : LinearMap.range A →ₗ[ℝ] ℝ :=
    (A.ker.liftQ C hC).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := F.exists_extend
  have hLA (x : V × ℝ) : L (A x) = C x := by
    have hx : A x ∈ LinearMap.range A := LinearMap.mem_range_self A x
    have hh := DFunLike.congr_fun hL ⟨A x, hx⟩
    change L (A x) = (A.ker.liftQ C hC) (A.quotKerEquivRange.symm ⟨A x, hx⟩) at hh
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at hh
    exact hh
  have hDf : D (0, -1) = 0 := by
    have hh := hD (0, -1)
    change |D (0, -1)| ≤ p 0 at hh
    rw [map_zero, abs_le] at hh
    exact le_antisymm hh.2 (by simpa using hh.1)
  have hAf : A (0, -1) = f := by simp [A, fst, snd]
  refine ⟨L, ?_, ?_⟩
  · rw [← hAf, hLA]
    change D (0, -1) - (-1) * r = r
    simp [hDf]
  · intro g
    have hAg : A (g, 0) = T g := by simp [A, fst, snd]
    rw [← hAg, hLA]
    simpa [C, B, snd, fst] using hD (g, 0)

end OMA.Aux_mo_484449

open OMA.S_mo_484449 OMA.Aux_mo_484449 in
theorem OMA.solution : type_of% @OMA.S_mo_484449.main := by
  classical
  intro n M μ k hk f
  apply le_antisymm
  · by_contra! h
    obtain ⟨s, hs, hslo, hshi⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    let r := Real.sqrt s
    have hr : r ^ 2 = s := Real.sq_sqrt hs
    let T : finiteEnergy μ k hk →ₗ[ℝ] (M → ℝ) :=
      { toFun := fun g x => g.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨L, hLf, hL⟩ := dominatedLoad T (hessSeminorm μ k hk) f (Real.sqrt_nonneg s)
      (by
        intro g hg
        have hle : ENNReal.ofReal (r ^ 2) ≤ energy μ g.val := by
          rw [hr]
          exact hshi.le.trans (iInf_le_of_le g.val (iInf_le_of_le g.property.1 (iInf_le _ hg)))
        rw [energyOfSeminorm μ hk g, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hle
        exact (sq_le_sq₀ (Real.sqrt_nonneg s) (apply_nonneg _ _)).mp hle)
    have htest : test M μ k L := by
      intro g hg
      by_cases he : energy μ g = ⊤
      · simp [he]
      · let G : finiteEnergy μ k hk := ⟨g, hg, memLpOfEnergy μ hk hg he⟩
        change ENNReal.ofReal (L (T G) ^ 2) ≤ energy μ G.val
        rw [energyOfSeminorm μ hk G]
        apply ENNReal.ofReal_le_ofReal
        rw [← sq_abs (L (T G))]
        exact (sq_le_sq₀ (abs_nonneg _) (apply_nonneg _ _)).mpr (hL G)
    change L f = r at hLf
    exact (not_le_of_gt hslo) (by
      rw [← hr, ← hLf]
      exact le_iSup_of_le L (le_iSup (fun _ : test M μ k L => ENNReal.ofReal (L f ^ 2)) htest))
  · refine iSup_le fun L => iSup_le fun hL => le_iInf fun g => le_iInf fun hg => le_iInf fun hf => ?_
    rw [← hf]
    exact hL g hg
